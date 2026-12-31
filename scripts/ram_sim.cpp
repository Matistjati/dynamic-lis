// Runs the RAM program of Checks/RamExport.lean on small arrays, and compares every answer with brute force. This is a test; no proof depends on it.
//   g++ -O3 -march=native -std=c++17 -o ram_sim scripts/ram_sim.cpp -lgmpxx -lgmp
//   ram_sim ram_program.txt n=2 count=3 ops=10 seed=1 [E=2] [vals=3] [empty=0.2] [neg=1] [cells=N] [mut=K]
//   ram_sim ram_program.txt in=FILE        scenarios from a file:  n B E ; cells (_ is empty) ; a x v | e x | q l r        (E = 0 if the theorem has no period)
// Second theorem (the LIS of the whole array, assignments only, random words): the same with ram_program_whole.txt and `tape=1 [e=1] [prep=1]`; `prep=1`: preprocessing only. n is at least 2.
// The machine is that of Ram.lean, input and operations are those of RamIO.lean. A step that has no result in Ram.lean (number not below 2^w, negative difference, division by zero, address not below `cells`,
// no such instruction) stops the run and is reported; a `const` with a number that is not below 2^w stops when it is executed. Any word size is possible. The word size is that of the theorem, (1000 + 2a) bits(n, B), a the least number with ops <= n^a (a = 1 for n = 1).
// With a tape it is (1000 + d) bits(n, B), d = 2 a + e + 8, and there are 64 d bits(n, B) random words. trace=1 prints each operation with the array before it, its number of instructions, and the answer.
// Third theorem (both operations, no empty entries, random bits): the same with ram_program_below.txt and `below=1 [a=1] [c=1]`: (12200 + 32 (a + c)) bits(n, B) bits in a word, 512 (2 a + c + 12) bits(n, B)^2 random bits;
// a and c must be those of the program. queries=K: K queries after each assignment, and K before the first.
// r=: another number of random bits. L=, d=: other values than those of the theorem, for tests with the program ram_program_small.txt.
// After preprocessing and after every operation all references are counted again (`recount`): the count of every pair must be the number of references to it, and no pair may be lost. recount=0: without this.
//   ram_sim cases FILE        random programs in the format of `cases` below, one line for each: steps, place, registers, cells
// mut=K skip=FILE: one instruction of the loop is changed, chosen by K from those that the run with the output FILE (cover=2) has executed. The test must notice most of these. at=I: the same for instruction I.
#include <gmpxx.h>
#include <bits/stdc++.h>
#include <dlfcn.h>
#include <unistd.h>
using namespace std;
typedef uint64_t u64; typedef unsigned __int128 u128;
static const u64 BIG = 1ull << 63;            // a value below 2^63 is itself; others are BIG + an index into `big`
static const uint8_t TOO_LARGE = 12;          // in place of 0: a `const` whose number is not below 2^w
struct In { uint8_t op, d, a, b; uint32_t l; u64 k; };
struct Ram {
  vector<In> P; vector<mpz_class> big; vector<u64> freeB; size_t perm = 0, limit = 1 << 16; vector<u64> mem; u64 r[32], hi = 0, cells = 0, maxAdr = 0, seen = 0, small = 0; mpz_class top; u64 gcs = 0; string why; vector<u64> hits; bool cover = false;
  mpz_class val(u64 v) const { if (v & BIG) return big[v ^ BIG]; mpz_class z; mpz_import(z.get_mpz_t(), 1, 1, 8, 0, 0, &v); return z; }
  u64 mk(const mpz_class& z) {
    if (mpz_sizeinbase(z.get_mpz_t(), 2) <= 63) return mpz_get_ui(z.get_mpz_t());
    if (freeB.empty()) { if (big.size() >= limit) gc(); if (freeB.empty()) { big.emplace_back(); freeB.push_back(big.size() - 1); } }
    u64 i = freeB.back(); freeB.pop_back(); big[i] = z; return i | BIG;
  }
  void gc() {
    gcs++; vector<char> m(big.size(), 0); auto t = [&](u64 v) { if (v & BIG) m[v ^ BIG] = 1; }; for (u64 v : r) t(v); for (size_t i = 0; i < hi; i++) t(mem[i]);
    freeB.clear(); for (size_t i = perm; i < big.size(); i++) if (!m[i]) freeB.push_back(i);
    if (freeB.size() < big.size() / 2) limit = 2 * big.size();
  }
  // words of w bits. A sum or product of numbers below 2^63 is right without a look at `top` if it is below `small`
  void words(long w) { top = 1; top <<= w; small = w >= 63 ? BIG : 1ull << w; for (In& i : P) if (i.op == 0 || i.op == TOO_LARGE) i.op = val(i.k) < top ? 0 : TOO_LARGE; }
  void read(istream& in, size_t count = -1) {
    string line; const string ops = "cm+-*/lsj<=h";
    while (count-- && getline(in, line)) {
      stringstream s(line); char o; s >> o; In i{(uint8_t)ops.find(o), 0, 0, 0, 0, 0}; int d = 0, a = 0, b = 0; u64 l = 0;
      switch (o) { case 'c': { string z; s >> d >> z; i.k = mk(mpz_class(z)); break; } case 'm': case 'l': s >> d >> a; break; case '+': case '-': case '*': case '/': s >> d >> a >> b; break;
        case 's': s >> a >> b; break; case 'j': s >> l; break; case '<': case '=': s >> a >> b >> l; break; case 'h': break; default: fprintf(stderr, "bad line %s\n", line.c_str()); exit(2); }
      i.d = d; i.a = a; i.b = b; i.l = l; P.push_back(i);
    }
    perm = big.size(); hits.assign(P.size(), 0); if (P.size() > 300) { lo = P[7].l; hi1 = P[5].l; }
  }
  bool fits(const mpz_class& z) { seenBits = max(seenBits, (int)mpz_sizeinbase(z.get_mpz_t(), 2)); return z < top; }
  int seenBits = 0; int bits() const { return max(seenBits, seen ? 64 - __builtin_clzll(seen) : 0); }
  // jit=1: the loop is translated to C++, block by block. Only the ordinary case is translated (all numbers below 2^63 and below 2^w; in a comparison one may be larger, its code is then also larger; an address that was used before); in every other case, also at `halt`, the translation stops before
  // the instruction, and `go` does this and the following instructions up to the next block. So both do the same steps with the same results.
  typedef int Fast(   // 1: it stopped inside of a block
    u64* r, u64* mem, u64 bound, u64 small, u64 lim, u64* t, size_t* pc, u64* count, u64* seen);
  Fast* fast = nullptr; vector<char> lead; vector<u64> count; u64 slow = 0;
  void translate() {
    const size_t N = P.size(); lead.assign(N + 1, 0); count.assign(N, 0); lead[hi1] = 1;
    for (size_t i = 0; i < N; i++) if ((i < lo || i >= hi1) && P[i].op >= 8 && P[i].op <= 10) { lead[i + 1] = 1; if (P[i].l < N) lead[P[i].l] = 1; }
    for (size_t i = lo; i < hi1; i++) lead[i] = 0; lead[N] = 0; lead[0] = 1;
    string f = "./.lake/ram_loop_" + to_string(getpid()), e; ofstream o(f + ".cpp");
    o << "typedef unsigned long u64; typedef unsigned __int128 u128;\n#define U(c) __builtin_expect(!!(c), 0)\nstatic const u64 BIG = 1ul << 63;\nextern \"C\" int loop(u64* r, u64* m, u64 bound, u64 small, u64 lim, u64* pt, u64* pc, u64* count, u64* ps) {\n u64 t = *pt, s = *ps, z, at; int in = 0;\n";
    for (int i = 0; i < 32; i++) o << " u64 r" << i << " = r[" << i << "];\n"; o << " switch (*pc) {\n"; for (size_t i = 0; i < N; i++) if (lead[i]) o << "  case " << i << ": goto L" << i << ";\n"; o << "  default: return 0; }\n";
    size_t b = 0; auto R = [](int i) { return "r" + to_string(i); };
    for (size_t i = 0; i < N; i++) {
      if (i >= lo && i < hi1) continue; if (lead[i]) { b = i; size_t k = i + 1; while (k < N && !lead[k] && !(k >= lo && k < hi1)) k++; o << "L" << i << ": if (U(t + " << k - i << " > lim)) { at = " << i << "; goto out; } t += " << k - i << "; count[" << i << "]++;\n"; e = to_string(k); }
      const In& q = P[i]; const string x = R(q.a), y = R(q.b), d = R(q.d), no = ") { at = " + to_string(i) + "; t -= " + e + " - " + to_string(i) + "; count[" + to_string(b) + "]--; goto part; } ", go = q.l < N && lead[q.l] ? "goto L" + to_string(q.l) + ";" : "{ at = " + to_string(q.l) + "; goto out; }";
      switch (q.op) {
        case 0: o << d << " = " << q.k << "ul;"; break; case 1: o << d << " = " << x << ";"; break;
        case 2: o << "z = " << x << " + " << y << "; if (U((" << x << " | " << y << " | z) >= small)" << no << "s |= z; " << d << " = z;"; break;
        case 3: o << "if (U(((" << x << " | " << y << ") & BIG) || " << y << " > " << x << ")" << no << d << " = " << x << " - " << y << ";"; break;
        case 4: o << "{ u128 p = (u128)" << x << " * " << y << "; if (U(((" << x << " | " << y << ") & BIG) || p >= small)" << no << "z = (u64)p; s |= z; " << d << " = z; }"; break;
        case 5: o << "if (U(((" << x << " | " << y << ") & BIG) || !" << y << ")" << no << d << " = " << x << " / " << y << ";"; break;
        case 6: o << "if (U(" << x << " >= bound)" << no << d << " = m[" << x << "];"; break;
        case 7: o << "if (U(" << x << " >= bound)" << no << "m[" << x << "] = " << y << ";"; break;
        case 8: o << go; break;
        case 9: o << "if (U((" << x << " & " << y << ") & BIG)" << no << "if (" << x << " < " << y << ") " << go; break;
        case 10: o << "if (U((" << x << " & " << y << ") & BIG)" << no << "if (" << x << " == " << y << ") " << go; break;
        default: o << "if (1" << no;
      }
      o << "\n"; if (i + 1 == N || i + 1 == lo || (q.op >= 8 && q.op <= 10 && !lead[i + 1])) o << " at = " << i + 1 << "; goto out;\n";
    }
    o << "part: in = 1;\nout: *pt = t; *pc = at; *ps = s;\n"; for (int i = 0; i < 32; i++) o << " r[" << i << "] = r" << i << ";\n"; o << " return in;\n}\n"; o.close();
    if (system(("g++ -O2 -march=native -w -fno-gcse -shared -fPIC -o " + f + ".so " + f + ".cpp").c_str())) { puts("the translation does not compile"); exit(2); }
    void* h = dlopen((f + ".so").c_str(), RTLD_NOW); fast = h ? (Fast*)dlsym(h, "loop") : nullptr; if (!fast) { puts("no translation"); exit(2); } unlink((f + ".cpp").c_str()); unlink((f + ".so").c_str());
  }
  // the counts of the blocks, given to their instructions
  void spread() { for (size_t i = 0; i < count.size(); i++) if (lead[i] && count[i]) { for (size_t k = i; k < P.size() && (k == i || !lead[k]) && !(k >= lo && k < hi1); k++) hits[k] += count[i]; count[i] = 0; } }
  // from instruction 0 to `halt`; the number of instructions, or -1
  long long run(u64 lim) {
    size_t pc = 0; u64 t = 0;
    for (;;) {
      long long a = go(lim, pc, t); if (a != -2) return a;
      const u64 bound = min<u64>(min<u64>(maxAdr + 1, hi), mem.size()); const bool in = fast(r, mem.data(), bound, small, lim, &t, &pc, count.data(), &seen); slow++;
      if (cover && in) for (size_t k = pc; !lead[k];) hits[--k]++;
    }
  }
  // the same without the translation; with it, only up to the next block: then -2
  long long go(u64 lim, size_t& pc, u64& t) {
    const size_t N = P.size(); const u64 t0 = t; auto bad = [&](const char* s) { why = string(s) + " at instruction " + to_string(pc) + " after " + to_string(t); return -1ll; };
    for (;; t++) {
      if (fast && t > t0 && pc < N && lead[pc]) return -2; if (pc >= N) return bad("no such instruction"); if (t > lim) return bad("too long");
      const In& i = P[pc]; if (cover) hits[pc]++;
      u64 x = r[i.a], y = r[i.b];
      switch (i.op) {
        case 0: r[i.d] = i.k; pc++; break;
        case 1: r[i.d] = x; pc++; break;
        case 2: if (!((x | y) & BIG) && x + y < small) seen |= r[i.d] = x + y; else { mpz_class z = val(x) + val(y); if (!fits(z)) return bad("sum too large"); r[i.d] = mk(z); } pc++; break;
        case 3: if (!((x | y) & BIG)) { if (y > x) return bad("negative"); r[i.d] = x - y; } else { mpz_class z = val(x) - val(y); if (z < 0) return bad("negative"); r[i.d] = mk(z); } pc++; break;
        case 4: { bool s = !((x | y) & BIG); u128 p = s ? (u128)x * y : 0; if (s && p < small) seen |= r[i.d] = (u64)p; else { mpz_class z = val(x) * val(y); if (!fits(z)) return bad("product too large"); r[i.d] = mk(z); } pc++; break; }
        case 5: if (y == 0) return bad("division by zero"); if (!((x | y) & BIG)) r[i.d] = x / y; else r[i.d] = mk(val(x) / val(y)); pc++; break;
        case 6: if (x >= cells) return bad("address"); r[i.d] = x < mem.size() ? mem[x] : 0; if (x > maxAdr) maxAdr = x; pc++; break;
        case 7: if (x >= cells) return bad("address"); if (x >= mem.size()) mem.resize(max<size_t>(2 * mem.size(), x + 1), 0); mem[x] = y; if (x >= hi) hi = x + 1; if (x > maxAdr) maxAdr = x; pc++; break;
        case 8: pc = i.l; break;
        case 9: pc = ((x | y) & BIG ? val(x) < val(y) : x < y) ? i.l : pc + 1; break;
        case 10: pc = ((x & y) & BIG ? val(x) == val(y) : x == y) ? i.l : pc + 1; break;
        case TOO_LARGE: return bad("constant too large");
        default: return t;
      }
    }
  }
  // Counts all references again. The pairs are the fives of cells from `first` to register 7: two words (kind 2: a reference) and the count. Roots: the words in registers 2, 3 and 28, 29. Register 9: list of dead pairs, linked by
  // the cells of their counts; what a dead pair refers to is let go only when it is used again, so these references still count. Right: every count is the number of references, dead pairs have none, and every pair can be reached from
  // a root or from a dead pair (else it is lost). The empty text: all right.
  size_t lo = 0, hi1 = 0;   // the instructions from lo to hi1 write the table; the others are the loop
  u64 recounts = 0, mostPairs = 0, allRefs = 0, deadPairs = 0;
  string recount(u64 first) {
    const u64 end = r[7]; if ((end & BIG) || end < first || (end - first) % 5) return "register 7"; if (end > mem.size()) mem.resize(end, 0);
    const u64 N = (end - first) / 5; vector<u64> refs(N, 0), todo; vector<char> at(N, 0); u64 k = 0, lost = 0, wrong = 0, dead = 0, sum = 0; string ex;   // at: 1 reached, 2 dead
    auto pair = [&](u64 a) { if ((a & BIG) || a < first || a >= end || (a - first) % 5) return false; k = (a - first) / 5; return true; };
    auto go = [&] { while (!todo.empty()) { u64 a = first + 5 * todo.back(); todo.pop_back(); for (u64 b : {a, a + 2}) if (mem[b] == 2 && pair(mem[b + 1]) && !at[k]) { at[k] = 1; todo.push_back(k); } } };
    for (int i : {2, 28}) if (r[i] == 2) { if (!pair(r[i + 1])) return "a root is no pair"; refs[k]++; }
    for (u64 a = first; a < end; a += 5) for (u64 b : {a, a + 2}) if (mem[b] == 2) { if (!pair(mem[b + 1])) return "a reference to no pair at " + to_string(b); refs[k]++; }
    vector<u64> D; for (u64 a = r[9]; a; a = mem[a + 4]) { if (!pair(a)) return "the list of dead pairs has a place that is no pair"; if (at[k]) return "the list of dead pairs is a circle"; at[k] = 2; D.push_back(k); dead++; }
    for (int i : {2, 28}) if (r[i] == 2 && pair(r[i + 1]) && !at[k]) { at[k] = 1; todo.push_back(k); }
    go(); todo = D; go();
    for (u64 i = 0; i < N; i++) { u64 c = mem[first + 5 * i + 4]; sum += refs[i]; bool w = at[i] == 2 ? refs[i] > 0 : c != refs[i]; wrong += w; lost += !at[i]; if ((w || !at[i]) && ex.empty()) ex = ", first at " + to_string(first + 5 * i) + ": " + to_string(refs[i]) + " references, count " + val(c).get_str() + (at[i] == 2 ? ", dead" : ""); }
    recounts++; allRefs += sum; deadPairs += dead; mostPairs = max(mostPairs, N);
    return lost || wrong ? to_string(lost) + " lost pairs, " + to_string(wrong) + " wrong counts" + ex : "";
  }
};
typedef vector<pair<bool,long>> Arr; struct Op { int kind; long x; bool some; long v; }; struct Scen { Arr a; long B, E; vector<Op> ops; bool tape = false; };
static int lis(const Arr& a, long l, long r) { vector<int> d; vector<long> v; int best = 0; for (long i = max(0l, l); i <= r && i < (long)a.size(); i++) if (a[i].first) { int k = 1; for (size_t j = 0; j < v.size(); j++) if (v[j] < a[i].second) k = max(k, d[j] + 1); d.push_back(k); v.push_back(a[i].second); best = max(best, k); } return best; }
static string text(const Scen& s) { ostringstream o; o << s.a.size() << " " << s.B << " " << s.E << " ;"; for (auto& c : s.a) if (c.first) o << " " << c.second; else o << " _"; o << " ;"; for (auto& p : s.ops) if (p.kind) o << " q " << p.x << " " << p.v; else if (p.some) o << " a " << p.x << " " << p.v; else o << " e " << p.x; return o.str(); }
static map<string,string> A; static double num(const string& k, double d) { return A.count(k) ? atof(A[k].c_str()) : d; }
struct Tot { u64 scen = 0, as = 0, qs = 0, pos = 0, ends = 0; u64 mx[3] = {0, 0, 0}; double sum[3] = {0, 0, 0}; long minW = 1l << 60, maxW = 0; u64 adr = 0; map<long, u64> answers; } T;
static string play(Ram& R, const Scen& s, u64 max) {
  long n = s.a.size(), b = 1, e = 1; for (long k = n + s.B + 1; k > 1; k >>= 1) b++; if (n > 1) { e = 0; for (double q = 1; q < s.ops.size(); q *= n) e++; }
  const bool below = num("below", 0); const long pa = num("a", 1), pc = num("c", 1);
  long d = 2 * e + (long)num("e", 1) + 8, words = below ? (long)num("r", 512 * (2 * pa + pc + 12) * b * b) : s.tape ? 64 * d * b : 0, L = (long)num("L", below ? (long)num("W", 12200 + 32 * (pa + pc)) * b : (1000 + (s.tape ? d : 2 * e)) * b); d = (long)num("d", d); bool trace = num("trace", 0); R.words(L); R.cells = (u64)num("cells", 1e12); T.minW = min(T.minW, L); T.maxW = ::max(T.maxW, L);
  R.freeB.clear(); for (size_t i = R.perm; i < R.big.size(); i++) R.freeB.push_back(i);
  fill(R.mem.begin(), R.mem.end(), 0); R.mem.resize(::max<size_t>(R.mem.size(), 1 << 20), 0); R.hi = words + 2 * n; R.maxAdr = 0; for (auto& v : R.r) v = 0;
  if ((u64)R.hi > R.mem.size()) R.mem.resize(R.hi, 0); if (words) { gmp_randclass g(gmp_randinit_mt); g.seed((unsigned long)num("seed", 1) * 1000003 + T.scen); for (long i = 0; i < words; i++) R.mem[i] = R.mk(g.get_z_bits(below ? 1 : L)); }
  R.r[3] = words; R.r[5] = n; R.r[8] = L; R.r[13] = s.B; R.r[15] = below ? 0 : s.tape ? d : s.E; for (long i = 0; i < n; i++) { R.mem[words + 2 * i] = s.a[i].first ? s.a[i].second < 0 : 2; R.mem[words + 2 * i + 1] = s.a[i].first ? labs(s.a[i].second) : 0; }
  auto note = [&](int k, long long t) { T.sum[k] += t; T.mx[k] = ::max<u64>(T.mx[k], t); };
  if (num("jit", 0) && !R.fast) R.translate(); T.scen++; long long t = R.run(max); if (t < 0) return "init: " + R.why; note(0, t); if (trace) printf("  n=%ld preprocessing: %lld\n", n, t), fflush(stdout);
  auto again = [&](const string& at) { string e = num("recount", 1) ? R.recount(words + 2 * n + 1) : ""; return e.empty() ? e : at + ": counted again: " + e; }; { string e = again("init"); if (!e.empty()) return e; } Arr a = s.a; long age = 0; if (num("prep", 0)) { T.adr = ::max(T.adr, R.maxAdr + 1); return ""; }
  for (size_t i = 0; i < s.ops.size(); i++) {
    const Op& o = s.ops[i]; if (o.kind) { R.r[10] = 2; R.r[11] = o.x; R.r[12] = 0; R.r[13] = o.v; } else if (o.some) { R.r[10] = 1; R.r[11] = o.x; R.r[12] = o.v < 0; R.r[13] = labs(o.v); } else { R.r[10] = 0; R.r[11] = o.x; }
    t = R.run(max); if (t < 0) return "operation " + to_string(i) + ": " + R.why; note(1 + o.kind, t); const string before = text(Scen{a, s.B, s.E, {o}, false}); long want = 0;
    if (o.kind) { want = lis(a, o.x, o.v); T.qs++; T.pos += want > 0; } else { a[o.x] = {o.some, o.v}; T.as++; if (++age == s.E) { age = 0; T.ends++; } if (s.tape) { want = lis(a, 0, n - 1); T.pos += want > 0; } }
    const bool right = R.r[12] == 0 && R.r[13] == (u64)want, period = !o.kind && !s.tape && s.E && !age;
    if (trace) printf("  n=%ld: %s: %lld instructions%s%s\n", n, before.c_str() + before.find(';') + 2, t, period ? ", end of a period" : "", o.kind || s.tape ? (", answer " + (R.r[12] ? string("-") : string()) + R.val(R.r[13]).get_str()).c_str() : ""), fflush(stdout);
    if (right && (o.kind || s.tape)) T.answers[want]++;
    if (!right) return "operation " + to_string(i) + ": answer " + R.val(R.r[13]).get_str() + ", not " + to_string(want);
    string e = again("operation " + to_string(i)); if (!e.empty()) return e;
  }
  T.adr = ::max(T.adr, R.maxAdr + 1); return "";
}
// random cases, one after the other: word size, cells, steps at most, length; the program; 32 registers; the cells
static int cases(const char* f) {
  ifstream in(f); string line; while (getline(in, line)) {
    stringstream s(line); long w, most; u64 cells; size_t n; s >> w >> cells >> most >> n; Ram R; R.read(in, n); R.words(w); R.cells = cells; for (auto& x : R.r) x = 0; string z;
    getline(in, line); { stringstream q(line); int i = 0; while (q >> z) R.r[i++] = R.mk(mpz_class(z)); } getline(in, line); { stringstream q(line); while (q >> z) R.mem.push_back(R.mk(mpz_class(z))); } R.hi = R.mem.size();
    long long t = R.run(most - 1); string pc = "h"; long k = most;
    if (t < 0) { size_t b = R.why.rfind(" after "), a = R.why.rfind(' ', b - 1) + 1; pc = R.why.substr(a, b - a); k = atol(R.why.c_str() + b + 7); }
    printf("%ld %s |", k, pc.c_str()); for (auto x : R.r) printf(" %s", R.val(x).get_str().c_str()); printf(" |"); for (u64 i = 0; i < cells; i++) printf(" %s", R.val(R.mem[i]).get_str().c_str()); printf("\n");
  }
  return 0;
}
int main(int c, char** v) {
  if (c == 3 && string(v[1]) == "cases") return cases(v[2]);
  for (int i = 2; i < c; i++) { string s = v[i]; size_t k = s.find('='); A[s.substr(0, k)] = k == string::npos ? "1" : s.substr(k + 1); }
  Ram R; { ifstream in(v[1]); R.read(in); } R.cover = num("cover", 0); mt19937_64 g((u64)num("seed", 1)); auto u = [&](long k) { return (long)(g() % k); };
  if (A.count("mut") || A.count("at")) { u64 K = num("mut", 0); mt19937_64 h(K); vector<size_t> loop; set<size_t> skip; { ifstream in(A["skip"]); string l; while (getline(in, l)) if (l.rfind("  not run ", 0) == 0) skip.insert(atol(l.c_str() + 10)); } for (size_t i = 0; i < R.P.size(); i++) if ((i < R.lo || i >= R.hi1) && !skip.count(i)) loop.push_back(i); size_t p = A.count("at") ? (size_t)num("at", 0) : loop[h() % loop.size()]; if (p >= R.P.size() || (p >= R.lo && p < R.hi1)) { puts("no instruction of the loop"); return 2; } In& q = R.P[p]; In old = q;
    switch (q.op) { case 0: q.k = q.k == 0 ? 1 : (q.k & BIG) ? 7 : q.k - 1; break; case 2: q.op = 3; break; case 3: q.op = 2; break; case 7: q.op = 1; q.d = 31; break; case 8: q.l++; break; case 9: case 10: q.op = 19 - q.op; break; default: q.a = (q.a + 2) % 32; } printf("mutant: instruction %zu, kind %d\n", p, old.op); }
  vector<Scen> S;
  if (A.count("in")) { ifstream in(A["in"]); string line; while (getline(in, line)) { stringstream ss(line); Scen s; int n; string x; s.tape = num("tape", 0); if (!(ss >> n >> s.B >> s.E >> x)) continue; for (int i = 0; i < n; i++) { ss >> x; s.a.push_back({x != "_", x == "_" ? 0 : atol(x.c_str())}); } ss >> x; while (ss >> x) { Op o{0, 0, false, 0}; ss >> o.x; if (x == "a") { o.some = true; ss >> o.v; } if (x == "q") { o.kind = 1; ss >> o.v; } s.ops.push_back(o); } S.push_back(s); } }
  else for (int k = 0; k < num("count", 1); k++) {
    int n = num("n", 2), q = num("vals", 3); double em = num("below", 0) ? 0 : num("empty", 0.2); long d = num("neg", 0) ? q / 2 : 0; Scen s; s.B = max<long>(q - 1 - d, d); s.E = num("E", 0) ? num("E", 0) : 1 + u(n + 1); auto emp = [&] { return u(1000) < 1000 * em; };
    for (int i = 0; i < n; i++) { bool z = emp(); s.a.push_back({!z, z ? 0 : u(q) - d}); }
    s.tape = num("tape", 0); if (s.tape || num("below", 0)) s.E = 0; const int Q = num("queries", 0);
    auto ask = [&] { long l = u(3) ? u(n) : 0, r = u(3) ? n - 1 : u(n); if (!u(12)) l = n; s.ops.push_back({1, l, false, r}); }; for (int j = 0; j < Q; j++) ask();
    if (Q) { for (int i = 0; i < num("ops", 8); i++) { s.ops.push_back({0, u(n), true, u(q) - d}); for (int j = 0; j < Q; j++) ask(); } S.push_back(s); continue; }
    for (int i = 0; i < num("ops", 8); i++) if (s.tape) s.ops.push_back({0, u(n), true, u(q) - d}); else if (i % 2) { long l = u(3) ? 0 : u(n + 1), r = u(3) ? n - 1 : u(n); s.ops.push_back({1, l, false, r}); } else { bool z = emp(); s.ops.push_back({0, u(n), !z, z ? 0 : u(q) - d}); }
    S.push_back(s);
  }
  u64 bad = 0; auto t0 = chrono::steady_clock::now(); for (auto& s : S) { string e = play(R, s, (u64)num("max", 1e15)); if (!e.empty()) { bad++; printf("BAD %s\n  %s\n", e.c_str(), text(s).c_str()); } }
  double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count(), all = T.sum[0] + T.sum[1] + T.sum[2];
  printf("%zu instructions; scenarios %lu, assignments %lu (ends of a period %lu), queries %lu (answers > 0: %lu), BAD %lu; word size %ld to %ld bits; %.3g instructions, %.0f s, %.0f M/s; at most %lu cells; all sums and products are below 2^%d\n", R.P.size(), T.scen, T.as, T.ends, T.qs, T.pos, bad, T.minW, T.maxW, all, sec, all / sec / 1e6, T.adr, R.bits());
  if (R.recounts) printf("  counted again: %lu times, at most %lu pairs, %.4g references, %.4g dead pairs in the lists\n", R.recounts, R.mostPairs, (double)R.allRefs, (double)R.deadPairs);
  if (!T.answers.empty()) { printf("  right answers:"); for (auto& x : T.answers) printf(" %ld (%lu times)", x.first, x.second); printf("\n"); }
  const char* nm[3] = {"preprocessing", "assignment", "query"}; double k[3] = {(double)T.scen, (double)T.as, (double)T.qs}; for (int i = 0; i < 3; i++) if (k[i]) printf("  %-13s mean %.4g, max %.4g instructions\n", nm[i], T.sum[i] / k[i], (double)T.mx[i]);
  if (R.fast) R.spread(), printf("translated; the interpreter did %llu pieces\n", (unsigned long long)R.slow);
  if (R.cover) { u64 h = 0; for (size_t i = 0; i < R.P.size(); i++) h = h * 1000003 + R.hits[i]; printf("how often each instruction was run, as one number: %llu\n", (unsigned long long)h); }
  if (R.cover) { size_t h = 0, l = 0, z = 0; for (size_t i = 0; i < R.P.size(); i++) if (i < R.lo || i >= R.hi1) { l++; h += R.hits[i] > 0; } else z += R.hits[i] == 1; printf("coverage: %zu of %zu instructions of the loop were run\n", h, l); if (num("cover", 0) > 1) for (size_t i = 0; i < R.P.size(); i++) if (!R.hits[i]) printf("  not run %zu\n", i); }
  return bad != 0;
}
