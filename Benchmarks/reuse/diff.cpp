// Usage: diff OLD NEW. Compare two traces written by probe.patch and report
// how much of the NEW evaluation could have reused values from OLD.
//
// A record holds five words (name, work, value, cost, number of reads) and the
// names it read. A value is reusable if its work and the values of everything
// it read are unchanged. All words are 64-bit fingerprints, so this is a
// measurement and not a proof.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include <vector>
using word = uint64_t;

struct Record { word name, work, value, cost, count; size_t reads; };
struct Trace {
  std::vector<word> data;
  std::vector<Record> records;
  std::unordered_map<word, size_t> index;
  const Record *find(word name) const {
    auto it = index.find(name);
    return it == index.end() ? nullptr : &records[it->second];
  }
};

[[noreturn]] static void fail(const char *message, const char *file) {
  fprintf(stderr, "%s: %s\n", file, message);
  exit(1);
}

static Trace load(const char *file) {
  Trace t;
  FILE *in = fopen(file, "rb");
  if (!in || fseek(in, 0, SEEK_END)) fail("cannot open", file);
  long bytes = ftell(in);
  rewind(in);
  if (bytes <= 0 || bytes % 8) fail("not a trace", file);
  t.data.resize(bytes / 8);
  if (fread(t.data.data(), 8, t.data.size(), in) != t.data.size()) fail("short read", file);
  fclose(in);
  for (size_t i = 0; i < t.data.size();) {
    if (t.data.size() - i < 5 || t.data[i + 4] > t.data.size() - i - 5) fail("truncated record", file);
    const word *d = &t.data[i];
    Record r{d[0], d[1], d[2], d[3], d[4], i + 5};
    if (!t.index.emplace(r.name, t.records.size()).second) fail("duplicate name", file);
    t.records.push_back(r);
    i += 5 + r.count;
  }
  return t;
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: diff OLD NEW\n"); return 2; }
  Trace before = load(argv[1]), after = load(argv[2]);
  word work = 0, reused = 0, clean = 0, values = 0, rerun = 0, reads = 0, hidden = 0;
  // Records appear when a value completes, so its reads come first.
  std::unordered_map<word, bool> untouched;
  for (const Record &r : after.records) {
    bool same = false, all = false;
    const Record *old = before.find(r.name);
    if (old && old->work == r.work) {
      same = all = true;
      for (word k = 0; k < r.count; k++) {
        word name = after.data[r.reads + k];
        const Record *a = after.find(name), *b = before.find(name);
        if (!a) fail("read of an unrecorded value", argv[2]);
        same &= b && a->value == b->value;
        auto it = untouched.find(name);
        all &= it != untouched.end() && it->second;
      }
      if (same && old->value != r.value) hidden++;
    }
    untouched[r.name] = same && all;
    bool computed = r.cost || r.count;
    work += r.cost;
    values += computed;
    reads += r.count;
    if (same) reused += r.cost; else rerun += computed;
    if (same && all) clean += r.cost;
  }
  printf("values %llu reads %llu work %llu | reusable %.2f%% | without early cutoff %.2f%% | "
         "values to rerun %llu | hidden dependencies %llu\n",
         (unsigned long long)values, (unsigned long long)reads, (unsigned long long)work,
         100.0 * reused / work, 100.0 * clean / work, (unsigned long long)rerun, (unsigned long long)hidden);
  return hidden != 0;
}
