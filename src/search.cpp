// Read the generated list, verify each record and test the requested shard.
// A budget stop never eliminates a case. Only the two `!test()` branches do that.
#include "conditions.hpp"
struct Result {
    int stage = 0;
    uint64_t calls = 0;
};
Result solve(const Packing &p) {
    if (wt(ground(p)) <= 10) return {1, 0}; // balanced cut
    State st(p);
    Result r;
    for (int d : {2,3}) {
        Conf c(st, d, d == 2 ? 85 : 200);
        bool unresolved = c.test();
        r.calls += c.visits;
        if (!unresolved) {
            r.stage = d;
            break;
        }
    }
    return r;
}
int main(int argc, char **argv) {
    assert(argc == 6);
    int jobs = stoi(argv[1]), part = stoi(argv[2]), parts = stoi(argv[3]);
    assert(1 <= jobs && jobs <= 24 && 0 <= part && part < parts && parts <= 128);
    ifstream input(argv[4]);
    assert(input.good());
    ofstream output(argv[5]);
    output.exceptions(ios_base::badbit | ios_base::failbit);
    int key = 0;
    array<int, 4> count{};
    for (;;) {
        vector<pair<int, Packing>> data;
        string line;
        while (data.size() < 2048 && getline(input, line)) {
            int id = key++;
            if (id % parts != part) continue;
            istringstream row(line);
            Packing p{};
            for (B &x : p) {row >> x; assert(!row.fail());}
            row >> ws; assert(row.eof());
            B v=ground(p);
            assert(wt(v)<=MAX_POINTS && v==low(wt(v)) && connected(p,MAX_NODES));
            for(int i=0;i<MAX_NODES;i++){
                assert(wt(p[i])==3);
                for(int j=0;j<i;j++)assert(wt(p[i]&p[j])<=1);
            }
            data.emplace_back(id, p);
        }
        if(data.empty()) break;
        atomic<int> cursor{0};
        vector<Result> results(data.size());
        vector<thread> team;
        for(int t=0;t<jobs;t++)team.emplace_back([&]{
            while(true){
                int i=cursor.fetch_add(1,memory_order_relaxed);
                if(i>=int(data.size()))return;
                results[i]=solve(data[i].second);
            }
        });
        for(auto &t:team)t.join();
        for(size_t i=0;i<data.size();i++){
            auto [id,p] = data[i];
            auto [stage,calls] = results[i];
            assert(0<=stage && stage<=3);
            count[stage]++;
            output << id << " " << wt(ground(p)) << " " << stage << " " << calls << "\n";
        }
    }
    assert(input.eof() && key==2950247);
    output.close();
    cout << "shard " << part << "/" << parts << "  cut " << count[1]
         << "  search2 " << count[2] << "  search3 " << count[3]
         << "  for CNF " << count[0] << endl;
}
