// The test of positivity in Section 6.
// Input is the output of scripts/integer_rows.py. Use scripts/check_rows.sh.
// Integer overflow is fatal in the supplied build command.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>
using I = std::int64_t;
using Wide = __int128_t;
struct Batch { I count=0; Wide total=0; };
struct Edge { int smaller, slot; };
struct Test {
    int id, n, horizon, marked;
    I constant, fee;
    int pred[10]={};
    I rank[10]={},inv[10][10]={},tail[10][10]={};
    int full;
    std::vector<int> ideals;
    std::vector<std::vector<int>> above;
    std::vector<std::vector<Edge>> last;
    std::vector<std::vector<I>> charge,lower;
    std::vector<std::vector<Batch>> data;
    I visits=0;
    int depth=0;

    [[noreturn]] void fail(const char *msg) const {
        std::cerr << "Row " << id << " failed at " << msg << std::endl;
        std::abort();
    }
    void parse(int expected, const std::string& line) {
        id=expected;
        std::istringstream input(line);
        int row=0;
        input >> row >> n >> horizon >> marked >> constant >> fee;
        if(!input || row!=id || n<4 || n>10 || horizon<1 || horizon>31) fail("header");
        for(int i=0;i<n;++i) input >> pred[i];
        for(int i=0;i<n;++i) input >> rank[i];
        for(int i=0;i<n;++i) for(int j=0;j<n;++j) input >> inv[i][j];
        for(int i=0;i<n;++i) for(int j=0;j<n;++j) input >> tail[i][j];
        std::string extra;
        if(!input || (input >> extra)) fail("coefficient count");
        for(int i=0;i<n;++i) {
            if(pred[i]<0 || pred[i]>=(1<<i) || rank[i]<0) fail("prefix");
            for(int j=0;j<n;++j) if(tail[i][j]<0) fail("tail");
        }
    }

    void setup() {
        full=(1<<n)-1;
        above.resize(full+1); last.resize(full+1);
        std::vector<bool> ideal(full+1,true);
        for(int U=0;U<=full;++U) {
            for(int i=0;i<n;++i) if((U>>i&1) && (pred[i]&U)!=pred[i]) ideal[U]=false;
            if(ideal[U]) ideals.push_back(U);
        }
        // Increasing masks put each strict subset first.
        for(int U : ideals) {
            for(int V : ideals) if((V&U)==U) above[U].push_back(V);
            for(int i=0;i<n;++i)
                if((U>>i&1) && ideal[U^(1<<i)]) last[U].push_back({U^(1<<i),U*n+i});
        }
        data.assign(horizon+1,std::vector<Batch>(full+1));
        charge.assign(horizon+2,std::vector<I>((full+1)*n));
        lower.assign(horizon+2,std::vector<I>(full+1));
        for(int k=0;k<=horizon+1;++k) {
            for(int U:ideals) {
                int r=k+__builtin_popcount(static_cast<unsigned>(U));
                for(auto e:last[U]){
                    int i=e.slot%n;
                    I c=r*rank[i];
                    for(int j=i+1;j<n;++j) if(U>>j&1) c+=inv[i][j];
                    for(int j=0;j<n;++j) if(r>horizon+1+j) c+=tail[i][j];
                    charge[k][e.slot]=c;
                }
            }
            // Minimum future charge when all remaining named points follow
            // immediately. Nonnegative rank and tail coefficients imply that
            // postponing any named point cannot decrease its charge.
            auto& L=lower[k];
            for(int U:ideals) L[U]=std::numeric_limits<I>::max();
            L[full]=0;
            for(auto it=ideals.rbegin();it!=ideals.rend();++it) {
                int U=*it;
                if(L[U]==std::numeric_limits<I>::max()) fail("disconnected ideals");
                for(auto e:last[U])
                    L[e.smaller]=std::min(L[e.smaller],L[U]+charge[k][e.slot]);
            }
        }
    }

    void visit(int k,int forced) {
        // Count nonempty histories, omitting the one root call per packet.
        if(k>0) ++visits;
        depth=std::max(depth,k);
        // All other entries are logically zero and are never read.
        auto& current=data[k];
        const auto& cost=charge[k];
        for(int U : above[forced]) {
            Batch b;
            if(k==0) {
                if(U==0) b={1,constant};
            } else {
                b=data[k-1][U];  // last step was the kth exterior point
                if(k==1 && (U&marked)!=marked) b.total+=Wide(b.count)*fee;
            }
            for(auto e : last[U]) if((e.smaller&forced)==forced) {
                const auto& t=current[e.smaller];
                b.count+=t.count;
                b.total+=t.total+Wide(t.count)*cost[e.slot];
            }
            current[U]=b;
        }
        if(current[full].count<=0 || current[full].total<=0) fail("strict positivity");
        if(k==0) {
            for(int g:ideals) if((g&1) && (g&6)) visit(1,g);
            return;
        }
        // A next observation g needs recursion precisely if some U above it
        // has negative adjusted total. Nonnegative adjusted totals suffice.
        std::vector<int> bad;
        const auto& L=lower[k+1];
        for(int U:above[forced])
            if(current[U].total+Wide(current[U].count)*L[U]<0) bad.push_back(U);
        if(bad.empty()) return;
        if(k==horizon) fail("unclosed branch");
        for(int g:above[forced]) for(int U:bad) if((g&U)==g) {
            visit(k+1,g);
            break;
        }
    }
};

int main() {
    std::vector<std::string> lines;
    std::string s;
    while(std::getline(std::cin,s)) lines.push_back(s);
    if(lines.size()!=2873) { std::cerr<<"Expected 2873 rows\n"; return 2; }
    I histories=0;
    int depth=0,passed=0;
    #ifdef _OPENMP
    #pragma omp parallel for schedule(dynamic,1) reduction(+:histories,passed) reduction(max:depth)
    #endif
    for(int i=0;i<int(lines.size());++i) {
        Test t;
        t.parse(i+1,lines[i]);
        t.setup();
        t.visit(0,0);
        ++passed;
        histories+=t.visits;
        depth=std::max(depth,t.depth);
    }
    if(passed!=2873) return 1;
    std::cout << "All " << passed << " rows passed. Nonempty histories " << histories
              << ", maximum depth " << depth << ".\n";
}
