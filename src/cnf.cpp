// Necessary constraints for a counterexample with packing number ten.
// Include the reduction routines, without the command-line front end.
#include <charconv>
#include <cstdlib>
#include <string>
#include <numeric>
#include "conditions.hpp"
struct Formula {
    static constexpr int Y=1, Z=-1;
    int nv=1, nc=1;
    string s="1 0\n";
    size_t start=0;
    bool done=false;
    void lit(int x){
        if(x==Z || done)return;
        if(x==Y){done=true;return;}
        assert(x && abs(x)<=nv);
        char a[16];
        auto w=to_chars(a,a+15,x);
        assert(w.ec==errc());
        *w.ptr=' ';
        s.append(a,w.ptr+1);
    }
    void end(){
        if(done){s.resize(start);done=false;}
        else{++nc;s+="0\n";}
        start=s.size();
    }
    Formula(){start=s.size();}
    void add(initializer_list<int> r){for(int x:r)lit(x);end();}
    // Return a literal which may hold only when at least k inputs hold.
    vector<int> at(const vector<int>& a,int k){
        assert(k>=0);
        vector<int> r(k+1,Z);r[0]=Y;
        int w=0;
        for(int x:a)if(x!=Z){
            w=min(k,w+1);
            for(int j=w;j>=1;--j){
                if(x==Y){r[j]=r[j-1];continue;}
                if(r[j-1]==Y && r[j]==Z){r[j]=x;continue;}
                int u=++nv;
                add({-u,r[j],x});
                add({-u,r[j-1]});
                r[j]=u;
            }
        }
        return r;
    }
    void list(const vector<int>& a,int k){
        if(k<=0)return;
        if(k>int(a.size())){add({});return;}
        add({at(a,k)[k]});
    }
    void output(const string& path){
        ofstream f(path);f.exceptions(ios_base::badbit | ios_base::failbit);
        f<<"p cnf "<<nv<<" "<<nc<<"\n"<<s; f.close();
    }
};
struct Cnf : Formula {
    const Conf& c;
    int n;
    int T[N][N][N], p[N][N], t[WS*64];
    B adj[N][N]{}, near[N]{};
    bool bit(int code,int mask){return (code&mask)!=0;}
    Cnf(const Conf& co,int depth,int features):c(co),n(c.n){
        for(int i=0;i<N;i++)for(int j=0;j<N;j++){
            p[i][j]=Z;
            fill(T[i][j],T[i][j]+N,Z);
        }
        fill(t,t+WS*64,Z);
        c.on.iter([&](int i){
            B row=c.t[i];
            t[i]=c.core.has(i) ? Y:++nv;
            each(row,[&](int x){
                near[x]|=row^b(x);
                each(row^b(x),[&](int y){
                    int z=id(row^b(x)^b(y));
                    T[x][y][z]=t[i];adj[x][y]|=b(z);
                    if(p[x][y]==Z)p[x][y]=p[y][x]=++nv;
                    add({-t[i],p[x][y]});
                });
            });
        });
        c.on.iter([&](int i){
            c.neg[i].iter([&](int j){if(j<i && c.on.has(j))add({-t[i],-t[j]});});
            if(depth>=3)for(auto [j,l]:c.third[i])if(j<i && l<j && c.on.has(j) && c.on.has(l)){
                add({-t[i],-t[j],-t[l]});
            }
            if(depth==4)for(auto [j,l,k]:c.forks[i])if(j<i && l<j && k<l && c.on.has(j) && c.on.has(l) && c.on.has(k)){
                add({-t[i],-t[j],-t[l],-t[k]});
            }
        });
        int D4[N][N]{},M4[N]{};
        if(bit(features,1024)){
            for(int x=0;x<n;x++){
                M4[x]=++nv;
                each(near[x],[&](int j){
                    if(j>x){
                        vector<int> degree;
                        each(adj[x][j],[&](int u){degree.push_back(T[x][j][u]);});
                        D4[x][j]=D4[j][x]=at(degree,4)[4];
                    }
                    add({-M4[x],-p[x][j],D4[x][j]});
                });
            }
        }
        vector<int> pairs;
        for(int x=0;x<n;x++){
            vector<int> q;
            each(near[x],[&](int j){
                q.push_back(p[x][j]);
                if(x>=j)return;
                pairs.push_back(p[x][j]);
                // A used pair occurs at least three times.
                B w=adj[x][j];assert(wt(w)>=3);
                each(w,[&](int k){
                    each(w&low(k),[&](int a){
                        lit(-p[x][j]);each(w^b(k)^b(a),[&](int z){lit(T[x][j][z]);});end();
                    });
                });
            });
            vector<int> sz=at(q,features==15 ? 7 : 11);
            add({sz[5]});
            // In a link of order five or six every vertex must have
            // one degree to spare above the irreducible lower bound.
            if(bit(features,128))each(near[x],[&](int j){
                each(near[x]&low(j),[&](int y){
                    add({sz[7],-p[x][j],-p[x][y],T[x][j][y]});
                });
            });
            auto R=[&](int a,int b){int z=T[x][a][b];return z==Y?Z:z;};
            each(near[x],[&](int j){
                B z=near[x]^b(j);
                // At most one non-neighbor of j within a link of order <= 6.
                each(z,[&](int a){each(z&low(a),[&](int h){
                    add({sz[7],-p[x][j],-p[x][a],-p[x][h],R(j,a),R(j,h)});
                });});
            });
            if(bit(features,1)){
                // Two supported vertices cannot become isolated upon deleting two vertices.
                each(near[x],[&](int j){each(near[x]&low(j),[&](int k){
                    B common=adj[x][j]&adj[x][k];
                    each(common,[&](int a){each(common&low(a),[&](int h){
                        lit(-p[x][j]);lit(-p[x][k]);
                        B other=~(b(a)|b(h));
                        each(adj[x][j]&other,[&](int u){lit(R(j,u));});
                        each(adj[x][k]&other,[&](int u){if(u!=j)lit(R(k,u));});
                        end();
                    });});
                });});
            }
            if(bit(features,2)){
                // Each supported third vertex has to witness another tip.
                each(near[x],[&](int j){each(adj[x][j]&low(j),[&](int k){
                    each(adj[x][j]^b(k),[&](int z){
                        if(R(k,z)==Z)return;
                        lit(-R(j,k));lit(-R(j,z));
                        each(adj[x][j]&~(b(k)|b(z)),[&](int u){lit(R(j,u));});
                        each(adj[x][k]&~(b(j)|b(z)),[&](int u){lit(R(k,u));});
                        end();
                    });
                });});
            }
            if(bit(features,4)){
                // A matching of size two in a graph link cannot be reduced by the endpoints of its first edge.
                each(near[x],[&](int j){each(adj[x][j]&low(j),[&](int k){
                    B A=adj[x][j]^b(k),D=adj[x][k]^b(j);
                    each(near[x]&~(b(j)|b(k)),[&](int l){
                        each(adj[x][l]&~(b(j)|b(k))&low(l),[&](int w){
                            lit(-R(j,k));lit(-R(l,w));
                            each(A&~(b(l)|b(w)),[&](int u){lit(R(j,u));});
                            each(D&~(b(l)|b(w)),[&](int u){lit(R(k,u));});
                            end();
                        });
                    });
                });});
            }
            if(bit(features,64) && n<=13){
                vector<int> coeff;
                each(near[x],[&](int j){
                    coeff.push_back(-p[x][j]);coeff.push_back(-p[x][j]);
                    each(adj[x][j]&low(j),[&](int k){coeff.push_back(T[x][j][k]);});
                });
                int bound=2*int(q.size());
                if(bit(features,256)){
                    auto dp=at(coeff,bound+2);
                    add({dp[bound]});
                    // If q<=10, the enumerated near-minimum graph links
                    // have minimum degree at least four.
                    each(near[x],[&](int j){
                        vector<int> ed;
                        each(adj[x][j],[&](int y){ed.push_back(T[x][j][y]);});
                        auto v=at(ed,4);
                        add({dp[bound+2],sz[11],-p[x][j],v[4]});
                    });
                    vector<int> negq;
                    for(int i:q)negq.push_back(-i);
                    auto missing=at(negq,int(q.size()));
                    int hi=int(q.size());
                    if(hi>=7){
                        // Orders seven through nine require extra edges.
                        add({sz[10], missing[hi-6],dp[bound+1]});
                        add({sz[9], missing[hi-6],dp[bound+2]});
                    }
                } else list(coeff,bound);
            }
            if(bit(features,1024)){
                // Additional exact conditions at small graph orders.
                // A deficit below the third extra edge forces a degree
                // bound. Never apply the degree test at q >= 11.
                vector<int> coeff,nq;
                for(int l:q){coeff.push_back(-l);coeff.push_back(-l);nq.push_back(-l);}
                int hi=int(q.size()),bd=2*hi;
                each(near[x],[&](int j){
                    each(adj[x][j]&low(j),[&](int k){coeff.push_back(T[x][j][k]);});
                });
                auto dp=at(coeff,bd+8),missing=at(nq,hi);
                auto le=[&](int u){return u>=hi?Y:missing[hi-u];};
                add({dp[bd]});
                add({sz[10],le(6),dp[bd+1]});
                add({sz[9],le(6),dp[bd+4]});
                add({sz[9],le(7),dp[bd+8]});
                add({sz[11],le(6),dp[bd+3],M4[x]});
                if(hi>=11){auto Q=at(q,12);add({Q[12],le(10),dp[bd+1]});}
            }
        }
        if(features==15)list(pairs,c.requiredPairs());
        else{
            vector<int> freePairs;
            int k=c.requiredPairs();
            for(int i=0;i<n;i++)each(near[i]&low(i),[&](int j){
                bool forced=false;
                each(adj[i][j],[&](int y){if(T[i][j][y]==Y)forced=true;});
                if(forced)k--;
                else freePairs.push_back(p[i][j]);
            });
            list(freePairs,k);
        }
    }
};
// The profile only chooses valid additional constraints and redundant
// encodings. Each UNSAT claim is checked against its exact formula.
int main(int argc,char**argv){
    assert(argc==4);
    int profile=stoi(argv[1]);
    assert(profile>=4 && profile<=8);
    int d=profile==4?3:4,pr=profile==6?1:0;
    int feat=profile<=5?15:profile==6?207:profile==7?463:1167;
    ifstream f(argv[2]);assert(f.good());
    int ix;
    while(f>>ix){
        Packing p{};
        for(B &x:p){f>>x;assert(!f.fail());}
        State st(p);Conf c(st,d,0);
        assert(c.n>=11 && c.n<=16);
        if(profile>=6)assert(c.n<=13);
        assert(c.viable(c.on,c.core,true,false));
        c.prepare();c.conflicts();c.triples();
        if(d>3)c.fourth();
        if(pr){assert(c.probe(pr));assert(c.viable(c.on,c.core,true,false));}
        Cnf g(c,d,feat);
        string bare=string(argv[3])+"/"+to_string(ix);
        g.output(bare+".cnf");
        cout<<ix<<" "<<g.nv<<" "<<g.nc<<"\n";
    }
    assert(f.eof());
}
