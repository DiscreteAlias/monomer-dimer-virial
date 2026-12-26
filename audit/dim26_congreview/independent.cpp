// Independent small-case verification. Compile with g++ -O2 -std=c++17.
// Build BOTH sides, before the central quotient. No word is discarded for
// its total cost or its half pattern when enumerating possible thetas.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Quat=array<int,4>;
using Edges=array<int,8>;
Quat mult(Quat a, Quat b, int m) {
    Quat c={};
    // i,j,k multiply cyclically. Index of product, ignoring the sign, is xor.
    for(int i=0;i<4;++i) for(int j=0;j<4;++j){
        int sign=i==0||j==0||j==i%3+1 ? 1 : -1;
        c[i^j]+=sign*a[i]*b[j];
    }
    for(int& x:c) x=(x%m+m)%m;
    return c;
}
struct Graph {
    int k, m, g, depth, goal, n;
    vector<Quat> S,Z; vector<int> inv;
    int encode(Quat a, int b){
        for(int x:a)if(x&1){
            for(int y:a)b=m*b+inv[x]*y%m;
            return b;
        }
        assert(false); return -1;
    }
    vector<Edges> adj;
    void build() {
        vector<pair<Quat,int>> points;
        unordered_map<int,int> label;
        auto enroll=[&](Quat a,int b){
            auto result=label.emplace(encode(a,b),points.size());
            if(result.second)points.emplace_back(a,b);
            return result.first->second;
        };
        enroll({1,0,0,0},0);
        vector<Edges> raw;
        for(size_t r=0;r<points.size();r++){
            auto [a,b]=points[r]; Edges e={};
            for (int i=0;i<k;i++){
                Quat s=S[i];
                if(b)for(int j=1;j<4;j++)s[j]*=-1;
                e[i]=enroll(mult(a,s,m),1-b);
            }
            raw.push_back(e);
        }
        cout<<"k="<<k<<", raw graph order="<<raw.size()<<", central quotient order="<<Z.size()<<"\n";
        // Compute central orbits in the entire bipartite graph.
        vector<int> orb(raw.size(),-1); int N=0;
        for(size_t r=0;r<points.size();r++) if(orb[r]<0){
            auto [a,b]=points[r];
            for(Quat z:Z){
                int i=label.at(encode(mult(z,a,m),b));
                assert(orb[i]<0); orb[i]=N;
            }
            N++;
        }
        assert(N== (k==6?131072:1024));
        cout<<"quotient graph order="<<N<<"\n";
        adj.resize(N); for(auto&e:adj)e.fill(-1);
        for(size_t r=0;r<points.size();r++) for(int i=0;i<k;i++){
            int v=orb[r],w=orb[raw[r][i]];
            assert(raw[raw[r][i]][i]==(int)r);
            assert(adj[v][i]<0||adj[v][i]==w);
            adj[v][i]=w;
        }
        for(Edges e:adj) assert((int)set<int>(e.begin(),e.begin()+k).size()==k);
    }
    struct Path {int first,last,d,h,word;};
    vector<vector<Path>> paths;
    vector<int> count; int ball=0,total=0,candidates=0;
    void enumerate(int v,int first,int last,int d,int h,int word=0){
        if(d<g/2){assert(++count[v]==1);++ball;}
        if(d){
            paths[v].push_back({first,last,d,h,word}); ++total;
            // Counter only. Never used for pruning.
            if(k==6 ? (d>=4&&h<=4-2*abs(d-6)) : (d>=2&&h<=3-2*abs(d-3))) ++candidates;
        }
        if(d<depth) for(int i=0;i<k;++i) if(last!=i)
            enumerate(adj[v][i],d?first:i,i,d+1,h+(d&&last/n==i/n),10*word+i+1);
    }
    void verify(){
        count.resize(adj.size()); paths.resize(adj.size());
        enumerate(0,-1,-1,0,0);
        cout<<"unique ball size="<<ball<<", all nonempty paths="<<total<<", reference candidate count="<<candidates<<"\n";
        long long triples=0,reference=0;
        bool same=false; int least=1000, leastWithin=1000; map<array<int,3>,int> mins;
        for(const auto &group:paths){
            for(size_t i=0;i<group.size();i++) for(size_t j=0;j<i;j++) for(size_t l=0;l<j;l++){
                Path a=group[i], b=group[j], c=group[l];
                auto branch=[&](int x,int y,int z){
                    if(x==y||x==z||y==z)return -1;
                    return (x/n==y/n&&x/n==z/n)?3:1;
                };
                int f=branch(a.first,b.first,c.first),s=branch(a.last,b.last,c.last);
                if(f<0||s<0)continue;
                ++triples;
                int L=a.d+b.d+c.d;
                int w=4*L+2*(a.h+b.h+c.h)+f+s;
                if(w==goal&&least>goal) cout<<"short witness labels (1-based) "<<a.word<<" "<<b.word<<" "<<c.word<<"\n";
                if(!same&&w==goal){
                    auto voltage=[&](Path p){int r=0;for(int y=p.word;y;y/=10)r=(y%10>n)-r;return r;};
                    if(voltage(a)==voltage(b)&&voltage(a)==voltage(c)) {
                        same=true;
                        cout<<"equal-voltage witness "<<a.word<<" "<<b.word<<" "<<c.word<<" displacement="<<voltage(a)<<"\n";
                    }
                }
                least=min(least,w);
                if(L<=(k==6?20:10)){
                   leastWithin=min(leastWithin,w);
                   array<int,3> x={a.d,b.d,c.d};sort(x.begin(),x.end());
                   int& old=mins[x]; if(old==0||old>w)old=w;
                }
                auto accepted=[&](Path p){return k==6?(p.d>=4&&p.h<=4-2*abs(p.d-6)):(p.d>=2&&p.h<=3-2*abs(p.d-3));};
                if(accepted(a)&&accepted(b)&&accepted(c))++reference;
            }
        }
        cout<<"all triples="<<triples<<", reference triples="<<reference<<", minimum cost="<<least<<", minimum within length cutoff="<<leastWithin<<"\n";
        for(auto p:mins)cout<<"("<<p.first[0]<<","<<p.first[1]<<","<<p.first[2]<<") -> "<<p.second<<"\n";
        assert(least>=goal);
    }
    Graph(int colors):k(colors),m(k==6?128:32),g(k==6?12:6),depth(k==6?8:4),goal(k==6?84:46),n(k/2){
        inv.resize(m); for(int i=1;i<m;i+=2)for(int j=1;j<m;j+=2)if(i*j%m==1)inv[i]=j;
        if(k==6) {
            for(int sign:{1,-1})for(int a=1;a<=3;a++){Quat x={2,0,0,0};x[a]=sign;S.push_back(x);}
            Z={{1,0,0,0},{1,64,64,64}};
        } else {
            for(int parity:{1,-1})for(int x:{-1,1})for(int y:{-1,1})S.push_back({2,x,y,parity*x*y});
            Z={{1,0,0,0},{1,16,16,0},{1,0,16,16},{1,16,0,16}};
        }
        build(); verify();
    }
};
int main(){Graph(6);Graph(8);}
