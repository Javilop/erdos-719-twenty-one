// Optional stress test. Stream one graph6 complement per line from geng.
// The 12 low bits of a word encode a set. g[x] is the neighbourhood
// in the missing graph H. A witness is checked in Q, the present graph.
// The proof in MATCHING-CUTS.md does not use this enumeration.
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error Require assertions
#endif
using U=unsigned;
constexpr U all=(1u<<12)-1;
U g[12],M[6],block[6];
int m,target,cutoff;
long long counts[9];
U bit(U x){assert(x);return x&-x;}
U adj(U x){return g[countr_zero(x)];}
U nbr(U S){U N=0;for(;S;S&=S-1) N|=adj(S);return N;}
int edges(U S){int k=0;while(S){U x=bit(S);S^=x;k+=popcount(adj(x)&S);}return k;}
int cross(U S){int a=popcount(S);return a*(12-a)-(m-edges(S)-edges(all^S));}
void witness(U S){
  assert(!(S&~all) && cross(S)>=target);
  int actual=0;
  for(int j=0;j<12;j++)if(S&(1u<<j))actual+=popcount((all^S)&~g[j]);
  assert(actual==cross(S) && actual>=target);
}
bool matching(U S,int need){
  if(!need)return true;
  while(popcount(S)>=2*need){
    U u=bit(S);S^=u;
    for(U A=adj(u)&S;A;A&=A-1)
      if(matching(S^bit(A),need-1)){M[need-1]=u|bit(A);return true;}
  }
  return false;
}
// Find disjoint attachments to k of the matching edges.
bool assign(U mask,U W,int k,int n,int r=0){
  if(!k){
    U used=0;for(int i=0;i<r;i++)used|=block[i];
    for(U a=mask;a;a&=a-1){
      U v=M[countr_zero(a)],x=bit(W);W^=x;block[r++]=v|x;used|=v|x;
    }
    if(r==3){block[3]=all^used;assert(n==3);}
    return true;
  }
  for(U a=mask;a;a&=a-1){
    U v=M[countr_zero(a)];
    for(U B=nbr(v)&W;B;B&=B-1){
      block[r]=v|bit(B);
      if(assign(mask^bit(a),W^bit(B),k-1,n,r+1))return true;
    }
  }
  return false;
}
// Enumerate the three or ten bisections of the blocks.
void average(int b,int r){
  U total=0;int t=0;
  for(int i=0;i<b;i++){
    assert(popcount(block[i])==12/b && !(block[i]&total));
    total|=block[i];t+=edges(block[i]);
  }
  assert(total==all && t>=r);
  // Mean crossing size of Q exceeds target-1.
  assert((66-m-b*(12/b)*(12/b-1)/2+t)*b>(target-1)*2*(b-1));
  for(int j=1;j<b;j++)for(int k=0;k<(b==4?1:j-1);k++){
    U S=block[0]|block[j]|(b==4?0:block[k+1]);
    if(cross(S)>=target){witness(S);return;}
  }
  assert(false);
}
int small(U active){
  int s=popcount(active);
  if(s<=8){
    U X=active;
    while(popcount(X)<8)X|=bit(all^X);
    assert(m*16>28*(target+m-37));
    for(U A=X;A;A&=A-1)for(U B=A^bit(A);B;B&=B-1){
      U S=X^bit(A)^bit(B);if(cross(S)>=target){witness(S);return 2;}
    }
    assert(false);
  }
  assert(s==9&&m==16);
  for(U A=active;A;A&=A-1)for(U B=A^bit(A);B;B&=B-1){
    U S=bit(A)|bit(B);
    if(popcount(adj(A))+popcount(adj(B))-2*edges(S)<=5){witness((all^active)|S);return 3;}
  }
  assert(false);
}
int check(){
  int n=cutoff;
  while(n&&!matching(all,n))n--;
  U W=all;
  for(int j=0;j<n;j++){block[j]=M[j];W^=M[j];}
  if(n==cutoff){
    while(W){U x=bit(W);W^=x;U y=bit(W);W^=y;block[n++]=x|y;}
    average(6,cutoff);return 0;
  }
  assert(m!=11 && !edges(W));
  while(popcount(W)>6)W^=bit(W);
  if(n>=3 && assign((1u<<n)-1,W,6-n,n)){average(4,6);return 1;}
  U active=nbr(all);
  if(popcount(active)<=(n==4?9:8))return small(active);
  for(int i=0;i<n;i++){
    // Five unmatched vertices touching only the i-th matching edge,
    // or all four unmatched vertices at matching size four.
    U Y=W&~nbr((all^W)^M[i]);
    if(n==4&&Y!=W)continue;
    if(n<4&&popcount(Y)<5)continue;
    U v=nbr(Y);
    if(popcount(v)>1) continue;
    if(n==4){witness(Y|v);return 4;}
    if(v){while(popcount(Y)>5)Y^=bit(Y&~bit(Y&adj(v)));witness(Y|v);return 5;}
    return small(active);
  }
  assert(n<=3 && popcount(W)==6);
  // Only the two-centre case can remain.
  U Z=nbr(W);
  assert(popcount(Z)==2);
  U x=bit(Z),y=Z^x;
  if(popcount(adj(x)&W)<popcount(adj(y)&W))swap(x,y);
  U R=adj(x)&W,T=adj(y)&W;
  U w=(T&~R)?bit(T&~R):bit(W^R);
  U A=(W^w)|x;
  if(cross(A)>=target){witness(A);return 6;}
  assert(m==13 && R==T && popcount(adj(x))==6);
  if(popcount(R)<=3){witness(W^bit(R));return 7;}
  U S=R;while(popcount(S)>4)S^=bit(S);
  witness(S|x|y);return 8;
}
int main(int argc,char**argv){
  assert(argc==2);m=atoi(argv[1]);assert(m==16||m==13||m==11);
  target=m==16?30:31;
  cutoff=m==16?5:m==13?4:2;
  string line;long long total=0;
  ios::sync_with_stdio(false);
  while(getline(cin,line)){
    assert(line.size()==12&&line[0]=='K');
    for(char c:line)assert(c>=63&&c<=126);
    memset(g,0,sizeof g);int k=0;
    for(int j=1;j<12;j++)for(int i=0;i<j;i++,k++)if((line[1+k/6]-63)&(32>>(k%6))){
      g[i]|=1u<<j;g[j]|=1u<<i;
    }
    assert(edges(all)==m);for(auto a:g)assert(popcount(a)<=6);
    int idx=check();counts[idx]++;total++;
  }
  assert(cin.eof()&&!cin.bad());
  assert(total==(m==16?2743400:m==13?116688:12533));
  cout<<"edges "<<m<<" total "<<total<<" cases";for(auto a:counts)cout<<" "<<a;cout<<"\n";
}
