#include<bits/stdc++.h>
#include<omp.h>
using namespace std;
using word=uint64_t;
int W;
bool clique(const vector<word>&A,word*s,int k){
 if(k==1){for(int i=0;i<W;i++)if(s[i])return true;return false;}
 word *r=s+W;
 for(int i=0;i<W;i++)while(s[i]){
  int v=64*i+__builtin_ctzll(s[i]);s[i]&=s[i]-1;
  const word *a=A.data()+v*W;int cnt=0;
  if(k==2){for(int j=i;j<W;j++)if(s[j]&a[j])return true;continue;}
  fill(r,r+i,0);
  for(int j=i;j<W;j++){r[j]=s[j]&a[j];cnt+=__builtin_popcountll(r[j]);}
  if(cnt>=k-1&&clique(A,r,k-1))return true;
 }
 return false;
}
int main(int argc,char**argv){
 int n=atoi(argv[1]),p=atoi(argv[2]);assert(n%p==0);
 auto shift=[&](int i){return i%p==p-1?i+1-p:i+1;};
 vector<unsigned char>g(n*n,255);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int c=getchar()-48;assert(0<=c&&c<=2);g[i*n+j]=g[j*n+i]=c;}
 assert(getchar()==10&&getchar()==EOF);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)assert(g[i*n+j]==g[shift(i)*n+shift(j)]);
 cout<<"PASS automorphism of order "<<p<<" on "<<n<<" vertices"<<endl;W=(n+63)/64;
 for(int c=0;c<3;c++){
  int k=atoi(argv[3+c]);vector<word>A(n*W);
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(g[i*n+j]==c)A[i*W+j/64]|=1ULL<<(j%64);
  double t=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,1)
  for(int i=0;i<n;i+=p){
   // Rotate the smallest occupied block so that one member is its first vertex.
   vector<word>s(k*W);copy_n(A.data()+i*W,W,s.data());
   if(clique(A,s.data(),k-1))abort();
  }
  cout<<"PASS color "<<c<<" avoids K"<<k<<" in "<<omp_get_wtime()-t<<"s"<<endl;
 }
 cout<<"PASS all"<<endl;
}
