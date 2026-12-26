#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int n; U full,A[64];
bool get(U S,int groups,int target,bool rep);
bool extend(U av,U rest,int groups,int target,int have,bool rep){
 if(have>=target)return true;
 if((have>1||!rep) && get(rest,groups-1,target-have,rep))return true;
 while(av){U b=av&-av;av-=b;U N=A[__builtin_ctzll(b)];
 if(extend(av&N,rest&~N&~b,groups,target,have+1,rep))return true;}
 return false;
}
bool get(U S,int groups,int target,bool rep){
 if(target<=0)return true;
 if(!S||groups==0)return false;
 if(rep&&groups>=target)return true;
 if(!rep&&__builtin_popcountll(S)<target)return false;
 while(S){U b=S&-S;S-=b;U N=A[__builtin_ctzll(b)];
 if(extend(S&N,S&~N,groups,target,1,rep))return true;}
 return false;
}
bool solve(int k,int t,bool rep){
 // If every chosen group is a singleton, the free repetition bound suffices.
 if(rep&&k>=t)return true;
 return extend(A[0],full&~A[0]&~1ULL,k,t,1,rep);
}
int main(int argc,char**argv){
 n=atoi(argv[1]);int rc=atoi(argv[2]),extra=atoi(argv[3]),k=9-extra;full=(1ULL<<n)-1;
 int lim=1<<(n/2);
 vector<int>units;for(int i=2;i<=n/2;i++)if(gcd(n,i)==1)units.push_back(i);
 int count=0;
 for(int mask=1;mask<lim;mask++){
  bool valid=true;for(int a:units){
   int z=0;for(int j=mask;j;j&=j-1){int y=((__builtin_ctz(j)+1)*a)%n;z|=1<<(min(y,n-y)-1);}
   if(z<mask){valid=false;break;}
  }if(!valid)continue;
  U T=0;for(int j=0;j<n/2;j++)if(mask>>j&1)T|=1ULL<<(j+1)|1ULL<<(n-1-j);
  for(int j=0;j<n;j++)A[j]=((T<<j)|(T>>(n-j)))&full;
  if(solve(k,k+extra+1,true))continue;
  for(int j=0;j<n;j++)A[j]^=full^(1ULL<<j);
  if(solve(9,rc+1,false))continue;
  cout<<"FOUND "<<n<<" "<<rc<<" "<<extra<<" "<<mask<<endl;
  if(++count==4)break;
 }
}
