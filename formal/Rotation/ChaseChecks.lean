import Rotation.PackingStep
import Rotation.BinadeBound

noncomputable section
namespace Rotation.Chase

structure Row where
  c : ℝ
  d : ℝ
  A : ℝ
  B : ℝ
  rcap : ℝ
  l : ℝ
  H : ℝ
  J : ℝ
  z : ℝ
  top : ℝ
  alpha : ℝ
  bot : ℝ
  omega : ℝ
  s : ℝ
  v : ℝ
  L : ℝ
  M : ℝ
  factor : ℝ
  δ : ℝ
  slack : ℝ

def K : ℝ := 100001/100000

structure Checks (q : Row) (u r T : ℝ) : Prop where
  up : 0 < u
  us : u ≤ 1
  rp : 0 < r
  square : u = r^2
  tp : 0 < T
  fp : 0 < q.factor
  ds : 0 < q.δ
  sp : 0 < q.slack
  prod : T = u*r
  cp : 0 < q.c
  dp : 0 < q.d
  ap : 0 < q.A
  ab : q.A ≤ q.B
  rp0 : 0 < q.rcap
  lp : 1 ≤ q.l
  al : q.l ≤ q.H
  hh : q.H ≤ 2
  jp : 0 < q.J
  zp : 0 < q.z
  top : 0 < q.top
  alpha : 2/3 ≤ q.alpha
  bot : 0 < q.bot
  omega : 2/3 ≤ q.omega
  future : q.l ≤ q.s
  band : q.s ≤ q.v
  mp : 1 ≤ q.M
  endpt : q.v*q.M ≤ 2
  tiny : q.c*T ≤ 1/3
  enlarge : q.c+(1+q.c*T)*q.δ/128 ≤ q.d
  k : (1+q.δ*T/128)^2 ≤ q.factor
  radius : 4*(q.c*T) ≤ q.rcap^2
  floor : (1+q.c*T)*q.A ≤ 1-q.d*T-q.factor*q.rcap
  ceiling : 1+q.d*T+q.factor*q.rcap ≤ (1-q.c*T)*q.B
  lo : 1 ≤ q.A*q.l
  room0 : 2*u+q.A*(u*q.slack) ≤ q.A*(q.H-q.l)
  room : 2*u+q.A*(q.z*r*q.rcap) ≤ q.A*(q.H-q.l)
  jump : (q.factor*q.J+2*q.B*q.d*r)*q.H+q.B*q.slack < 2
  margin : q.z+r*q.H*q.factor ≤ q.top
  volume : q.d*q.H*((q.factor+2*q.B*q.d*r/q.J)*q.H+q.B*q.z*r) < q.z
  ma : 4*q.c*q.top^2*r ≤ q.alpha*(1-q.c*T-q.alpha)
  mb : 4*q.c*q.bot^2*r ≤ q.omega*(1-q.c*T-q.omega)
  lower : 4*q.c*q.bot < q.omega*q.J
  qlo : q.bot ≤ (q.bot*q.A-q.factor*r)*q.s
  room1 : 2*u+q.A*(2*q.d*T*q.v*q.M+u*q.slack) ≤ q.A*(q.v-q.s)
  test1 : (q.factor*(4*q.c*q.top/q.alpha)+4*q.B*q.d*r)*q.v+q.B*q.slack < 4
  result : 2*q.d*q.v ≤ q.L
  phase : q.L ≤ q.M*(q.bot*q.J)
  test2 : (q.factor*(q.L/q.bot)+4*q.B*q.d*r*q.M)*q.v+q.B*q.slack < 4
  last : q.d*q.v < q.bot*q.J

def fine : Row :=
  ⟨7/8,883/1000,993/1000,1007/1000,62/10000,1008/1000,101/100,194/100,94/100,
     963/1000,92/100,53/100,97/100,1054/1000,1056/1000,187/100,182/100,K,1,1/10000⟩

def medium : Row :=
  ⟨2/3,675/1000,97/100,103/100,26/1000,1033/1000,1045/1000,182/100,815/1000,
     885/1000,84/100,57/100,90/100,117/100,118/100,16/10,157/100,K,1,1/10000⟩

set_option maxHeartbeats 800000 in
theorem fine_ok {u r : ℝ} (up : 0 < u) (us : u ≤ 1/2048) (rp : 0 < r) (sq : u=r^2) :
    Checks fine u r (u*r) := by
  have rs : r ≤ 1/45 := by nlinarith
  have tp := mul_pos up rp
  have tt := mul_le_mul us rs rp.le (by norm_num)
  have kk : (1+u*r/128)^2 ≤ K := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (show 1+u*r/128 ≤ 1+(1/2048*(1/45))/128 by linarith only [tt]) 2)
    norm_num [K]
  constructor <;> norm_num [fine,K] <;> first | assumption | linarith only [up,us,rp,sq,rs,tp,tt,kk]

set_option maxHeartbeats 800000 in
theorem medium_ok {u r : ℝ} (up : 0 < u) (us : u ≤ 1/256) (rp : 0 < r) (sq : u=r^2) :
    Checks medium u r (u*r) := by
  have rs : r ≤ 1/16 := by nlinarith
  have tp := mul_pos up rp
  have tt := mul_le_mul us rs rp.le (by norm_num)
  have kk : (1+u*r/128)^2 ≤ K := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (show 1+u*r/128 ≤ 1+(1/256*(1/16))/128 by linarith only [tt]) 2)
    norm_num [K]
  constructor <;> norm_num [medium,K] <;> first | assumption | linarith only [up,us,rp,sq,rs,tp,tt,kk]

end Rotation.Chase
