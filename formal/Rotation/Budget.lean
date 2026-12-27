import Rotation.RelativeMinor
noncomputable section
namespace Rotation.Phase

/-- Parameters for a short interval starting near a binade boundary. -/
structure Table where
  c : ℝ
  l : ℝ
  w : ℝ
  H : ℝ
  L : ℝ
  M : ℝ
  v : ℝ
  h : ℝ
  Rmax : ℝ
  j : ℝ
  α : ℝ
  d : ℝ
  z : ℝ

/-- Every check is rational after replacing r and u by upper bounds. -/
structure Budget (q : Table) (u r T : ℝ) : Prop where
  up : 0 < u
  us : u ≤ 1
  rp : 0 < r
  sq : u = r^2
  prod : T = u*r
  tp : 0 < T
  cp : 0 < q.c
  ll : 1 ≤ q.l
  wpos : 0 < q.w
  Hpos : 0 < q.H
  small : q.H ≤ 2
  Lpos : 0 < q.L
  mlo : 1 ≤ q.M
  mhi : q.M < 2
  vp : 0 < q.v
  sep : 2*q.v < q.h
  maxpos : 0 < q.Rmax
  jp : 0 < q.j
  alo : 2/3 ≤ q.α
  dhi : 0 < q.d
  zp : 0 < q.z
  tiny : q.c*T ≤ 1/3
  radius : 4*(q.c*T) ≤ q.Rmax^2
  band : q.l+q.w + q.H*T/128 ≤ q.H
  near : q.H*(q.c+1/128) ≤ q.v
  lower : q.L ≤ q.l-q.v*T
  bot : 1+q.c*T + q.Rmax*q.H ≤ q.L
  top : q.l+q.w+q.v*T + q.Rmax*q.H ≤ (1-q.c*T)*q.M
  wide : q.Rmax*q.H^2 + (q.h+2*q.v)*T < q.w
  jump : q.j*q.H^2 + q.M*(q.h+2*q.v)*r ≤ 2*q.L
  direct : 4*q.c*q.d ≤ q.α*q.j
  indirect : 4*q.c*q.d^2*r ≤ q.α*(1-q.c*T-q.α)
  margin : q.z+r*q.H ≤ q.d
  volume : ((q.M-1)/2+u)*(q.H^2+q.z*r)*q.h < q.w*q.z

def wide : Table :=
  ⟨1/2,1006/1000,44/1000,1051/1000,1005/1000,1056/1000,535/1000,108/100,
    47/10000,177/100,94/100,83/100,806/1000⟩
def coarse : Table :=
  ⟨1/3,1022/1000,88/1000,1111/1000,1021/1000,1132/1000,38/100,77/100,
    181/10000,156/100,86/100,1,93/100⟩

theorem wide_budget {u r : ℝ} (up : 0 < u) (us : u ≤ 1/2048) (rp : 0 < r) (sq : u=r^2) :
    Budget wide u r (u*r) := by
  have rs : r ≤ 1/45 := by nlinarith
  have tp := mul_pos up rp
  have tt : u*r ≤ 1/92000 := (mul_le_mul us rs rp.le (by norm_num)).trans (by norm_num)
  have t₁ := mul_le_mul_of_nonneg_left rs up.le
  have t₂ := mul_le_mul_of_nonneg_right us rp.le
  constructor <;> norm_num [wide] <;> first | assumption | linarith only [up,us,rp,sq,rs,tp,tt,t₁,t₂]

theorem coarse_budget {u r : ℝ} (up : 0 < u) (us : u ≤ 1/256) (rp : 0 < r) (sq : u=r^2) :
    Budget coarse u r (u*r) := by
  have rs : r ≤ 1/16 := by nlinarith
  have tp := mul_pos up rp
  have tt : u*r ≤ 1/4096 := (mul_le_mul us rs rp.le (by norm_num)).trans (by norm_num)
  have t₁ := mul_le_mul_of_nonneg_left rs up.le
  have t₂ := mul_le_mul_of_nonneg_right us rp.le
  constructor <;> norm_num [coarse] <;> first | assumption | linarith only [up,us,rp,sq,rs,tp,tt,t₁,t₂]

variable {q : Table} {u r T a b R : ℝ}

theorem balance (h : Budget q u r T) (lo : 1-q.c*T ≤ a+b)
    (ha : 1/3 ≤ a) (jump : q.j*u ≤ R)
    (eq : a*R^2=|b| * (4*(q.c*T))) : q.d*R ≤ |b| * r := by
  have up := h.up
  have rp := h.rp
  have cp := h.cp
  have dp := h.dhi
  have ap : 0 < a := by linarith only [ha]
  have pp := (mul_pos h.jp up).trans_le jump
  rw [h.prod] at eq
  rcases le_total q.α a with big|small
  · have main := mul_le_mul big jump (mul_pos h.jp up).le ap.le
    apply le_of_mul_le_mul_left _ (show 0 < 4*q.c*u by positivity)
    linarith only [eq,mul_le_mul_of_nonneg_right main pp.le,
      mul_le_mul_of_nonneg_right h.direct (mul_pos up pp).le]
  have b₁ : q.α*(1-q.c*T-q.α) ≤ a*|b| := by
    linarith only [mul_nonneg (sub_nonneg.mpr small)
      (show 0 ≤ q.α+a-1+q.c*T by linarith only [h.alo,ha,mul_pos cp h.tp]),
      mul_le_mul_of_nonneg_left lo ap.le,mul_le_mul_of_nonneg_left (le_abs_self b) ap.le]
  have b₂ := h.indirect.trans b₁
  have test : (q.d*R)^2 ≤ (|b| * r)^2 := by
    apply le_of_mul_le_mul_left _ ap
    rw [h.sq] at eq
    linarith only [mul_le_mul_of_nonneg_right b₂ (mul_nonneg (abs_nonneg b) (sq_nonneg r)),
      congrArg (fun x : ℝ => q.d^2*x) eq]
  nlinarith only [test,mul_nonneg (abs_nonneg b) rp.le]

end Rotation.Phase
