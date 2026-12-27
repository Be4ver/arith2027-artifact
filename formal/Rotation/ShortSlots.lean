import Rotation.MassIntervals
noncomputable section
namespace Rotation.Gemm
variable {X : Set ℝ} {η r R : ℝ}

/-- Move the changeover between mixed-sign pairs. This saves one unit of
total added mass and also keeps the opposite addition below R or 2+r. -/
theorem tune_short (hx : band X) (b : brackets X η) (hη : 0 ≤ η)
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (l : -4*r ≤ R) (h : R ≤ 4) :
    ∃ p q v w : ℝ, slot X p q ∧ slot X v w ∧ p+v ≤ 4 ∧ q+w ≤ 4 ∧
      p+v+(q+w) ≤ 5 ∧ (q+w ≤ R ∨ q+w ≤ 1 ∨ (p+v=1 ∧ q+w ≤ R+r ∧ q+w ≤ 2+r)) ∧ 0 ≤ R + r*(p+v) - (q+w) ∧ R + r*(p+v) - (q+w) ≤ 2*η := by
  have pr : 0 < r := by linarith
  have rη : r*η ≤ η := mul_le_of_le_one_left hη hr'
  rcases le_total 2 R with hi|lo
  · obtain ⟨x,xx,_,_,x₁,x₂,_,_⟩ := b.2.2 (R/2) (by linarith) (by linarith)
    have t := slot.opp b.1 xx
    exact ⟨_,_,_,_,t,t,by norm_num,by linarith,by linarith,.inl (by linarith),by linarith,by linarith⟩
  rcases le_total (1-r) R with pos|neg
  · obtain ⟨a,aa,x,xx,_,_,x₁,x₂,_,_⟩ := b.product hη (t:=R+r) (by linarith) (by linarith)
    exact ⟨_,_,_,_,slot.main b.1 b.1,slot.opp aa xx,by norm_num,
      by linarith,by linarith,.inr (.inr ⟨by norm_num,by linarith,by linarith⟩),by linarith,by linarith⟩
  rcases le_total R (-2*r) with low|mid
  · obtain ⟨_,_,y,yy,_,_,y₁,y₂⟩ := b.2.2 (-R/(2*r))
      ((le_div_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith))
      ((div_le_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith))
    have t := slot.main b.1 yy
    have y₃ := (div_le_iff₀ (by positivity : 0 < 2*r)).mp y₁
    have y₄ := (le_div_iff₀ (by positivity : 0 < 2*r)).mp (sub_le_iff_le_add.mpr y₂)
    exact ⟨_,_,_,_,t,t,by linarith only [(hx.2 y yy).2],by norm_num,
      by linarith only [(hx.2 y yy).2],.inr (.inl (by linarith)),by linarith only [y₃],by linarith only [y₄,rη]⟩
  · obtain ⟨a,aa,_,_,y,yy,_,_,y₁,y₂⟩ := b.product hη (t:=(1-R)/r)
      ((le_div_iff₀ pr).mpr (by linarith)) ((div_le_iff₀ pr).mpr (by linarith))
    have y₃ := (div_le_iff₀ pr).mp y₁
    have y₄ := (le_div_iff₀ pr).mp (sub_le_iff_le_add.mpr y₂)
    exact ⟨_,_,_,_,slot.main aa yy,slot.opp b.1 b.1,
      by linarith only [(hx.pair aa yy).2],by norm_num,
      by linarith only [(hx.pair aa yy).2],.inr (.inl (by linarith)),by linarith only [y₃],by linarith only [y₄,rη]⟩

/-- Shift the rounding of the endpoint count. The positive residual
can be paid for by a single opposite product. -/
theorem reserve_short {n : ℕ} {p q : ℝ} (hn : 9 ≤ n)
    (hr : 3/5 ≤ r) (hr' : r ≤ 1) (hp : 1 ≤ p ∧ p ≤ 4) (hq : 1 ≤ q ∧ q ≤ 4) :
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧
      let R := r*(((n:ℝ)-j)*p)-(j:ℝ)*q
      (-r)*p ≤ R ∧ R ≤ q := by
  have k : 9 ≤ (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < r := by linarith
  have low : 3/5 ≤ r*p := by linarith only [hr,mul_le_mul_of_nonneg_left hp.1 pr.le]
  have high : r*p ≤ 4*r := by linarith only [mul_le_mul_of_nonneg_left hp.2 pr.le]
  let D := r*p+q
  have dp : 0 < D := by unfold D; linarith
  let y := ((n:ℝ)+1)*r*p/D
  have y1 : 1 ≤ y := by
    apply (le_div_iff₀ dp).mpr
    unfold D
    linarith only [hq.2,mul_le_mul k low (by norm_num) (by linarith only [k])]
  have yn : y < n := by
    apply (div_lt_iff₀ dp).mpr
    unfold D
    linarith only [hr',high,mul_le_mul k hq.1 (by norm_num) (by linarith only [k])]
  let j := ⌊y⌋₊
  have jy : (j:ℝ) ≤ y := Nat.floor_le (by linarith only [y1])
  have j₁ : 1 ≤ j := Nat.le_floor (by simpa using y1)
  have j₂ : j < n := by exact_mod_cast (jy.trans_lt yn)
  have l := (le_div_iff₀ dp).mp jy
  have u := (div_lt_iff₀ dp).mp (Nat.lt_floor_add_one y)
  unfold D at l u
  exact ⟨j,j₁,j₂,by linarith only [l],by linarith only [u]⟩

theorem safe_masses {n j : ℕ} {P Q A B p q : ℝ} (hn : 9 ≤ n)
    (hr : 3/5 ≤ r) (ht : η ≤ 1/16)
    (pmin : 1 ≤ p) (qmin : 1 ≤ q) (ji : 1 ≤ j) (hi : j < n)
    (p0 : ((n:ℝ)-j)*p+A=P) (q0 : (j:ℝ)*q+B=Q)
    (a4 : A ≤ 4) (bb : 0 ≤ B) (bc : B ≤ q ∨ (A=1 ∧ B ≤ q+r ∧ B ≤ 2+r))
    (rp : r ≤ 1) (start : -r*p ≤ r*(((n:ℝ)-j)*p)-j*q)
    (gap : 0 < P-Q) (err : r*P-Q ≤ 2*η) :
    2*A ≤ P ∧ 2*B ≤ Q := by
  have n' : 9 ≤ (n:ℝ) := by exact_mod_cast hn
  have j' : 1 ≤ (j:ℝ) := by exact_mod_cast ji
  have first (k : ℕ) (l : k ≤ n-j) : (k:ℝ)*p ≤ ((n:ℝ)-j)*p := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have a : (k:ℝ)+j ≤ n := by exact_mod_cast (show k+j ≤ n by omega)
    linarith only [a]
  have last : (j:ℝ) ≤ (j:ℝ)*q := le_mul_of_one_le_right (Nat.cast_nonneg _) qmin
  constructor
  · by_cases few : j ≤ 5
    · have b := first 4 (by omega)
      norm_num at b
      linarith only [b,pmin,p0,a4]
    by_cases many : 8 ≤ j
    · have g : 8 ≤ (j:ℝ) := by exact_mod_cast many
      linarith only [g,last,q0,gap,a4,bb]
    have mid : 6 ≤ (j:ℝ) := by exact_mod_cast (show 6 ≤ j by omega)
    have pair := first 2 (by omega)
    norm_num at pair
    have positive : 0 ≤ (n:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hi.le)
    have z := mul_le_mul_of_nonneg_right rp
      (mul_nonneg positive (zero_le_one.trans pmin))
    have y := mul_le_mul_of_nonneg_right rp (zero_le_one.trans pmin)
    linarith only [mid,last,pair,z,y,start,p0,a4]
  rcases bc with v|⟨a,v,w⟩
  · linarith only [q0,v,le_mul_of_one_le_left (zero_le_one.trans qmin) j']
  rcases le_or_gt 2 j with big|small
  · have f : 2 ≤ (j:ℝ) := by exact_mod_cast big
    linarith only [q0,v,rp,qmin,mul_le_mul_of_nonneg_right f (zero_le_one.trans qmin)]
  have b := first 8 (by omega)
  norm_num at b
  have z : 9 ≤ P := by linarith only [b,p0,a,pmin]
  linarith only [mul_le_mul_of_nonneg_left z (by linarith only [hr] : 0 ≤ r),ht,hr,err,w]

end Rotation.Gemm
