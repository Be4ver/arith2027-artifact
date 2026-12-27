import Rotation.MassTest
import Rotation.SignedOpt
import Mathlib.Data.Set.Finite.Lemmas

noncomputable section
namespace Rotation.Gemm

variable {X S : Set ℝ} {K : ℝ → ℝ → ℝ} {a b k m : ℕ} {G e s c d E : ℝ}

structure RatioInterval (S : Set ℝ) (c d E : ℝ) : Prop where
  low : 1+c-d ∈ S
  high : 1+c+d ∈ S
  limits : ∀ z ∈ S, |z-(1+c)| ≤ d
  pos : 0 < 1+c
  wide : E*(1+c) ≤ d

theorem RatioInterval.width (h : RatioInterval S c d E) : width S (2*d) := by
  intro x hx y hy
  obtain ⟨xl,xu⟩ := abs_le.mp (h.limits x hx)
  obtain ⟨yl,yu⟩ := abs_le.mp (h.limits y hy)
  exact abs_le.mpr ⟨by linarith only [xl,yu],by linarith only [xu,yl]⟩

theorem finite_ratios (fin : X.Finite) (hx : band X) (hs : |s| = 1) :
    (ratios X K s).Finite := by
  refine ((fin.prod fin).image (fun p : ℝ × ℝ => K p.1 (s*p.2)/(s*(p.1*p.2)))).subset ?_
  rintro z ⟨x,xx,y,yy,eq⟩
  refine ⟨(x,y),⟨xx,yy⟩,?_⟩
  change K x (s*y)/(s*(x*y)) = z
  have sn : s ≠ 0 := abs_ne_zero.mp (by rw [hs];norm_num)
  rw [eq,mul_div_cancel_left₀ _ (mul_ne_zero sn (mul_pos (hx.pos xx) (hx.pos yy)).ne')]

/-- On a finite grid the two endpoints are attained.  Rescaling either
sign channel separately puts its radius under the scalar minimax constraint. -/
theorem signedBound.interval (safe : signedBound X K a b k G e)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : band X) (fin : X.Finite)
    (hg : 1 ≤ G) (scheme : legal m (signed X) K) (he : e < 1) (hs : |s| = 1) :
    ∃ c d : ℝ, RatioInterval (ratios X K s) c d (optimum m X) := by
  obtain ⟨x,xx⟩ := hx.1
  have ne : (ratios X K s).Nonempty := ⟨_,ratio_mem hx hs xx xx⟩
  have f := finite_ratios (K:=K) fin hx hs
  obtain ⟨L,l,lo⟩ := Set.exists_min_image _ (fun z : ℝ => z) f ne
  obtain ⟨H,h,hi⟩ := Set.exists_max_image _ (fun z : ℝ => z) f ne
  let c := (L+H)/2-1
  let d := (H-L)/2
  have pos : 0 < 1+c := by
    unfold c
    linarith only [he,(abs_le.mp (safe.single ha hb hk hx hg hs l)).1,lo H h]
  have ok : ∀ z ∈ ratios X K s, |z-(1+c)| ≤ d := by
    intro z hz
    unfold c d
    exact abs_le.mpr ⟨by linarith only [lo z hz],by linarith only [hi z hz]⟩
  refine ⟨c,d,?_,?_,ok,pos,?_⟩
  · rwa [show 1+c-d = L by unfold c d;ring]
  · rwa [show 1+c+d = H by unfold c d;ring]
  apply (le_div_iff₀ pos).mp
  apply csInf_le (show BddBelow (scalarBounds m X) from ⟨0,fun _ h' => scalar_nn hx h'⟩)
  apply scheme.rescale hx hs (1/(1+c))
  intro z hz
  rw [show 1/(1+c)*z-1 = (z-(1+c))/(1+c) by field_simp,
      abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (ok z hz) pos.le

/-- The endpoint of larger absolute center fixes both signs needed in
the estimate. This is equivalent to using the mean and half-difference. -/
theorem interval_algebra {P Q A B j f F : ℝ}
    (he : 0 ≤ e) (e0 : 0 ≤ E) (e1 : E ≤ 1) (cp : 0 < 1+c)
    (hw : E*(1+c) ≤ d) (hu : E*(1+j) ≤ f)
    (gap : 0 < P-Q) (bp : 0 ≤ B) (pa : 2*A ≤ P) (qb : 2*B ≤ Q)
    (net : F*(P-Q) ≤ (P-2*A)+(Q-2*B))
    (test : (P-Q)*|c| + Q*|c-j| + (P-2*A)*d + (Q-2*B)*f ≤ e*(P-Q)) :
    min 1 (F*E) ≤ e := by
  have qa : 0 ≤ Q-2*B := sub_nonneg.mpr qb
  have q' : (Q-2*B)*E ≤ Q :=
    (mul_le_of_le_one_right qa e1).trans (by linarith only [bp])
  have pay : (Q-2*B)*E*(c-j) ≤ Q*|c-j| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg qa e0)).trans
      (mul_le_mul_of_nonneg_right q' (abs_nonneg _))
  have lower : |c| + F*E*(1+c) ≤ e := by
    apply (mul_le_mul_iff_left₀ gap).mp
    linarith only [test,pay,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr pa),
      mul_le_mul_of_nonneg_left hu qa,mul_le_mul_of_nonneg_right net (mul_nonneg e0 cp.le)]
  let z := min 1 (F*E)
  have one : z ≤ 1 := min_le_left _ _
  have bound : z ≤ F*E := min_le_right _ _
  by_cases neg : z ≤ 0
  · exact neg.trans he
  have zn : 0 ≤ z := (lt_of_not_ge neg).le
  have save := mul_le_mul_of_nonneg_right bound cp.le
  have cc := mul_le_of_le_one_left (abs_nonneg c) one
  change z ≤ e
  linarith only [lower,save,cc,mul_le_mul_of_nonneg_left (neg_le_abs c) zn]
end Rotation.Gemm
