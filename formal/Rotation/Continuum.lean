import Rotation.ChaseBound
import Rotation.Moving
import Rotation.TightUpper

noncomputable section
namespace Rotation.Two
open Gemm Filter

/-- The moving lower certificate applies to any sufficiently fine set.
The mesh convention in Samples divides its second parameter by four. -/
theorem moving_lower {m : ℕ} {u r : ℝ} {X : Set ℝ}
    (mp : 0 < m) (mu : u*(2*m)=1) (rp : 0 < r) (rs : r ≤ 1/256)
    (sq : u=r^2) (mesh : Samples X (r*(u*r)/32)) :
    (1-32*r)*(u*r) ≤ optimum m X := by
  subst u
  exact Chase.lower (Chase.moving_ok rp rs) mp mu mesh

theorem interval_lower {p : ℕ} (hp : 15 ≤ p) :
    1-32*Real.sqrt (unit p) ≤ scaled (Set.Icc 1 2) p := by
  have up : 0 < unit p := by unfold unit; positivity
  have mu : unit p*(2*(↑(2^p:ℕ):ℝ))=1 := by unfold unit;push_cast;field_simp
  have us : unit p ≤ 1/65536 := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
    unfold unit
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at hh;linarith only [hh])
  have rp := Real.sqrt_pos.mpr up
  have sq := Real.sq_sqrt up.le
  have rs : Real.sqrt (unit p) ≤ 1/256 := by nlinarith only [us,sq,rp]
  apply (le_div_iff₀ (mul_pos up rp)).mpr
  apply moving_lower (by positivity) mu rp rs sq.symm
  refine ⟨by simp,fun _ h => h,?_⟩
  intro x xl xh
  refine ⟨x,⟨xl,xh⟩,?_⟩
  rw [sub_self,abs_zero]
  positivity

theorem interval_band : band (Set.Icc (1:ℝ) 2) := ⟨⟨1,by simp⟩,fun _ h => h⟩

/-- No attainment of the minimax value is needed. -/
theorem continuum :
    let F := scaled (Set.Icc 1 2)
    1 ≤ liminf F atTop ∧ liminf F atTop ≤ limsup F atTop ∧
      limsup F atTop ≤ 19/10 := by
  let F := scaled (Set.Icc 1 2)
  have up : IsBoundedUnder (· ≤ ·) atTop F :=
    ⟨19/10,(eventually_ge_atTop (23:ℕ)).mono (fun _ h => at_23 interval_band h)⟩
  have lo : IsBoundedUnder (· ≥ ·) atTop F :=
    ⟨0,show ∀ᶠ p in (atTop : Filter ℕ), 0 ≤ F p from Eventually.of_forall (by
      intro p
      unfold F scaled
      exact div_nonneg (optimum_nn interval_band) (by unfold unit; positivity))⟩
  refine ⟨?_,liminf_le_limsup up lo,limsup_190 interval_band⟩
  apply (le_liminf_iff up.isCoboundedUnder_ge lo).mpr
  intro y hy
  let a := (1-y)/32
  have ap : 0 < a := by unfold a; linarith only [hy]
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/a^2) (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop (max 15 N)] with p hp
  have hh := hN.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    ((le_max_right 15 N).trans hp))
  have hs : unit p < a^2 := by
    unfold unit
    rw [div_lt_iff₀ (by positivity : (0:ℝ)<2*2^p)]
    linarith only [(div_lt_iff₀ (sq_pos_of_pos ap)).mp hh]
  have e : Real.sqrt (unit p) < a :=
    (Real.sqrt_lt (by unfold unit; positivity) ap.le).mpr hs
  apply lt_of_lt_of_le _ (interval_lower ((le_max_left 15 N).trans hp))
  unfold a at e
  linarith only [e]

end Rotation.Two
