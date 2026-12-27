import Rotation.Existence
import Rotation.Formats

noncomputable section
namespace Rotation.Finite
open Local

/-- The nearest competitor used in the projection proof is well inside
binary32. The unprojected, decoded dot product need not be in range. -/
theorem nearby {x : ℝ} (l : 1/4 ≤ |x|) (u : |x| ≤ 2^110) :
    ∃ w, F32 w ∧ |w-x| ≤ (1/16777216)*|x| := by
  obtain ⟨R,words,acc⟩ := choose_code (m:=8388608) (u:=1/16777216) (by norm_num)
    (by norm_num) (by norm_num)
  have er := acc x
  refine ⟨R x,?_,er⟩
  rcases words x with z|⟨n,k,lo,hi,e⟩
  · rw [z];exact zero32
  have pn : (8388608:ℝ) ≤ n := by exact_mod_cast lo
  have nn : (n:ℝ) < 2*8388608 := by exact_mod_cast hi
  have d := absErr er
  have d' := absErr (show |x-R x| ≤ (1/16777216)*|x| by rwa [abs_sub_comm])
  refine ⟨n,by omega,k,?_,?_,e⟩
  · by_contra! h
    have q := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h.le
    have t := mul_le_mul nn.le q (zpow_pos (by norm_num : (0:ℝ)<2) k).le (by norm_num)
    norm_num at t
    linarith only [e,d',l,t]
  by_contra! h
  have q := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h.le
  have t := mul_le_mul pn q (zpow_pos (by norm_num : (0:ℝ)<2) _).le (Nat.cast_nonneg _)
  norm_num at t
  linarith only [e,d,u,t]

/-- Move only L times the target magnitude towards the decoded result, even if
that result is subnormal, zero, or beyond the largest finite word. -/
theorem project {D Y z L : ℝ}
    (zl : 1/2 ≤ |z|) (zu : |z| ≤ 2^109) (lp : 0 ≤ L) (ls : L ≤ 1/2)
    (bad : L*|z| ≤ |Y-z|) (near : Nearest Y D) :
    ((1-1/16777216)*L-1/16777216)*|z| ≤ |D-z| := by
  obtain ⟨w,wh,wt⟩ : ∃ w, |w-z| = L*|z| ∧ |Y-w|+L*|z|=|Y-z| := by
    have lp' := mul_nonneg lp (abs_nonneg z)
    rcases le_total z Y with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at bad
      refine ⟨z+L*|z|,?_,?_⟩
      · rw [add_sub_cancel_left,abs_of_nonneg lp']
      rw [abs_of_nonneg (by linarith only [bad] : 0 ≤ Y-(z+L*|z|)),
        abs_of_nonneg (sub_nonneg.mpr le)]
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr le)] at bad
    refine ⟨z-L*|z|,?_,?_⟩
    · rw [abs_of_nonpos (by linarith only [lp'] : z-L*|z|-z ≤ 0)]
      ring
    rw [abs_of_nonpos (by linarith only [bad] : Y-(z-L*|z|) ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr le)]
    ring
  have wlo := absErr (le_of_eq wh)
  have wlo' := absErr (show |z-w| ≤ L*|z| by rw [abs_sub_comm,wh])
  have whi := mul_le_mul_of_nonneg_right ls (abs_nonneg z)
  obtain ⟨q,fq,cq⟩ := nearby (x:=w) (by linarith only [wlo',whi,zl])
    (by linarith only [wlo,whi,zu])
  have a := abs_sub_le Y D z
  have b := abs_sub_le q w Y
  rw [abs_sub_comm Y D] at a
  rw [abs_sub_comm w Y] at b
  linarith only [near.2 q fq,a,b,cq,wt,wlo]

end Rotation.Finite
