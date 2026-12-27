import Rotation.GroupLoss
noncomputable section
namespace Rotation.Align

/-- Columns are number of groups, ideal decoded sum, accumulated absolute
mass, and observed state. Zero-only groups may be removed in advance. -/
inductive Trace (G : ℝ → ℝ) (h : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop where
  | init : Trace G h 0 0 0 0
  | more {n : ℕ} {s M a : ℝ} {e j : ℤ} {v : List ℝ} :
      Trace G h n s M a → Good G h e j a v →
      Trace G h (n+1) (s+v.sum) (M+mass v) (step G e j a v)

variable {G : ℝ → ℝ} {n : ℕ} {h s M a : ℝ}

theorem accumulate (p : 0 ≤ h) (t : Trace G h n s M a) :
    |s| ≤ M ∧ |a-s| ≤ ((1+γ h)^n-1)*M := by
  have gp := gamma_nonneg p
  induction t with
  | init => simp
  | @more n s M a e j v t ok ih =>
    have vs := total v
    have vp := (abs_nonneg _).trans vs
    have old := abs_le.mp ih.2
    have sm := abs_le.mp ih.1
    have mag : |a| ≤ (1+γ h)^n*M := by
      exact abs_le.mpr ⟨by linarith only [old.1,sm.1],by linarith only [old.2,sm.2]⟩
    have stepb := abs_le.mp ((group_error p ok).trans
      (mul_le_mul_of_nonneg_left (add_le_add mag (le_refl (mass v))) gp))
    have rr : 1 ≤ (1+γ h)^n := one_le_pow₀ (le_add_of_nonneg_right gp)
    have pad := mul_le_mul_of_nonneg_right rr (mul_nonneg (show 0 ≤ 1+γ h by linarith) vp)
    refine ⟨(abs_add_le _ _).trans (add_le_add ih.1 vs),?_⟩
    rw [pow_succ]
    exact abs_le.mpr ⟨by linarith only [old.1,stepb.1,pad],by linarith only [old.2,stepb.2,pad]⟩

/-- The hypotheses on c and W express the two separate requirements:
an ideal approximation bound and a mass bound on all decoded terms. -/
theorem composed (p : 0 ≤ h) (t : Trace G h n s M a)
    {c W z : ℝ} (approx : |s-z| ≤ c*W) (size : M ≤ (1+c)*W) :
    |a-z| ≤ ((1+c)*(1+γ h)^n-1)*W := by
  have rr : 1 ≤ (1+γ h)^n := one_le_pow₀ (le_add_of_nonneg_right (gamma_nonneg p))
  have r := (accumulate p t).2.trans (mul_le_mul_of_nonneg_left size (sub_nonneg.mpr rr))
  have add := abs_add_le (a-s) (s-z)
  rw [sub_add_sub_cancel] at add
  linarith only [r,approx,add]

end Rotation.Align
