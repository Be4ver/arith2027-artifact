import Rotation.Align
noncomputable section
namespace Rotation.Align

def η := (2:ℝ)^(-50:ℤ)
def γ (h : ℝ) := h+(1+h)*(18*η)
def mass (v : List ℝ) : ℝ := (v.map abs).sum

theorem eta_pos : 0 < η := zpow_pos (by norm_num : (0:ℝ)<2) _

theorem tick_size (e : ℤ) : quantum e = (2:ℝ)^e * η := by
  rw [quantum,η,← zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  rfl

theorem gamma_nonneg {h : ℝ} (p : 0 ≤ h) : 0 ≤ γ h := by
  have l := eta_pos
  unfold γ
  positivity

theorem total (v : List ℝ) : |v.sum| ≤ mass v := by
  induction v with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem chop_loss (e : ℤ) (x : ℝ) : |chop e x-x| ≤ quantum e := by
  have a (y : ℝ) : |(⌊y/quantum e⌋:ℝ)*quantum e-y| ≤ quantum e := by
    have p := quantum_pos e
    have u := (le_div_iff₀ p).mp (Int.floor_le (y/quantum e))
    have l := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (y/quantum e))
    exact abs_le.mpr ⟨by linarith only [l],by linarith only [u,p]⟩
  unfold chop
  split
  · have b := abs_le.mp (a (-x))
    exact abs_le.mpr ⟨by linarith only [b.2],by linarith only [b.1]⟩
  exact a x

theorem sum_loss (e : ℤ) (v : List ℝ) :
    |(v.map (chop e)).sum-v.sum| ≤ (v.length:ℝ)*quantum e := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have l := abs_le.mp (chop_loss e x)
    have k := abs_le.mp ih
    exact abs_le.mpr ⟨by linarith only [l.1,k.1],by linarith only [l.2,k.2]⟩

def before (e j : ℤ) (a : ℝ) (v : List ℝ) :=
  chop j a + chop j (v.map (chop e)).sum

/-- Explicit raw and feedback exponent envelopes, and a relative bound at
the one rounding that executes when the fresh sum is nonzero. -/
structure Good (G : ℝ → ℝ) (h : ℝ) (e j : ℤ) (a : ℝ) (v : List ℝ) : Prop where
  length : v.length ≤ 16
  raw : (2:ℝ)^e ≤ mass v
  state : (2:ℝ)^j ≤ |a|+mass v
  rnd : (v.map (chop e)).sum ≠ 0 → |G (before e j a v)-before e j a v| ≤ h*|before e j a v|

theorem group_error {G : ℝ → ℝ} {h a : ℝ} {v : List ℝ} {e j : ℤ}
    (p : 0 ≤ h) (ok : Good G h e j a v) :
    |step G e j a v-(a+v.sum)| ≤ γ h * (|a|+mass v) := by
  let M := |a|+mass v
  let b := (v.map (chop e)).sum
  let w := before e j a v
  have mn : 0 ≤ M := add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (total v))
  have m : |a+v.sum| ≤ M := (abs_add_le _ _).trans (add_le_add le_rfl (total v))
  have l : quantum e ≤ M*η := by
    rw [tick_size]
    exact mul_le_mul_of_nonneg_right (ok.raw.trans (le_add_of_nonneg_left (abs_nonneg _))) eta_pos.le
  have t : quantum j ≤ M*η := by
    rw [tick_size]
    exact mul_le_mul_of_nonneg_right ok.state eta_pos.le
  have s : |b-v.sum| ≤ 16*(M*η) :=
    (sum_loss e v).trans (mul_le_mul (by exact_mod_cast ok.length) l (quantum_pos e).le (by norm_num))
  have r := mul_nonneg mn eta_pos.le
  have sl := abs_le.mp s
  have aw : |w-(a+v.sum)| ≤ 18*(M*η) := by
    have a' := abs_le.mp ((chop_loss j a).trans t)
    have b' := abs_le.mp ((chop_loss j b).trans t)
    change |chop j a+chop j b-(a+v.sum)| ≤ _
    exact abs_le.mpr ⟨by linarith only [a'.1,b'.1,sl.1],by linarith only [a'.2,b'.2,sl.2]⟩
  change |(if b=0 then a else G w)-(a+v.sum)| ≤ γ h * M
  split
  · rename_i zero
    have c : |a-(a+v.sum)| ≤ 16*(M*η) := by simpa [zero] using s
    unfold γ
    exact c.trans (by linarith only [r,mul_nonneg p mn,mul_nonneg p r])
  rename_i nz
  have tri : |w| ≤ M+18*(M*η) := by
    have l' := abs_le.mp aw
    have m' := abs_le.mp m
    exact abs_le.mpr ⟨by linarith only [l'.1,m'.1],by linarith only [l'.2,m'.2]⟩
  have bound := abs_le.mp ((ok.rnd nz).trans (mul_le_mul_of_nonneg_left tri p))
  change -(h*(M+18*(M*η))) ≤ G w-w ∧ G w-w ≤ h*(M+18*(M*η)) at bound
  have a' := abs_le.mp aw
  unfold γ
  exact abs_le.mpr ⟨by linarith only [bound.1,a'.1],by linarith only [bound.2,a'.2]⟩

end Rotation.Align
