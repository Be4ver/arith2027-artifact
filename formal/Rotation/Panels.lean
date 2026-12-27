import Rotation.Align
noncomputable section
namespace Rotation.Align
open Local Dual

/-- Nearest even to an integer multiple of 1/64, in integer units. -/
def q64 (n : ℕ) :=
  if n%64>32 ∨ (n%64=32 ∧ n/64%2=1) then n/64+1 else n/64

/-- The input is in units of 2^-10. P and Q use units of 2^-11. -/
def high (b : ℕ) := if 63*b ≥ 65536 then 2*q64 (63*b) else q64 (126*b)
def low (b : ℕ) := 2*b-high b

theorem panel_bounds {b : ℕ} (lo : 1024 ≤ b) (hi : b ≤ 2048) :
    high b + low b = 2*b ∧ low b ≤ 65 ∧
    (high b < 2048 ∨ 2 ∣ high b ∧ high b < 4096) := by
  unfold low high q64
  split_ifs <;> omega

theorem finite_panels {b : ℕ} (lo : 1024 ≤ b) (hi : b ≤ 2048) :
    F16 ((high b:ℝ)/2048) ∧ F16 ((low b:ℝ)/2048) := by
  obtain ⟨_,lq,lp⟩ := panel_bounds lo hi
  have small (i : ℕ) (h : i < 2048) : F16 ((i:ℝ)/2048) := by
    refine ⟨i,h,-11,by norm_num,by norm_num,?_⟩
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤ i/2048)]
    norm_num; ring
  refine ⟨?_,small _ (by omega)⟩
  rcases lp with lt|⟨⟨j,hj⟩,lt⟩
  · exact small _ lt
  refine ⟨j,by omega,-10,by norm_num,by norm_num,?_⟩
  rw [abs_of_nonneg (by positivity : (0:ℝ)≤(high b:ℝ)/2048),hj]
  norm_num; ring

/-- The sign of the right operand can always be absorbed into the left. -/
structure Slot where
  x : ℤ
  y : ℕ
  hx : |x| ≤ 2048
  lo : 1024 ≤ y
  hi : y ≤ 2048

def main (z : Slot) : ℤ := z.x * high z.y
def tail (z : Slot) : ℤ := z.x * low z.y
def full (z : Slot) : ℤ := z.x * (2*z.y)

theorem preserve (v : List Slot) :
    (v.map tail).sum + (v.map main).sum=(v.map full).sum := by
  induction v with
  | nil => simp
  | cons z v ih =>
    have hz : tail z+main z=full z := by
      unfold tail main full
      rw [add_comm,← mul_add,← Nat.cast_add,(panel_bounds z.lo z.hi).1,Nat.cast_mul,Nat.cast_ofNat]
    simp only [List.map_cons,List.sum_cons]
    linarith only [ih,hz]

theorem small_tail (v : List Slot) :
    |(v.map tail).sum| ≤ (v.length:ℤ)*133120 := by
  induction v with
  | nil => simp
  | cons z v ih =>
    have n : (low z.y:ℤ) ≤ 65 := by exact_mod_cast (panel_bounds z.lo z.hi).2.1
    have bound : |tail z| ≤ 2048*65 := by
      rw [tail,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ low z.y)]
      exact mul_le_mul z.hx n (by positivity) (by norm_num)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith only [bound,ih])

/-- Conditional on the two groups with the specified exponent limits.
The claim holds for either choice of nearest binary32 on a tie. -/
theorem low_first {G : ℝ → ℝ} (g : Closest F32 G) (v : List Slot) (hv : v.length ≤ 16)
    {e f j k : ℤ} (he : e ≤ 29) (hf : f ≤ 29) (hj : j ≤ 29) (hk : k ≤ 29) :
    step G f k (step G e j 0 ((v.map tail).map tick)) ((v.map main).map tick) =
      G (tick (v.map full).sum) := by
  have sz : |(v.map tail).sum| < 16777216 := by
    have a := small_tail v
    omega
  have l : step G e j 0 ((v.map tail).map tick)=tick (v.map tail).sum := by
    have h := step_grid g (v.map tail) (n:=0) he hj (by norm_num)
    rw [zero_add,keep g (repr32 sz),show tick 0=0 by simp [tick]] at h
    exact h
  rw [l,step_grid g _ hf hk sz,preserve]

end Rotation.Align
