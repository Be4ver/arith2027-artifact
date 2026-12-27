import Rotation.Trace
import Rotation.Panels
noncomputable section
namespace Rotation.Align
open Local Dual

/-- Sign-symmetric truncation cannot increase total absolute mass. -/
theorem chop_nonexpansive_at_zero (e : ℤ) (x : ℝ) : |chop e x| ≤ |x| := by
  have h (y : ℝ) (hy : 0 ≤ y) :
      |(⌊y/quantum e⌋:ℝ)*quantum e| ≤ y := by
    have pos := quantum_pos e
    have k : 0 ≤ (⌊y/quantum e⌋:ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hy pos.le)
    rw [abs_of_nonneg (mul_nonneg k pos.le)]
    exact (le_div_iff₀ pos).mp (Int.floor_le _)
  unfold chop
  split
  · rename_i h'
    rw [neg_mul,abs_neg,abs_of_neg h']
    exact h _ (by linarith)
  · rename_i h'
    rw [abs_of_nonneg (le_of_not_gt h')]
    exact h _ (le_of_not_gt h')

theorem fresh (e : ℤ) (v : List ℝ) :
    |(v.map (chop e)).sum| ≤ mass v := by
  induction v with
  | nil => simp [mass]
  | cons z v ih =>
    rw [List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (chop_nonexpansive_at_zero e z) ih)

/-- The guarded feedback family is covered by this exponent envelope,
including the case where the exponent of the fresh sum is ignored. -/
def Envelope (e j : ℤ) (a : ℝ) (v : List ℝ) : Prop :=
  (2:ℝ)^e ≤ mass v ∧
    (2:ℝ)^j ≤ max ((2:ℝ)^e) (max |a| |(v.map (chop e)).sum|)

variable {e j : ℤ} {a h : ℝ} {v : List ℝ} {G : ℝ → ℝ}

theorem Envelope.good (env : Envelope e j a v) (len : v.length ≤ 16)
    (rnd : (v.map (chop e)).sum ≠ 0 → |G (before e j a v)-before e j a v| ≤ h*|before e j a v|) :
    Good G h e j a v := by
  have p := abs_nonneg a
  have q := (abs_nonneg _).trans (total v)
  refine ⟨len,env.1,env.2.trans (max_le ?_ (max_le ?_ ?_)),rnd⟩
  · linarith only [env.1,p]
  · linarith only [q]
  · linarith only [p,fresh e v]

theorem Envelope.limit (env : Envelope e j a v) (state : |a| ≤ 64) (m : mass v ≤ 64) :
    e ≤ 6 ∧ j ≤ 6 := by
  have f {l : ℤ} (h : (2:ℝ)^l ≤ 64) : l ≤ 6 := by
    by_contra! high
    have c := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show (7:ℤ) ≤ l by omega)
    norm_num at c
    linarith only [c,h]
  exact ⟨f (env.1.trans m),f (env.2.trans (max_le (env.1.trans m)
    (max_le state ((fresh e v).trans m))))⟩

theorem panel_mass (v : List Slot) (hv : v.length ≤ 16) (p : Slot → ℤ)
    (size : ∀ z, |p z| ≤ 8388608) : mass ((v.map p).map tick) ≤ 64 := by
  suffices h : mass ((v.map p).map tick) ≤ (v.length:ℝ)*4 by
    have l : (v.length:ℝ) ≤ 16 := by exact_mod_cast hv
    linarith only [h,l]
  clear hv
  induction v with
  | nil => simp [mass]
  | cons z v ih =>
    have unit : |tick (p z)| ≤ 4 := by
      have s : |(p z:ℝ)| ≤ 8388608 := by exact_mod_cast size z
      rw [tick,abs_mul]
      norm_num
      linarith only [s]
    simp only [List.map_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    change |tick (p z)|+mass ((v.map p).map tick) ≤ _
    linarith only [ih,unit]

theorem both_masses (v : List Slot) (hv : v.length ≤ 16) :
    mass ((v.map tail).map tick) ≤ 64 ∧ mass ((v.map main).map tick) ≤ 64 := by
  constructor
  · apply panel_mass v hv
    intro z
    have k : (low z.y:ℤ) ≤ 4096 := by
      have u := (panel_bounds z.lo z.hi).2.1
      omega
    rw [tail,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ low z.y)]
    exact mul_le_mul z.hx k (by positivity) (by norm_num)
  · apply panel_mass v hv
    intro z
    have k : (high z.y:ℤ) ≤ 4096 := by
      have u := (panel_bounds z.lo z.hi).2.2
      omega
    rw [main,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ high z.y)]
    exact mul_le_mul z.hx k (by positivity) (by norm_num)

/-- With both panels active, no exponent hypothesis beyond the envelope
is needed. An all-zero panel is simply skipped. -/
theorem guarded_low_first (g : Closest F32 G) (L : List Slot) (hv : L.length ≤ 16)
    {f k : ℤ} (one : Envelope e j 0 ((L.map tail).map tick))
    (two : Envelope f k (step G e j 0 ((L.map tail).map tick)) ((L.map main).map tick)) :
    step G f k (step G e j 0 ((L.map tail).map tick)) ((L.map main).map tick) =
      G (tick (L.map full).sum) := by
  obtain ⟨ma,mb⟩ := both_masses L hv
  obtain ⟨a,b⟩ := one.limit (by norm_num) ma
  have sz : |(L.map tail).sum| < 16777216 := by
    have h := small_tail L
    omega
  have init := step_grid g (L.map tail) (n:=0) (by omega : e ≤ 29) (by omega : j ≤ 29) (by norm_num)
  rw [zero_add,keep g (repr32 sz),show tick 0=0 by simp [tick]] at init
  have state : |step G e j 0 ((L.map tail).map tick)| ≤ 64 := by
    rw [init,← sum_tick (L.map tail) e (by omega)]
    exact (fresh e _).trans ma
  obtain ⟨c,d⟩ := two.limit state mb
  exact low_first g L hv (by omega) (by omega) (by omega) (by omega)
end Rotation.Align
