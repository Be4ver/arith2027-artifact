import Rotation.Guard
import Rotation.Bridge

noncomputable section
namespace Rotation.Align.Feedback
open Local Dual

/-- Clamping to the elementary exponent e handles log2 of zero and
leaves max(e, exponent(a), exponent(S)-g) unchanged. -/
def Clamped (e : ℤ) (a : ℝ) (j : ℤ) : Prop :=
  e ≤ j ∧ |a| < 2*(2:ℝ)^j ∧ (j=e ∨ (2:ℝ)^j ≤ |a|)

def Leading (e : ℤ) (v : List ℝ) : Prop :=
  (∃ z ∈ v, (2:ℝ)^e ≤ |z|) ∧ ∀ z ∈ v, |z| < 2*(2:ℝ)^e

def feedback (j t : ℤ) (g : Option ℕ) : ℤ :=
  match g with
  | none => j
  | some n => max j (t-(n:ℤ))

variable {e j t : ℤ} {a : ℝ} {v : List ℝ}

theorem member_mass {z : ℝ} (m : z ∈ v) : |z| ≤ mass v := by
  induction v with
  | nil => simp at m
  | cons x v ih =>
    change |z| ≤ |x| + mass v
    rcases List.mem_cons.mp m with h|h
    · rw [h]
      exact le_add_of_nonneg_right ((abs_nonneg _).trans (total v))
    exact (ih h).trans (le_add_of_nonneg_left (abs_nonneg _))

theorem bound (lead : Leading e v) (state : Clamped e a j)
    (sum : Clamped e (v.map (chop e)).sum t) (g : Option ℕ) :
    Envelope e (feedback j t g) a v := by
  obtain ⟨x,m,l⟩ := lead.1
  refine ⟨l.trans (member_mass m),?_⟩
  have h : feedback j t g ≤ max j t := by
    cases g <;> simp only [feedback] <;> omega
  have k := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  apply k.trans
  rcases le_total j t with jt|jt
  · rw [max_eq_right jt]
    rcases sum.2.2 with r|r
    · rw [r]
      exact le_max_left _ _
    exact r.trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [max_eq_left jt]
  rcases state.2.2 with r|r
  · rw [r]
    exact le_max_left _ _
  exact r.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem same {L g : ℕ} (ge : L ≤ g) (state : Clamped e a j)
    (sum : Clamped e (v.map (chop e)).sum t)
    (cap : mass v < (2:ℝ)^(e+(L:ℤ)+1)) :
    feedback j t (some g) = feedback j t none := by
  have h : t ≤ e+(L:ℤ) := by
    rcases sum.2.2 with eq|lo
    · omega
    by_contra! gt
    exact (lo.trans_lt ((fresh e v).trans_lt cap)).not_ge
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have := state.1
  simp only [feedback]
  omega

theorem mass_budget {b : ℝ} {n : ℕ} (k : 0<n) (p : 0<b)
    (len : v.length ≤ n) (hi : ∀ z ∈ v, |z| < b) : mass v < n*b := by
  have h (w : List ℝ) (hw : ∀ z ∈ w, |z| < b) : mass w ≤ (w.length:ℝ)*b := by
    induction w with
    | nil => simp [mass]
    | cons x w ih =>
      have a := hw x (by simp)
      have l := ih (fun z m => hw z (by simp [m]))
      change |x|+mass w ≤ _
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [a,l]
  cases v with
  | nil => simp only [mass,List.map_nil,List.sum_nil]; positivity
  | cons x w =>
    have l := h w (fun z m => hi z (by simp [m]))
    have u : (w.length:ℝ)+1 ≤ n := by exact_mod_cast len
    change |x|+mass w < _
    linarith only [l,hi x (by simp),mul_le_mul_of_nonneg_right u p.le]

/-- No feedback choice with four or more carries differs from base
in a group of at most sixteen elementary products. -/
theorem half {g : ℕ} (ge : 4 ≤ g) (lead : Leading e v) (len : v.length ≤ 16)
    (state : Clamped e a j) (sum : Clamped e (v.map (chop e)).sum t) :
    feedback j t (some g) = feedback j t none := by
  apply same ge state sum
  have m := mass_budget (by norm_num) (mul_pos (by norm_num) (zpow_pos (by norm_num) e)) len lead.2
  rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  norm_num at m ⊢
  linarith only [m]

/-- One product of two split operands. The leading factors are p,q.
The remainders are bounded relative to the leading factors. -/
def Four (e : ℤ) (w : List ℝ) : Prop :=
  ∃ p q r s : ℝ, w=[p*q,p*s,r*q,r*s] ∧ |p*q| < 2*(2:ℝ)^e ∧
    |r| ≤ |p|/2048 ∧ |s| ≤ |q|/2048

theorem four_mass {w : List ℝ} (h : Four e w) : mass w < 4*(2:ℝ)^e := by
  obtain ⟨p,q,r,s,rfl,lead,pr,qs⟩ := h
  have u := mul_le_mul (show |p|+|r| ≤ 2049/2048*|p| by linarith only [pr])
    (show |q|+|s| ≤ 2049/2048*|q| by linarith only [qs])
    (by positivity) (by positivity)
  rw [abs_mul] at lead
  simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,abs_mul]
  linarith only [u,lead,show 0 < (2:ℝ)^e by exact zpow_pos (by norm_num) _]

theorem single {g : ℕ} {chunks : List (List ℝ)}
    (ge : 3 ≤ g) (len : chunks.length ≤ 4) (dec : ∀ w ∈ chunks, Four e w)
    (state : Clamped e a j) (sum : Clamped e (chunks.flatten.map (chop e)).sum t) :
    feedback j t (some g) = feedback j t none := by
  apply same ge state sum
  let v := chunks.map mass
  have l : v.length ≤ 4 := by simpa [v] using len
  have hi : ∀ x ∈ v, |x| < 4*(2:ℝ)^e := by
    intro x hx
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp hx
    rw [abs_of_nonneg ((abs_nonneg _).trans (total w))]
    exact four_mass (dec w m)
  have b := mass_budget (by norm_num) (mul_pos (by norm_num) (zpow_pos (by norm_num) e)) l hi
  have id (c : List (List ℝ)) : mass c.flatten = mass (c.map mass) := by
    induction c with
    | nil => simp [mass]
    | cons w c ih =>
      rw [List.flatten_cons,List.map_cons]
      change mass (w++c.flatten)=|mass w|+mass (c.map mass)
      rw [abs_of_nonneg ((abs_nonneg _).trans (total w)),← ih]
      simp [mass]
  rw [id,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  change mass v < _
  norm_num at b ⊢
  linarith only [b]

/-- A guarded group of sixteen identical nonzero products meets the
exponent constraints of the repeated-pair converse. -/
theorem repeated {z : ℝ} (lead : Leading e (List.replicate 16 z))
    (state : Clamped e a j) (sum : Clamped e ((List.replicate 16 z).map (chop e)).sum t)
    (g : Option ℕ) :
    (2:ℝ)^e ≤ |z| ∧ (2:ℝ)^(feedback j t g) ≤ max |a| (16*|z|) := by
  obtain ⟨x,h,u⟩ := lead.1
  have eq : x=z := (List.mem_replicate.mp h).2
  rw [eq] at u
  have s : mass (List.replicate 16 z) = 16*|z| := by
    rw [mass,List.map_replicate,List.sum_replicate]
    norm_num
  have v := fresh e (List.replicate 16 z)
  rw [s] at v
  exact ⟨u,(bound lead state sum g).2.trans (max_le
    ((show (2:ℝ)^e ≤ 16*|z| by linarith only [u,abs_nonneg z]).trans
      (le_max_right _ _)) (max_le_max le_rfl v))⟩

end Rotation.Align.Feedback
