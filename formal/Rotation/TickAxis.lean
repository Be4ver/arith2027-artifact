import Rotation.TickChange
noncomputable section
namespace Rotation.Ticks
open Lattice
variable {m : ℕ} {u a b p q y : ℝ}

theorem axis (g : Grid m u) (h : Anchor u a b) (v : Box u a b (3/2) p q)
    (bound : 1-a < 35/10*u) : a=1 ∧ b ≤ u/2 := by
  have up := g.up
  have hb : b ≤ 24/100 := by
    nlinarith only [bound,(abs_le.mp h.norm).2,sq_nonneg (1-a),g.small,
      pow_le_pow_left₀ up.le g.small 2]
  have hp : |p-a*(3/2)| < u/2 := by
    linarith only [v.first,mul_le_mul_of_nonneg_right hb up.le,up]
  obtain ⟨i,hi⟩ := h.on
  obtain ⟨j,hj⟩ := g.middle.sub v.on
  have tick : On (u/2) (p-a*(3/2)) := by
    refine ⟨3*i-4*j,?_⟩
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat]
    linarith only [hi,hj]
  have z := tick.zero hp
  have eq : 3*i=4*j := by
    have realEq : 3*(i:ℝ)=4*(j:ℝ) := by
      apply mul_right_cancel₀ up.ne'
      linarith only [hi,hj,z]
    exact_mod_cast realEq
  have lo : (0:ℝ) ≤ i := nonneg_of_mul_nonneg_left (by linarith only [hi,h.hi] :
    0 ≤ (i:ℝ)*u) up
  have lt : (i:ℝ) < 4 := lt_of_mul_lt_mul_right (by linarith only [hi,bound,up] :
    (i:ℝ)*u < 4*u) up.le
  have il : 0 ≤ i := by exact_mod_cast lo
  have ih : i < 4 := by exact_mod_cast lt
  rw [show i=0 by omega,Int.cast_zero,zero_mul] at hi
  exact ⟨by linarith only [hi],by nlinarith only [hi,up,(abs_le.mp h.norm).2]⟩

def Three (u x : ℝ) := x=3/2 ∨ x=3/2+2*u ∨ x=3/2+2*u+2*u
def Tests (m : ℕ) (u a b : ℝ) (P Q : ℝ → ℝ) :=
  ∀ x, Three u x → Word m (P x) ∧ Word m (Q x) ∧ Test u a b x (P x) (Q x)

theorem force_axis (g : Grid m u) (wa : Word m a) (ord : b ≤ a) (bp : 0 ≤ b)
    (norm : |a^2+b^2-1| ≤ u^2/4) {P Q : ℝ → ℝ} (tests : Tests m u a b P Q) :
    a=1 ∧ b ≤ u/2 := by
  have h := anchor g wa ord bp norm
  have up := g.up
  have us := g.small
  let x : ℝ := 3/2
  have at0 := tests x (.inl rfl)
  have at1 := tests (x+2*u) (.inr (.inl rfl))
  have at2 := tests (x+2*u+2*u) (.inr (.inr rfl))
  have B₀ := box g h (x:=x) le_rfl (by unfold x;norm_num) at0.2.2 at0.1
  have B₁ := box g h (x:=x+2*u) (by unfold x;linarith) (by unfold x;linarith) at1.2.2 at1.1
  have B₂ := box g h (x:=x+2*u+2*u) (by unfold x;linarith) (by unfold x;linarith) at2.2.2 at2.1
  have inc : P x < P (x+2*u+2*u) := by
    linarith only [(abs_le.mp B₀.first).2,(abs_le.mp B₂.first).1,
      mul_le_mul_of_nonneg_right h.lo up.le,mul_le_mul_of_nonneg_right h.bh up.le,up]
  apply axis g h B₀
  rcases lt_or_ge (P x) (P (x+2*u)) with pos|non
  · exact pair g h le_rfl B₀ B₁ pos at0.2.1 at1.2.1
  exact pair g h (by unfold x;linarith only [up]) B₁ B₂ (non.trans_lt inc) at1.2.1 at2.2.1

end Rotation.Ticks
