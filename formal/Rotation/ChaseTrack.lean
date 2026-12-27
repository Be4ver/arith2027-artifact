import Rotation.ChaseChecks
noncomputable section
namespace Rotation.Chase
open Lattice
variable {q : Row} {m : ℕ} {u r T a b R A : ℝ} {P V : ℝ → ℝ}

def width (q : Row) (T R : ℝ) := q.factor*R + 2*q.B*q.d*T

structure Track (q : Row) (m : ℕ) (u r T a b R A : ℝ) (P V : ℝ → ℝ) : Prop where
  h : Checks q u r T
  mp : 0 < m
  mu : u*(2*(m:ℝ))=1
  anchor : 1-q.c*T ≤ a+b
  large : 1/3 ≤ a
  rn : 0 ≤ R
  rc : R ≤ q.rcap
  eq : a*R^2=|b| *(4*(q.c*T))
  lo : q.A ≤ A
  hi : A ≤ q.B
  grid : ∀ x ∈ Set.Icc 1 2, Word m (m*P x)
  space : Sep (Set.Icc 1 2) u V
  phase : b ≠ 0 → ∃ t : ℝ, 1 ≤ t ∧ t ≤ 2 ∧
    ∀ x ∈ Set.Icc 1 2, Word m (m*((V x/b)/t))
  strip : ∀ x ∈ Set.Icc 1 2, A*x ≤ P x ∧ P x ≤ (A+width q T R)*x
  tie : ∀ x ∈ Set.Icc 1 2, |b*P x-V x| ≤ q.factor*R*x
  near : ∀ x ∈ Set.Icc 1 2, |a*P x+V x-x| ≤ q.d*T*x

theorem grid_on {x : ℝ} (mp : 0 < m) (mu : u*(2*(m:ℝ))=1)
    (w : Word m (m*x)) (xl : 1 ≤ x) : On (2*u) x := by
  have mp' : (0:ℝ) < m := by exact_mod_cast mp
  obtain ⟨i,hi⟩ := Lattice.grid (k:=0) (by simp : (1:ℝ)=2^(0:ℤ)) mp
    (mul_le_mul_of_nonneg_left xl mp'.le) w
  refine ⟨i,?_⟩
  apply mul_left_cancel₀ mp'.ne'
  linarith only [hi,congrArg (fun z : ℝ => i*z) mu]

theorem Track.block (t : Track q m u r T a b R A P V)
    {l h : ℝ} (ll : q.l ≤ l) (lh : l ≤ h) (hh : h ≤ 2) :
    Band P V a l h A q.B (width q T R) (q.d*T*h) (2*u) := by
  have inb {x} (hx : x ∈ Set.Icc l h) : x ∈ Set.Icc 1 2 :=
    ⟨t.h.lp.trans (ll.trans hx.1),hx.2.trans hh⟩
  have hp := zero_lt_one.trans_le (t.h.lp.trans (ll.trans lh))
  have bp := t.h.ap.trans_le t.h.ab
  have dp := t.h.dp
  have tp := t.h.tp
  have up := t.h.up
  have rn := t.rn
  refine ⟨by positivity,t.h.ap.trans_le t.lo,t.hi,by positivity,
    by have k := t.h.fp; unfold width; positivity,hp,fun _ hx => t.strip _ (inb hx),?_,?_⟩
  · intro x hx
    apply grid_on t.mp t.mu (t.grid _ (inb hx))
    exact t.h.lo.trans ((mul_le_mul t.lo (ll.trans hx.1)
      (zero_le_one.trans t.h.lp) (t.h.ap.trans_le t.lo).le).trans (t.strip x (inb hx)).1)
  intro x hx
  exact (t.near _ (inb hx)).trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))

theorem Track.room (t : Track q m u r T a b R A P V) {F l h : ℝ}
    (e : 2*u+q.A*F ≤ q.A*(h-l)) : 2*u+A*F ≤ A*(h-l) := by
  have pos := t.h.ap
  have non : 0 ≤ h-l-F := nonneg_of_mul_nonneg_right
    (by linarith only [e,t.h.up] : 0 ≤ q.A*(h-l-F)) pos
  linarith only [e,mul_le_mul_of_nonneg_right t.lo non]

theorem Track.jump (t : Track q m u r T a b R A P V) : q.J*u ≤ R := by
  by_contra! bad
  have b := t.block le_rfl t.h.al t.h.hh
  have test := b.steps (n:=0) (by norm_num;exact mul_pos t.h.up t.h.sp : (↑(0:ℕ):ℝ)*(2*(q.d*T*q.H)) < u*q.slack)
    (t.room t.h.room0) (.inl rfl)
  rw [Nat.cast_zero,width,t.h.prod] at test
  have kp : 0 < q.factor := t.h.fp
  have hp := zero_lt_one.trans_le (t.h.lp.trans t.h.al)
  linarith only [test,mul_lt_mul_of_pos_left bad (mul_pos kp hp),
    mul_lt_mul_of_pos_right t.h.jump t.h.up]

end Rotation.Chase
