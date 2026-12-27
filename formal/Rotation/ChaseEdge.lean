import Rotation.ChaseScale
noncomputable section
namespace Rotation.Chase
open Lattice
variable {q : Row} {m : ℕ} {u r T a b R A : ℝ} {P V : ℝ → ℝ}

theorem Track.nz (t : Track q m u r T a b R A P V) : b ≠ 0 := by
  have pos := lt_of_lt_of_le (mul_pos t.h.bot t.pos) t.scales.1
  intro eq
  simp [eq] at pos

theorem Track.qpos (t : Track q m u r T a b R A P V)
    {x v : ℝ} (vv : 1 ≤ v) (xl : q.s*v ≤ x) (xu : x ≤ 2) :
    v ≤ V x/b := by
  have sp := zero_lt_one.trans_le (t.h.lp.trans t.h.future)
  have kp : 0 < q.factor := t.h.fp
  have vp := zero_lt_one.trans_le vv
  have xp := (mul_pos sp vp).trans_le xl
  have bp := abs_pos.mpr t.nz
  have w := t.h.bot
  have main : 0 < q.bot*q.A-q.factor*r :=
    pos_of_mul_pos_left (lt_of_lt_of_le w t.h.qlo) sp.le
  have xlo := (t.h.lp.trans t.h.future).trans ((le_mul_of_one_le_right sp.le vv).trans xl)
  have hx : x ∈ Set.Icc (1:ℝ) 2 := ⟨xlo,xu⟩
  have tx := t.tie _ hx
  rw [show b*P x-V x=b*(P x-V x/b) by rw [mul_sub,mul_div_cancel₀ _ t.nz],abs_mul] at tx
  have step : q.bot*(P x-V x/b) ≤ q.factor*r*x := by
    apply le_of_mul_le_mul_left _ bp
    have sub := mul_le_mul_of_nonneg_left (le_abs_self (P x-V x/b)) bp.le
    linarith only [mul_le_mul_of_nonneg_left (sub.trans tx) w.le,
      mul_le_mul_of_nonneg_left t.scales.1 (mul_pos kp xp).le]
  have lo := (mul_le_mul_of_nonneg_right t.lo xp.le).trans (t.strip x hx).1
  apply le_of_mul_le_mul_left _ w
  linarith only [step,mul_le_mul_of_nonneg_left lo w.le,
    mul_le_mul_of_nonneg_right t.h.qlo vp.le,mul_le_mul_of_nonneg_left xl main.le]


/-- If just one first-channel value fits, the second grid must carry
the entire variation of the target over a short interval. -/
theorem Track.test (t : Track q m u r T a b R A P V)
    {v f W M : ℝ} (vl : 1 ≤ v) (vm : v ≤ M) (mh : M ≤ q.M)
    (cap : R*v ≤ W*u) (fit : (q.factor*W+4*q.B*q.d*r*M)*q.v+q.B*q.slack < 4)
    (gap : Gap V (q.s*v) (q.v*v) f) : f ≤ 2*q.d*T*(q.v*v) := by
  by_contra! bad
  have up := t.h.up
  have dp := t.h.dp
  have tp := t.h.tp
  have vp := zero_lt_one.trans_le vl
  have sp := zero_lt_one.trans_le (t.h.lp.trans t.h.future)
  have pp := sp.trans_le t.h.band
  have bp := t.h.ap.trans_le t.h.ab
  have capv := vm.trans mh
  have blk := t.block (t.h.future.trans (le_mul_of_one_le_right sp.le vl))
    (mul_le_mul_of_nonneg_right t.h.band vp.le)
    ((mul_le_mul_of_nonneg_left capv pp.le).trans t.h.endpt)
  let F := min f (2*q.d*T*(q.v*v)+u*q.slack)
  have room : (↑(1:ℕ):ℝ)*(2*(q.d*T*(q.v*v))) < F := by
    apply lt_min <;> norm_num <;> linarith only [bad,mul_pos up t.h.sp]
  have len : q.v-q.s ≤ q.v*v-q.s*v := by
    linarith only [le_mul_of_one_le_right (sub_nonneg.mpr t.h.band) vl]
  have fp : F ≤ 2*q.d*T*(q.v*v)+u*q.slack := min_le_right _ _
  have space : 2*u+q.A*F ≤ q.A*(q.v*v-q.s*v) := by
    have ma := mul_le_mul_of_nonneg_left capv (mul_pos (mul_pos dp tp) pp).le
    have a := t.h.ap
    have c : F ≤ 2*q.d*T*q.v*q.M+u*q.slack := by linarith only [ma,fp]
    linarith only [t.h.room1,mul_le_mul_of_nonneg_left c a.le,
      mul_le_mul_of_nonneg_left len a.le]
  have tiny : Gap V (q.s*v) (q.v*v) F := by
    intro x hx y hy
    exact (gap x hx y hy).imp_right ((min_le_left _ _).trans)
  have no := blk.steps room (t.room space) (.inr tiny)
  rw [Nat.cast_one,width,t.h.prod] at no
  rw [t.h.prod] at fp
  have kp : 0 < q.factor := t.h.fp
  linarith only [no,mul_le_mul_of_nonneg_left fp bp.le,
    mul_le_mul_of_nonneg_left cap (mul_pos kp pp).le,
    mul_le_mul_of_nonneg_left vm (mul_pos (mul_pos (mul_pos bp dp) (mul_pos up t.h.rp)) pp).le,
    mul_lt_mul_of_pos_right fit up]

theorem phase_gap {t : ℝ} (tp : 0 < t) (bn : b ≠ 0)
    {l h : ℝ} (grid : ∀ x ∈ Set.Icc l h, On u ((V x/b)/t)) :
    Gap V l h (t*|b| * u) := by
  intro x hx y hy
  by_cases eq : V x = V y
  · exact Or.inl eq
  right
  by_contra! bad
  have e := (grid x hx).sub (grid y hy)
  rw [← sub_div,← sub_div] at e
  have small : |(V x-V y)/b/t| < u := by
    rw [abs_div,abs_div,abs_of_pos tp,div_lt_iff₀ tp,div_lt_iff₀ (abs_pos.mpr bn)]
    linarith only [bad]
  have z := e.zero small
  have both : V x-V y = 0 := by
    field_simp at z
    simpa using z
  exact eq (sub_eq_zero.mp both)

end Rotation.Chase
