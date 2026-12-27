import Rotation.ChaseTrack
noncomputable section
namespace Rotation.Chase
open Lattice
variable {q : Row} {m : ℕ} {u r T a b R A : ℝ} {P V : ℝ → ℝ}

theorem Track.pos (t : Track q m u r T a b R A P V) : 0 < R :=
  (mul_pos t.h.jp t.h.up).trans_le t.jump

theorem Track.volume (t : Track q m u r T a b R A P V) :
    |b| * r < q.top*R := by
  by_contra! high
  have rp := t.h.rp
  have up := t.h.up
  have zp := t.h.zp
  have bp := t.h.ap.trans_le t.h.ab
  have dp := t.h.dp
  have hp := zero_lt_one.trans_le (t.h.lp.trans t.h.al)
  have kp : 0 < q.factor := t.h.fp
  have gap : Gap V q.l q.H (q.z*r*R) := by
    have incl {x} (hx : x ∈ Set.Icc q.l q.H) : x ∈ Set.Icc 1 2 :=
      ⟨t.h.lp.trans hx.1,hx.2.trans t.h.hh⟩
    intro x hx y hy
    rcases t.space x (incl hx) y (incl hy) with h|h
    · exact Or.inl h
    have first : 1 ≤ P x := t.h.lo.trans
      ((mul_le_mul t.lo hx.1 (zero_le_one.trans t.h.lp) (t.h.ap.trans_le t.lo).le).trans
        (t.strip _ (incl hx)).1)
    have line := absErr (t.tie _ (incl hx))
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le first)] at line
    have low : |b| ≤ |V x|+q.factor*R*q.H := by
      linarith only [line,mul_le_mul_of_nonneg_left hx.2 (mul_pos kp t.pos).le,
        le_mul_of_one_le_right (abs_nonneg b) first]
    have L : q.z*R ≤ |V x| * r := by
      linarith only [high,mul_le_mul_of_nonneg_right low rp.le,
        mul_le_mul_of_nonneg_right t.h.margin t.rn]
    refine Or.inr (le_trans ?_ h)
    rw [t.h.square]
    linarith only [mul_le_mul_of_nonneg_right L rp.le]
  have blk := t.block le_rfl t.h.al t.h.hh
  have room : 2*u+q.A*(q.z*r*R) ≤ q.A*(q.H-q.l) := by
    linarith only [t.h.room,mul_le_mul_of_nonneg_left t.rc (mul_pos t.h.ap (mul_pos zp rp)).le]
  have v := blk.volume (mul_pos (mul_pos zp rp) t.pos) (t.room room) gap
  have bound : width q T R ≤ (q.factor+2*q.B*q.d*r/q.J)*R := by
    unfold width
    rw [t.h.prod,add_mul,div_mul_eq_mul_div]
    apply add_le_add_left
    apply (le_div_iff₀ t.h.jp).mpr
    linarith only [mul_le_mul_of_nonneg_left t.jump (mul_pos (mul_pos bp dp) rp).le]
  have pre : q.z*R ≤ q.d*q.H*(width q T R*q.H+q.B*q.z*r*R) := by
    apply le_of_mul_le_mul_left _ (mul_pos up rp)
    rw [t.h.prod] at v ⊢
    linarith only [v]
  linarith only [pre,mul_lt_mul_of_pos_right t.h.volume t.pos,
    mul_le_mul_of_nonneg_left bound (mul_pos dp (sq_pos_of_pos hp)).le]

theorem Track.balance (t : Track q m u r T a b R A P V) {w f : ℝ}
    (large : 2/3 ≤ f)
    (bound : 4*q.c*w^2*r ≤ f*(1-q.c*T-f))
    (small : |b| * r < w*R) : f ≤ a := by
  by_contra! lt
  have ap : 0 < a := by linarith only [t.large]
  have rp := t.h.rp
  have first : f*(1-q.c*T-f) ≤ a*|b| := by
    linarith only [mul_nonneg (sub_nonneg.mpr lt.le)
      (show 0 ≤ f+a-1+q.c*T by linarith only [large,t.large,mul_pos t.h.cp t.h.tp]),
      mul_le_mul_of_nonneg_left t.anchor ap.le,
      mul_le_mul_of_nonneg_left (le_abs_self b) ap.le]
  have strict := pow_lt_pow_left₀ small (mul_nonneg (abs_nonneg _) rp.le) (by decide : 2 ≠ 0)
  have eq := t.eq
  rw [t.h.prod,t.h.square] at eq
  linarith only [mul_le_mul_of_nonneg_right (bound.trans first)
      (mul_nonneg (abs_nonneg b) (sq_nonneg r)),
    mul_lt_mul_of_pos_left strict ap,congrArg (fun z : ℝ => w^2*z) eq]

theorem Track.scales (t : Track q m u r T a b R A P V) :
    q.bot*R ≤ |b| * r ∧ R ≤ (4*q.c*q.top/q.alpha)*u := by
  have stable : a*R^2=|b| * (4*q.c*u*r) := by
    have eq := t.eq
    rw [t.h.prod] at eq
    linarith only [eq]
  have cp := t.h.cp
  have up := t.h.up
  have f := t.balance t.h.alpha t.h.ma t.volume
  have alpha : 0 < q.alpha := by linarith only [t.h.alpha]
  have ap := alpha.trans_le f
  constructor
  · by_contra! small
    have lo := t.balance t.h.omega t.h.mb small
    have low := mul_le_mul lo t.jump (mul_pos t.h.jp up).le ap.le
    linarith only [stable,mul_le_mul_of_nonneg_right low t.rn,
      mul_lt_mul_of_pos_right t.h.lower (mul_pos up t.pos),
      mul_lt_mul_of_pos_left small (mul_pos cp up)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ alpha).mpr
  apply le_of_mul_le_mul_right _ t.pos
  linarith only [stable,mul_le_mul_of_nonneg_right f (sq_nonneg R),
    mul_lt_mul_of_pos_left t.volume (mul_pos cp up)]

end Rotation.Chase
