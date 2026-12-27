import Rotation.ChaseEdge
noncomputable section
namespace Rotation.Chase
open Lattice
variable {q : Row} {m : ℕ} {u r T a b R A : ℝ} {P V : ℝ → ℝ}

theorem Track.reject (t : Track q m u r T a b R A P V) : False := by
  obtain ⟨v,vl,vh,phase⟩ := t.phase t.nz
  have vp := zero_lt_one.trans_le vl
  have sp := zero_lt_one.trans_le (t.h.lp.trans t.h.future)
  have pp := sp.trans_le t.h.band
  have up := t.h.up
  have rp := t.h.rp
  have bp := t.h.bot
  have dp := t.h.dp
  have inc := t.h.lp.trans t.h.future
  have high : q.v ≤ 2 := (le_mul_of_one_le_right pp.le t.h.mp).trans t.h.endpt
  have first : Gap V (q.s*1) (q.v*1) (v*|b| * u) := by
    apply phase_gap vp t.nz
    intro x hx
    have ok : x ∈ Set.Icc (1:ℝ) 2 := by
      simpa only [mul_one] using (show x ∈ Set.Icc ((1:ℝ)*1) (2*1) from
        ⟨(mul_le_mul_of_nonneg_right inc zero_le_one).trans hx.1,
          hx.2.trans (mul_le_mul_of_nonneg_right high zero_le_one)⟩)
    have a := t.qpos (v:=1) le_rfl hx.1 ok.2
    have wl := Phase.shift (phase x ok) 1
    rw [zpow_one,mul_assoc] at wl
    have lo : 1 ≤ V x/b/v*2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ vp];linarith only [a,vh]
    obtain ⟨i,hi⟩ := grid_on t.mp t.mu wl lo
    exact ⟨i,by linarith only [hi]⟩
  have p := t.test (v:=1) le_rfl le_rfl t.h.mp (by rw [mul_one];exact t.scales.2)
    (by simpa only [mul_one] using t.h.test1) first
  rw [t.h.prod,mul_one] at p
  have p' : v*|b| ≤ q.L*r := le_of_mul_le_mul_right
    (by linarith only [p,mul_le_mul_of_nonneg_right t.h.result (mul_pos up rp).le]) up
  have mass : q.bot*q.J*u ≤ |b| * r := by
    linarith only [t.scales.1,mul_le_mul_of_nonneg_left t.jump bp.le]
  have ueq := t.h.square
  have ratio : v*|b| * r ≤ q.L*u := by
    rw [ueq]
    linarith only [mul_le_mul_of_nonneg_right p' rp.le]
  have cap : R*v ≤ q.L/q.bot*u := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ bp).mpr
    linarith only [ratio,mul_le_mul_of_nonneg_left t.scales.1 vp.le]
  have vm : v ≤ q.M := by
    apply le_of_mul_le_mul_right _ (mul_pos (mul_pos bp t.h.jp) up)
    linarith only [ratio,mul_le_mul_of_nonneg_right t.h.phase up.le,
      mul_le_mul_of_nonneg_left mass vp.le]
  have second : Gap V (q.s*v) (q.v*v) (v*|b| * (2*u)) := by
    apply phase_gap vp t.nz
    intro x hx
    have ok : x ∈ Set.Icc (1:ℝ) 2 :=
      ⟨(inc.trans (le_mul_of_one_le_right sp.le vl)).trans hx.1,
        hx.2.trans ((mul_le_mul_of_nonneg_left vm pp.le).trans t.h.endpt)⟩
    exact grid_on t.mp t.mu (phase x ok)
      ((le_div_iff₀ vp).mpr (by simpa using t.qpos vl hx.1 ok.2))
  have p₂ := t.test vl vm le_rfl cap t.h.test2 second
  rw [t.h.prod] at p₂
  have low : q.bot*q.J*r ≤ |b| := by
    apply le_of_mul_le_mul_right _ rp
    rw [ueq] at mass
    linarith only [mass]
  linarith only [p₂,mul_le_mul_of_nonneg_left low (mul_pos vp up).le,
    mul_lt_mul_of_pos_right t.h.last (mul_pos (mul_pos vp up) rp)]

end Rotation.Chase
