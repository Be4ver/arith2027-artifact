import Rotation.SevenShell

noncomputable section
namespace Rotation.Shell.Seven
open Local

theorem obstruction {a b r s t w : ℝ}
    (fa : F16 a) (fb : F16 b) (fr : F16 r) (ba : b ≤ a) (bp : 0 ≤ b)
    (aa : |81/64-(a^2+b^2)| ≤ 15/16777216) (atZ : Nearest (a*r+b*s) t)
    (atS : Nearest (r^2+s^2) w) :
    26/25*(1/2048) ≤ |t-9/8*(1+1/2048)| ∨ 26/25*(1/2048) ≤ |w-(1+1/2048)^2| := by
  obtain ⟨ay,bs⟩ := aligned fa fb ba bp aa
  subst a
  by_contra! bad
  obtain ⟨tl,tu⟩ := abs_lt.mp bad.1
  obtain ⟨wl,wu⟩ := abs_lt.mp bad.2
  have h := abs_le.mp (inside (by linarith) (by linarith) atZ)
  have k := (abs_le.mp (inside (by linarith) (by linarith) atS)).1
  have norm := (abs_le.mp aa).1
  have dist : (s-2049/2304*b)^2 ≤ (39/1000)^2 := by
    linarith only [h.2,k,norm,tl,wu,sq_nonneg (r-(1+1/2048))]
  have gap : |s-2049/2304*b| ≤ 39/1000 := by
    nlinarith only [dist,sq_abs (s-2049/2304*b)]
  have v : |s| ≤ 1/25 := by
    obtain ⟨vl,vu⟩ := abs_le.mp gap
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have prod := abs_le.mp (mulAbs (show |b| ≤ 1/1024 by rwa [abs_of_nonneg bp]) v)
  rcases Dual.midpoint (p:=10) (u:=1/2048) (by norm_num) (by norm_num) (by norm_num)
    (subformat fr) with lo|hi
  · linarith only [lo,tl,h.2,prod.2]
  linarith only [hi,tu,h.1,prod.1]

/-- Seven steps of slack in one diagonal constraint on a shared, unit-weight two-word code.
All four binary16 words are signed.  Each output may use any nearest
binary32 value of its exact dot product, including either choice at a tie.
No constraint is placed on the code for 1 or on any cross anchor. -/
theorem seven_steps {a b r s t w u : ℝ}
    (fa : F16 a) (fb : F16 b) (fr : F16 r) (fs : F16 s)
    (atY : Nearest (a^2+b^2) u) (slack : |81/64-u| ≤ 7/8388608)
    (atZ : Nearest (a*r+b*s) t) (atS : Nearest (r^2+s^2) w) :
    26/25*(1/2048) ≤ |t-9/8*(1+1/2048)| ∨ 26/25*(1/2048) ≤ |w-(1+1/2048)^2| := by
  obtain ⟨sl,su⟩ := abs_le.mp slack
  have near := inside (by linarith) (by linarith) atY
  have aa : |81/64-(a^2+b^2)| ≤ 15/16777216 := by
    linarith only [triangle (by ring : 81/64-(a^2+b^2)=(81/64-u)+(u-(a^2+b^2))) slack near]
  obtain ⟨fr',ar,rr⟩ := signed (a:=a) fr
  obtain ⟨fs',bs,ss⟩ := signed (a:=b) fs
  rw [← ar, ← bs] at atZ
  rw [← rr, ← ss] at atS
  rw [← sq_abs a,← sq_abs b] at aa
  rcases le_total |b| |a| with ba|ab
  · exact obstruction (absolute fa) (absolute fb) fr' ba (abs_nonneg b) aa atZ atS
  rw [add_comm (|a|^2)] at aa
  rw [add_comm] at atZ atS
  exact obstruction (absolute fb) (absolute fa) fs' ab (abs_nonneg a) aa atZ atS

end Rotation.Shell.Seven
