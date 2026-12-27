import Rotation.Feedback

namespace Rotation.Align.Probe

/-- Nearest-even index for a nonnegative integer number of ticks
on a grid of spacing q ticks. The tested q are strictly positive. -/
def index (x q : ℕ) : ℕ :=
  x/q + if 2*(x%q) > q ∨ (2*(x%q) = q ∧ x/q%2 = 1) then 1 else 0

/-- Tick size is 2^(E-50). Two stages of truncation are applied to the
fresh midpoint and the magnitude of a unit or zero incoming pulse.
Here h=0 means an even lower neighbor, and h=1 an odd lower neighbor.
The pulse codes 0,1,2 denote -1,0,1 respectively. -/
def result (j g h p : ℕ) : ℕ :=
  let m := 2^j
  let mid := m*(2^50+(2*h+1)*2^26)
  let d := 2^(j-g)
  let v := mid/d*d
  let a := 1/d*d
  let x := if p=0 then v-a else if p=1 then v else v+a
  index x (m*2^27)

/-- Closed-form prediction including the two unperturbed midpoint controls.
The finite cap g=4 also models the rule ignoring carries. -/
def predicted (j g h p : ℕ) : ℕ :=
  2^23+h + if g<j ∨ p=1 then h else if p=2 then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem midpoint : ∀ i : Fin 4, ∀ g : Fin 5, ∀ h : Fin 2, ∀ p : Fin 3,
    result (i.val+1) g.val h.val p.val = predicted (i.val+1) g.val h.val p.val := by
  decide +kernel

/-- The four positive pulses with even lower neighbor separate all
adjacent thresholds. In the single-precision case only the first three
are needed. The theorem is for integer ticks, independent of E. -/
theorem separates {g k : ℕ} (h : g < k) (cap : k ≤ 4) :
    result (g+1) g 0 2 = 2^23 ∧ result (g+1) k 0 2 = 2^23+1 := by
  have a := midpoint ⟨g,by omega⟩ ⟨g,by omega⟩ 0 2
  have b := midpoint ⟨g,by omega⟩ ⟨k,by omega⟩ 0 2
  change result (g+1) g 0 2 = predicted (g+1) g 0 2 at a
  change result (g+1) k 0 2 = predicted (g+1) k 0 2 at b
  rw [a,b]
  simp [predicted,show ¬ k < g+1 by omega]

end Rotation.Align.Probe
