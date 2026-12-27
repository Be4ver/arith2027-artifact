import Rotation.Edges
import Rotation.Correction

noncomputable section
namespace Rotation.Gemm

theorem adjusted_impossible {S T : Set ℝ} {u l v d g k e : ℝ}
    (he : 0 ≤ e) (e1 : e < 1) (bg : 1 ≤ g)
    (p : ends S u l) (q : ends T v d)
    (h : e*(u+l) < g*(1-16/k)*(u-l)) (h' : e*(v+d) < g*(1-16/k)*(v-d))
    (st : ∀ x ∈ S, ∀ y ∈ T, |(g+1)*x-(g-1)*y-2| ≤ 2*e+8*g*((u-l+(v-d))/k))
    (ts : ∀ y ∈ T, ∀ x ∈ S, |(g+1)*y-(g-1)*x-2| ≤ 2*e+8*g*((v-d+(u-l))/k)) :
    False := by
  have s := p.bound q bg st
  have t := q.bound p bg ts
  have hi := mul_le_mul_of_nonneg_left (add_le_add s.1 t.1) (show 0 ≤ 1-e by linarith)
  have lo := mul_le_mul_of_nonneg_left (add_le_add s.2 t.2) (show 0 ≤ 1+e by linarith)
  simp only [div_eq_mul_inv] at h h' hi lo
  linarith only [h,h',hi,lo]

theorem budget_big {k : ℕ} {G η : ℝ} (hg : 3 ≤ G) (he : 0 ≤ η)
    (hr : 1 ≤ refined k G η) : 1 ≤ budget k G η := by
  have pg : 0 < G := by linarith
  have b : 0 ≤ budget k G η := by unfold budget; positivity
  exact hr.trans (mul_le_of_le_one_right b (sub_le_self _ (by positivity)))

end Rotation.Gemm
