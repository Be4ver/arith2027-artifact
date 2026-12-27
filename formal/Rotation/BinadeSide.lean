import Rotation.BinadeRow
noncomputable section
namespace Rotation.Phase

variable {m : ℕ} {X : Set ℝ} {q : Table} {u r T a b R : ℝ}

theorem reject (h : Budget q u r T) (mp : 0 < m) (mu : u*(2*m)=1)
    (s : |a+b-1| ≤ q.c*T) (ha : 1/3 ≤ a) (order : |b| ≤ a) (_rn : 0 ≤ R)
    (eq : a*R^2=|b| * (4*(q.c*T)))
    (P Q L : Fin (num q T) → ℝ)
    (data : ∀ i, L i=a*P i+Q i)
    (words : ∀ i, Word m (m*P i))
    (sp : ∀ i j, Q i=Q j ∨ u*|Q i| ≤ |Q i-Q j|)
    (near : ∀ i, |L i-point q T i.val| ≤ q.v*T)
    (line : ∀ i, |P i*(a+b)-L i| ≤ R*q.H)
    (wed : ∀ i j, |P i*L j-P j*L i| ≤ R*q.H^2) : False := by
  have lim := radius h (by linarith only [ha]) order eq
  have pb (i) := bounds h s lim (point_in h i).1 (point_in h i).2 (near i) (line i)
  have psep (i j) := step mp mu (words i) (words j) (pb i).1
    ((pb i).2.trans_lt h.mhi) (pb j).1 ((pb j).2.trans_lt h.mhi)
  have jump := change h P L lim near pb psep wed
  have rp := (mul_pos h.jp h.up).trans_le jump
  have size_b := balance h (by linarith only [(abs_le.mp s).1]) ha jump eq
  apply overflow h rp
  refine Local.tag_bound P Q (by linarith only [h.up]) (mul_pos (mul_pos h.zp h.rp) rp)
    (fun i => ⟨(pb i).1,by linarith only [(pb i).2]⟩) psep ?_ ?_ ?_
  · intro i j same
    have w := wed i j
    rw [data j,data i,← same] at w
    exact width_of_eq (pb i).1 w
  · intro i j
    rcases sp i j with same|gap
    · exact .inl same
    have w := line i
    rw [data i] at w
    exact .inr ((second h rp size_b (pb i).1 w).trans gap)
  intro i j same e
  apply point_inj h L near
  rw [data i,data j,same,e]

theorem no_side (h : Budget q u r T) (mp : 0 < m) (mu : u*(2*m)=1)
    (mesh : Samples X (T/32))
    (s : |a+b-1| ≤ q.c*T) (ha : 1/3 ≤ a) (order : |b| ≤ a) (rn : 0 ≤ R)
    (eq : a*R^2=|b| * (4*(q.c*T)))
    (f g : ℝ → ℝ) (p v : ℝ) (hf : ∀ x ∈ X, Word m (f x)) (hg : ∀ x ∈ X, Word m (g x))
    (anc : a=p*f 1) (anc' : b=v*g 1)
    (ok : ∀ x ∈ X, |p*f x+v*g x-x| ≤ (q.c*T)*x)
    (thin : Slender X a R (fun x => p*f x) (fun x => v*g x)) : False := by
  have ap : 0 < a := by linarith only [ha]
  have ne : f 1 ≠ 0 := by intro e; rw [e,mul_zero] at anc;exact ap.ne' anc
  obtain ⟨c,cl,ch,words⟩ := factor mp ne (hf 1 mesh.anchor)
  have select (i : Fin (num q T)) := fold mesh h.tp cl ch
    (h.ll.trans (point_in h i).1) ((point_in h i).2.trans
      (show q.l+q.w ≤ q.H by linarith only [h.band,mul_pos h.Hpos h.tp])) h.small
  choose x hx d hd pos dist using select
  let P (i : Fin (num q T)) := d i*(f (x i)/f 1)
  let Q (i : Fin (num q T)) := d i*(v*g (x i))
  let L (i : Fin (num q T)) := d i*(p*f (x i)+v*g (x i))
  have pe (i) : a*P i=d i*(p*f (x i)) := by unfold P;rw [anc];field_simp
  have xp (i) := zero_lt_one.trans_le (mesh.bounds _ (hx i)).1
  have good (i) := estimate h (point_in h i).2 (pos i) (dist i) (ok _ (hx i))
  have pw (i) : Word m (m*P i) := by
    obtain ⟨z,hz,e⟩ := lift_word (hd i) (hf _ (hx i))
    rw [show P i=c*(z/f 1) by unfold P;rw [← mul_div_assoc,e,mul_div_assoc]]
    exact words z hz
  have sp (i j) : Q i=Q j ∨ u*|Q i| ≤ |Q i-Q j| := by
    obtain ⟨y,hy,ey⟩ := lift_word (hd i) (hg _ (hx i))
    obtain ⟨z,hz,ez⟩ := lift_word (hd j) (hg _ (hx j))
    have u1 : Q i=(v*c)*y := by unfold Q;rw [mul_left_comm,ey,mul_assoc]
    have u2 : Q j=(v*c)*z := by unfold Q;rw [mul_left_comm,ez,mul_assoc]
    rw [u1,u2]
    exact (sep_of_word (X:={r | Word m r}) (f:=id) mp mu h.up h.us
      (fun _ h' => h')).mul (v*c) y hy z hz
  refine reject h mp mu s ha order rn eq P Q L ?_ pw sp (fun i => (good i).2) ?_ ?_
  · intro i; rw [pe];unfold L Q;ring
  · intro i
    have lo := thin _ (hx i) 1 mesh.anchor
    apply le_of_mul_le_mul_left _ ap
    have aux := mul_le_mul_of_nonneg_left lo (pos i).le
    rw [← abs_of_pos (pos i),← abs_mul,abs_of_pos (pos i)] at aux
    rw [← abs_of_pos ap,← abs_mul,abs_of_pos ap]
    refine le_trans (le_trans (le_of_eq ?_) aux) ?_
    · congr 1
      rw [mul_sub,← mul_assoc,pe i]
      unfold L
      rw [anc,anc'];ring
    · linarith only [mul_le_mul_of_nonneg_left (good i).1 (mul_nonneg ap.le rn)]
  · intro i j
    have e := thin _ (hx i) _ (hx j)
    have aux := mul_le_mul_of_nonneg_left e (mul_pos (pos i) (pos j)).le
    rw [← abs_of_pos (mul_pos (pos i) (pos j)),← abs_mul,abs_of_pos (mul_pos (pos i) (pos j))] at aux
    apply le_of_mul_le_mul_left _ ap
    rw [← abs_of_pos ap,← abs_mul,abs_of_pos ap]
    refine le_trans (le_trans (le_of_eq ?_) aux) ?_
    · congr 1
      rw [mul_sub,← mul_assoc a (P i),← mul_assoc a (P j),pe i,pe j]
      unfold L
      ring
    have b₀ := mul_le_mul (good i).1 (good j).1 (mul_pos (pos j) (xp j)).le h.Hpos.le
    linarith only [mul_le_mul_of_nonneg_left b₀ (mul_nonneg ap.le rn)]

end Rotation.Phase
