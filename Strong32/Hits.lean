module

public import Strong32.Ladder
public import Strong32.Leaves

/-! Theorem 3.2 with one fixed rate matrix, step 6. A damaged window of level j contains a tree of rank j,
with all leaves supported in the window. So a wrong letter whose terminal strip is blue is explained by a
tree of some rank, at a distance which depends on the rank and the design only. -/

@[expose] public section

namespace Strong32
open MeasureTheory Cont32 Cont32.Machine Gacs.Paper Gacs.Paper.Eleven
open Seven (Paths MarkedRule timeMark Region)
open Gacs.Paper.SelfOrg (Bottom C₂ stay girth)
open scoped Classical ENNReal
noncomputable section

/-- Trusted distances of a design. -/
def trust (f : Layout) (j : ℕ) : ℕ := 4*reach f j+100

theorem hi_le (f : Layout) (paid : funded f) (j : ℕ) : hiFactor f.R j ≤ f.R^((j+1)*(j+6)) := by
  have h := upper_period f (j+1) paid
  refine le_trans ?_ h
  exact Nat.le_mul_of_pos_left _ (scales_pos f.large j).2.2

theorem B_le (f : Layout) (j : ℕ) : B f.R (j+1) ≤ f.R^((j+1)*(j+6)) := by
  have R1 : 0 < f.R := by have := f.large; omega
  induction j with
  | zero => simpa [B,Q] using Nat.pow_le_pow_right R1 (show 2 ≤ 6 by norm_num)
  | succ j ih =>
    calc B f.R (j+1+1) = B f.R (j+1)*f.R^(j+1+2) := rfl
      _ ≤ f.R^((j+1)*(j+6))*f.R^(j+1+2) := Nat.mul_le_mul_right _ ih
      _ = f.R^((j+1)*(j+6)+(j+1+2)) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right R1 (by nlinarith)

theorem trust_le (f : Layout) (paid : funded f) (j : ℕ) : trust f j ≤ (10^20*f.R^12)^((j+1)^2) := by
  have R1 : 1 ≤ f.R := by have := f.large; omega
  set P := f.R^((j+1)*(j+6)) with hP
  have P1 : 1 ≤ P := Nat.one_le_pow _ _ R1
  have h := hi_le f paid j
  have b := B_le f j
  rw [← hP] at h b
  have w : SelfOrg.wide f j+1 ≤ 10^9*P := by
    unfold SelfOrg.wide
    norm_num [C₂,stay,girth,Twelve.span₀]
    omega
  have t : trust f j ≤ 10^20*(P*P) := by
    unfold trust reach
    rw [← hP]
    have := Nat.mul_le_mul w b
    have : P ≤ P*P := Nat.le_mul_of_pos_left _ P1
    nlinarith
  calc _ ≤ _ := t
    _ = 10^20*f.R^(2*((j+1)*(j+6))) := by rw [hP,← pow_add]; congr 2; ring
    _ ≤ 10^20*f.R^(12*(j+1)^2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right R1 (by nlinarith))
    _ ≤ (10^20)^((j+1)^2)*(f.R^12)^((j+1)^2) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity) _)
    _ = _ := (mul_pow ..).symm

theorem reach_ge (f : Layout) (j : ℕ) : 100000*B f.R (j+1)+100000*f.R^((j+1)*(j+6)) ≤ reach f j := by
  unfold reach
  have := Nat.zero_le (SelfOrg.wide f j*B f.R (j+1))
  nlinarith

/-- The places seen by a window. -/
def shadow (s : Ten.Size) (c : Ten.Point) : Region := {z | (z.1,-(z.2:ℝ)) ∈ Ten.broad s c}

theorem Tree.root {S : Scale} {cl : Tile → Tile → Prop} {D : Set Tile} {j : ℕ} {p : Tile} {A : Finset Tile}
    (t : Tree S cl D j p A) : p ∈ A := by
  induction t with
  | leaf p h => exact Finset.mem_singleton_self _
  | fork j p q A B _ _ _ _ x _ => exact Finset.mem_union_left _ x

/-- What a window tells about a tile whose places it sees. -/
theorem seen {M g : ℕ} (hg : 0 < g) {s : Ten.Size} {c : Ten.Point} {p : Tile} {k : ℕ} (hk : p.2 = k)
    (h : hold M g p ⊆ shadow s c) : Ten.spanMargin s.B c.1 p.1 ∧
      c.2-6*s.T ≤ -(((k:ℝ)+2)*rows M g) ∧ -(((k:ℝ)+2)*rows M g) < c.2+7*s.T := by
  have pk : p = (p.1,(k:ℤ)) := Prod.ext rfl hk
  have z := hold_end (M := M) hg k p.1
  rw [← pk] at z
  have q := h z
  have e : c.2-6*s.T ≤ -((((k+2)*rows M g:ℕ):Time):ℝ) := q.2.1
  have l : -((((k+2)*rows M g:ℕ):Time):ℝ) < c.2+7*s.T := q.2.2
  push_cast at e l
  exact ⟨q.1,e,l⟩

theorem unseen {m q M g : ℕ} {Tr : MarkedRule q} {w : Paths (bits m q)} (hg : 0 < g) {s s' : Ten.Size} {c c' : Ten.Point} {a d : Tile}
    (ha : a ∈ Dirty Tr M g w) (hd : d ∈ Dirty Tr M g w) (h : hold M g a ⊆ shadow s c) (h' : hold M g d ⊆ shadow s' c')
    (dis : Disjoint (Ten.broad s c) (Ten.broad s' c')) : ¬clash a d := by
  intro cl
  obtain ⟨k,hk,_⟩ := ha
  obtain ⟨l,hl,_⟩ := hd
  obtain ⟨a,a2⟩ := a
  obtain ⟨d,d2⟩ := d
  dsimp only at hk hl
  subst hk hl
  exact clash_meet (M := M) hg cl (Set.disjoint_left.mpr fun z z1 z2 => Set.disjoint_left.mp dis (h z1) (h' z2))

theorem between {c T U x y P : ℝ} (u : 0 < U) (t : T ≤ P*U) (e : c-6*T ≤ -((x+2)*U)) (l : -((y+2)*U) < c+7*T) : x-y ≤ 13*P := by
  refine le_of_mul_le_mul_right (?_ : _*U ≤ _*U) u
  linarith

variable {m M g : ℕ} (hM : 16000004 ≤ M) (hg : 0 < g) {b : Bottom}

set_option quotPrecheck false in
local notation "GG" => Cell.ground (clock m M g hM hg)

theorem top_le (paid : funded b.plan) (j : ℕ) :
    (Moved.Gacs.Paper.Eleven.size GG b.plan.large (j+1)).T ≤ (b.plan.R^((j+1)*(j+6)):ℕ)*rows M g :=
  up_scale (G := GG) b.plan paid j

theorem hit_tree (paid : funded b.plan) (big : 1 ≤ m) (mark : timeMark b.tr) {w : Paths (bits m b.q)} (j : ℕ) :
    ∀ c, w ∈ Ten.hits (Moved.Gacs.Paper.Eleven.size GG b.plan.large j)
      (Moved.Gacs.Paper.Ten.islands GG (Moved.Gacs.Paper.Eleven.scales GG b.plan.large) b.tr j) c →
    ∃ p A, Tree (scale (trust b.plan)) clash (Dirty b.tr M g w) j p A ∧
      ∀ a ∈ A, hold M g a ⊆ shadow (Moved.Gacs.Paper.Eleven.size GG b.plan.large j) c := by
  have up2 : 4 ≤ rows M g := le_trans (show 4 ≤ M+4 by omega) (Nat.le_mul_of_pos_right _ hg)
  have up2' : (4:ℝ) ≤ rows M g := by exact_mod_cast up2
  induction j with
  | zero =>
    intro c h
    have first : Moved.Gacs.Paper.Eleven.size GG b.plan.large 0 = Moved.Gacs.Paper.Ten.bottomSize GG :=
      (Moved.Gacs.Paper.Eleven.scales GG b.plan.large).first
    rw [first] at h ⊢
    obtain ⟨K,d,lo,hi⟩ := flag_dirty (hM := hM) (hg := hg) big mark c h
    refine ⟨(c.1,K),{(c.1,(K:ℤ))},.leaf _ ⟨K,rfl,d⟩,?_⟩
    intro a ha z hz
    rw [Finset.mem_singleton.mp ha] at hz
    obtain ⟨x,y,z'⟩ := hz
    dsimp only at x y z'
    push_cast at y z'
    refine ⟨?_,?_,?_⟩
    · change Ten.spanMargin ((1:ℕ):ℤ) c.1 z.1
      unfold Ten.spanMargin
      rw [x]; norm_num; omega
    · change c.2-6*(rows M g:ℝ) ≤ -(z.2:ℝ)
      linarith
    · change -(z.2:ℝ) < c.2+7*(rows M g:ℝ)
      linarith
  | succ j ih =>
    intro c h
    obtain ⟨⟨c1,c2⟩,mem,h1,h2⟩ := Ten.bridge (Moved.Gacs.Paper.Eleven.step GG b.plan.large j) h
    obtain ⟨n1,n2,dis⟩ := (Finset.mem_filter.mp mem).2
    obtain ⟨p,A,t,ta⟩ := ih c1 h1
    obtain ⟨q,C,u,ua⟩ := ih c2 h2
    have in1 (a) (ha : a ∈ A) : hold M g a ⊆ shadow _ c := fun z hz => n1.region (ta a ha hz)
    have in2 (a) (ha : a ∈ C) : hold M g a ⊆ shadow _ c := fun z hz => n2.region (ua a ha hz)
    refine ⟨p,A ∪ C,.fork j p q A C t u ?_ ?_,fun a ha => (Finset.mem_union.mp ha).elim (in1 a) (in2 a)⟩
    · obtain ⟨k,hk,_⟩ := t.dirty p t.root
      obtain ⟨l,hl,_⟩ := u.dirty q u.root
      obtain ⟨s1,e1,l1⟩ := seen hg hk (in1 p t.root)
      obtain ⟨s2,e2,l2⟩ := seen hg hl (in2 q u.root)
      have bB : 0 < B b.plan.R (j+1) := (scales_pos b.plan.large (j+1)).1
      change Ten.spanMargin (B b.plan.R (j+1):ℕ) c.1 p.1 at s1
      change Ten.spanMargin (B b.plan.R (j+1):ℕ) c.1 q.1 at s2
      unfold Ten.spanMargin at s1 s2
      have sm : 10*B b.plan.R (j+1)+13*b.plan.R^((j+1)*(j+6))+1 ≤ (scale (trust b.plan)).gap j := by
        have : (scale (trust b.plan)).gap j = (scale (trust b.plan)).rho (j+1)+(scale (trust b.plan)).rho j+3*trust b.plan j := rfl
        have r := reach_ge b.plan j
        have t : trust b.plan j = 4*reach b.plan j+100 := rfl
        omega
      have T := top_le (m := m) hM hg paid j
      have z1 : (k:ℤ)-l ≤ 13*(b.plan.R^((j+1)*(j+6)):ℕ) := by exact_mod_cast between (by linarith) T e1 l2
      have z2 : (l:ℤ)-k ≤ 13*(b.plan.R^((j+1)*(j+6)):ℕ) := by exact_mod_cast between (by linarith) T e2 l1
      set P := b.plan.R^((j+1)*(j+6))
      have sm' : 10*(B b.plan.R (j+1):ℤ)+13*(P:ℤ)+1 ≤ (scale (trust b.plan)).gap j := by exact_mod_cast sm
      refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
      · omega
      · omega
      · rw [hk,hl]; omega
      · rw [hk,hl]; omega
    · exact fun a ha d hd => unseen hg (t.dirty a ha) (u.dirty d hd) (ta a ha) (ua d hd) dis

/-- The tile of a place. -/
def tileOf (M g : ℕ) (x : ℤ) (n : ℕ) : Tile := (x,((n/rows M g:ℕ):ℤ))

/-- **A struck place is explained by a tree.** -/
theorem explained (paid : funded b.plan) (big : 1 ≤ m) (mark : timeMark b.tr) {w : Paths (bits m b.q)} {x : ℤ} {t : ℕ}
    (h : Struck GG b w x t) :
    ∀ z, near 50 (tileOf M g x t) z → Explained (scale (trust b.plan)) clash (Dirty b.tr M g w) z := by
  intro z slack
  obtain ⟨j,c,h,hx,ht⟩ := h
  obtain ⟨p,A,tr,ta⟩ := hit_tree hM hg paid big mark j c h
  refine ⟨j,p,A,tr,?_⟩
  suffices H : near (4*reach b.plan j+50) (tileOf M g x t) p from (slack.symm.trans H).mono (show 50+(4*reach b.plan j+50) ≤ 4*reach b.plan j+100 by omega)
  obtain ⟨k,hk,_⟩ := tr.dirty p tr.root
  obtain ⟨s1,e1,l1⟩ := seen hg hk (ta p tr.root)
  change Ten.spanMargin (B b.plan.R j:ℕ) c.1 p.1 at s1
  unfold Ten.spanMargin at s1
  have u0 : 0 < rows M g := Nat.mul_pos (by omega) hg
  have u1 : (0:ℝ) < rows M g := by exact_mod_cast u0
  have bB : B b.plan.R j ≤ B b.plan.R (j+1) :=
    Nat.le_mul_of_pos_right _ (by have := (base_factors b.plan.large j).1; have := b.plan.large; omega)
  have B1 : 100000*B b.plan.R (j+1)+100000*b.plan.R^((j+1)*(j+6)) ≤ reach b.plan j := by
    unfold reach
    have := Nat.zero_le (SelfOrg.wide b.plan j*B b.plan.R (j+1))
    nlinarith
  have T : (Moved.Gacs.Paper.Eleven.size GG b.plan.large j).T ≤ (b.plan.R^((j+1)*(j+6)):ℕ)*rows M g := by
    have a := up_next (G := GG) b.plan j
    have b' := top_le (m := m) hM hg paid j
    have : (0:ℝ) ≤ Moved.Gacs.Paper.Eleven.upper GG b.plan.R j := Nat.cast_nonneg _
    change (Moved.Gacs.Paper.Eleven.upper GG b.plan.R (j+1):ℝ) ≤ _ at b'
    change (Moved.Gacs.Paper.Eleven.upper GG b.plan.R j:ℝ) ≤ _
    linarith
  set TT := (Moved.Gacs.Paper.Eleven.size GG b.plan.large j).T
  set P := b.plan.R^((j+1)*(j+6))
  change |-c.2-(t:ℝ)| ≤ (reach b.plan j:ℝ)*(rows M g:ℕ) at ht
  rw [abs_le] at hx ht
  have d1 : ((t/rows M g:ℕ):ℝ)*rows M g ≤ t := by exact_mod_cast Nat.div_mul_le_self _ _
  have d2 : (t:ℝ) < (((t/rows M g:ℕ):ℝ)+1)*rows M g := by
    have : t < (t/rows M g+1)*rows M g := by rw [Nat.succ_mul]; have := Nat.div_add_mod t (rows M g); have := Nat.mod_lt t u0; rw [mul_comm]; omega
    exact_mod_cast this
  set K := t/rows M g
  have B1' : 100000*(B b.plan.R (j+1):ℤ)+100000*(P:ℤ) ≤ reach b.plan j := by exact_mod_cast B1
  have bB' : (B b.plan.R j:ℤ) ≤ B b.plan.R (j+1) := by exact_mod_cast bB
  have z1 : (k:ℤ)-K ≤ reach b.plan j+7*P := by
    have z : ((k:ℝ)-K)*rows M g ≤ (reach b.plan j+7*P)*rows M g := by linarith
    have := le_of_mul_le_mul_right z u1
    exact_mod_cast this
  have z2 : (K:ℤ)-k ≤ reach b.plan j+7*P+2 := by
    have z : ((K:ℝ)-k)*rows M g ≤ (reach b.plan j+7*P+2)*rows M g := by linarith
    have := le_of_mul_le_mul_right z u1
    exact_mod_cast this
  have r : ((4*reach b.plan j+50:ℕ):ℤ) = 4*(reach b.plan j:ℤ)+50 := by push_cast; rfl
  have P0 : (0:ℤ) ≤ P := Nat.cast_nonneg _
  have B0 : (0:ℤ) ≤ B b.plan.R (j+1) := Nat.cast_nonneg _
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> rw [r]
  · change _ ≤ x-p.1; omega
  · change x-p.1 ≤ _; omega
  · change _ ≤ (K:ℤ)-p.2; rw [hk]; omega
  · change (K:ℤ)-p.2 ≤ _; rw [hk]; omega

end
end Strong32
#print axioms Strong32.trust_le
#print axioms Strong32.explained
