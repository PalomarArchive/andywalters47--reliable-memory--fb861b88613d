module

public import Cont32.Lasting

/-! Theorem 3.2 with one fixed rate matrix, step 3. The deterministic side of §21.4 on a ground.
If the wide strip at the terminal level is blue, then a wrong letter at (x,t) has a damaged window of some
level j close to (x,t), at a distance which depends on j and the design only. -/

@[expose] public section

namespace Strong32
open MeasureTheory Cont32 Gacs.Paper Gacs.Paper.Eleven
open Gacs.Paper.SelfOrg (Bottom C₂ stay girth wide Ready)
open scoped Classical ENNReal
noncomputable section
local notation "Cr" => Carried.Gacs.Paper.SelfOrg.Cutoff
variable (G : Ground) {b : Bottom} {c : ℝ}

/-- The distance at which level j can spoil a letter, in sites and in dwell periods. -/
def reach (f : Layout) (j : ℕ) : ℕ :=
  100000*(wide f j+1)*B f.R (j+1) + 100000*f.R^((j+1)*(j+6))

/-- A damaged window of level j, by the plain recursion, at a point c near row t of site x. -/
def Struck (b : Bottom) (w : Moved.Gacs.Paper.SelfOrg.Sample G b) (x : ℤ) (t : ℕ) : Prop :=
  ∃ (j : ℕ) (p : Ten.Point), w ∈ Ten.hits (Moved.Gacs.Paper.Eleven.size G b.plan.large j)
      (Moved.Gacs.Paper.Ten.islands G (Moved.Gacs.Paper.Eleven.scales G b.plan.large) b.tr j) p ∧
    |p.1-x| ≤ reach b.plan j ∧ |-p.2-(t:ℝ)| ≤ (reach b.plan j:ℝ)*G.up

variable {G}

theorem late_hit (j : ℕ) {w : Moved.Gacs.Paper.SelfOrg.Sample G b} {p : Ten.Point}
    (h : w ∈ Ten.hits (Moved.Gacs.Paper.Eleven.size G b.plan.large j) (Carried.Gacs.Paper.SelfOrg.scars G b j) p)
    (l : j = 0 ∨ p.2+(Moved.Gacs.Paper.Eleven.upper G b.plan.R j:ℝ) ≤ -(1+10*(Moved.Gacs.Paper.Eleven.upper G b.plan.R j:ℝ))) :
    w ∈ Ten.hits (Moved.Gacs.Paper.Eleven.size G b.plan.large j)
      (Moved.Gacs.Paper.Ten.islands G (Moved.Gacs.Paper.Eleven.scales G b.plan.large) b.tr j) p := by
  obtain ⟨z,v,m⟩ := h
  rcases l with rfl|l
  · exact ⟨z,v,m⟩
  refine ⟨z,v,(Moved.Gacs.Paper.Ten.startup_late G (Moved.Gacs.Paper.Eleven.scales G b.plan.large) b.tr j w z ?_).mp m⟩
  have a := v.2.2
  change z.2 < p.2+(Moved.Gacs.Paper.Eleven.upper G b.plan.R j:ℝ) at a
  change 1+10*(Moved.Gacs.Paper.Eleven.upper G b.plan.R j:ℝ) ≤ -z.2
  linarith

theorem up_scale (f : Layout) (paid : funded f) (j : ℕ) :
    (Moved.Gacs.Paper.Eleven.upper G f.R (j+1):ℝ) ≤ (f.R^((j+1)*(j+6)):ℕ)*G.up := by
  have := Moved.Gacs.Paper.Eleven.upper_period G f (j+1) paid
  rw [mul_comm] at this
  exact_mod_cast this

theorem up_next (f : Layout) (j : ℕ) :
    2*(Moved.Gacs.Paper.Eleven.upper G f.R j:ℝ) ≤ Moved.Gacs.Paper.Eleven.upper G f.R (j+1) := by
  have q := large_factors f.large j
  have r := Nat.mul_le_mul_left (Moved.Gacs.Paper.Eleven.upper G f.R j) (show 2 ≤ hiFactor f.R j by omega)
  change _ ≤ Moved.Gacs.Paper.Eleven.upper G f.R (j+1) at r
  rw [mul_comm] at r
  exact_mod_cast r

variable (m : Moved.Gacs.Paper.SelfOrg.Trial G b c) (u : Carried.Gacs.Paper.SelfOrg.Image G b)
  {n t j : ℕ} {x : ℤ} {w : Moved.Gacs.Paper.SelfOrg.Sample G b}

theorem early (g : Cr G b.plan n t) (l : j < n) :
    (C₂:ℝ)*Moved.Gacs.Paper.Eleven.upper G b.plan.R (j+1) ≤ Carried.Gacs.Paper.SelfOrg.observe G b.plan j t ∧
    (t:ℝ)-2*stay*Moved.Gacs.Paper.Eleven.upper G b.plan.R j ≤ Carried.Gacs.Paper.SelfOrg.observe G b.plan j t := by
  have mono : Monotone (Carried.Gacs.Paper.SelfOrg.rise G b.plan) :=
    monotone_nat_of_le_succ (fun i => by rw [Carried.Gacs.Paper.SelfOrg.rise_succ]; omega)
  have d := mono (show j+1 ≤ n by omega)
  have e := g.before
  have r := (Carried.Gacs.Paper.SelfOrg.rise_bounds G b.plan j).2
  rw [Carried.Gacs.Paper.SelfOrg.rise_succ] at d
  have h1 : C₂*Moved.Gacs.Paper.Eleven.upper G b.plan.R (j+1) ≤ Carried.Gacs.Paper.SelfOrg.observe G b.plan j t := by
    unfold Carried.Gacs.Paper.SelfOrg.observe
    have := Nat.mul_le_mul_left (C₂+stay) d
    rw [mul_add,add_mul,add_mul] at this
    omega
  have h2 : t ≤ Carried.Gacs.Paper.SelfOrg.observe G b.plan j t+2*stay*Moved.Gacs.Paper.Eleven.upper G b.plan.R j := by
    unfold Carried.Gacs.Paper.SelfOrg.observe
    have := Nat.mul_le_mul_left stay r
    rw [show stay*(2*Moved.Gacs.Paper.Eleven.upper G b.plan.R j) = 2*stay*Moved.Gacs.Paper.Eleven.upper G b.plan.R j by ring] at this
    omega
  constructor
  · exact_mod_cast h1
  · have : (t:ℝ) ≤ Carried.Gacs.Paper.SelfOrg.observe G b.plan j t+2*stay*Moved.Gacs.Paper.Eleven.upper G b.plan.R j := by exact_mod_cast h2
    linarith

theorem numbers : (C₂:ℝ) = 78*((Twelve.span₀:ℝ)+3)+2 ∧ (stay:ℝ) = 170 ∧ (Twelve.span₀:ℝ) ≤ 100 ∧ 0 ≤ (Twelve.span₀:ℝ) := by
  refine ⟨by unfold C₂; push_cast; ring,by norm_num [stay],by norm_num [Twelve.span₀],Nat.cast_nonneg _⟩

/-- A step down the hierarchy fails only next to damage. -/
theorem fall (paid : funded b.plan) (g : Cr G b.plan n t) (l : j < n) (k : Carried.Gacs.Paper.SelfOrg.descends G u w m.msg j)
    (up : w ∈ Carried.Gacs.Paper.SelfOrg.F G m u x t (j+1)) (no : w ∉ Carried.Gacs.Paper.SelfOrg.F G m u x t j) :
    Struck G b w x t := by
  have h := Carried.Gacs.Paper.SelfOrg.trickles G m u (x := x) g l k ⟨up,no⟩
  obtain ⟨⟨i,k⟩,hi,h⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨hi,hk⟩ := Finset.mem_product.mp hi
  replace hi := Finset.mem_range.mp hi
  replace hk := Finset.mem_range.mp hk
  dsimp only at hi hk
  obtain ⟨o1,o2⟩ := early (G := G) (b := b) g l
  obtain ⟨n1,n2,n3,n4⟩ := numbers
  have s := Moved.Gacs.Paper.Eleven.scales_pos G b.plan.large j
  have u0 : (0:ℝ) < Moved.Gacs.Paper.Eleven.upper G b.plan.R j := by exact_mod_cast s.2.2
  have u1 : (1:ℝ) ≤ Moved.Gacs.Paper.Eleven.upper G b.plan.R j := by exact_mod_cast s.2.2
  have dbl := up_next (G := G) b.plan j
  have sc := up_scale (G := G) b.plan paid j
  have lagTime : (SelfOrg.lag b.plan j:ℝ)*Moved.Gacs.Paper.Eleven.upper G b.plan.R j =
      (stay+Twelve.span₀+24)*Moved.Gacs.Paper.Eleven.upper G b.plan.R (j+1) := by
    rw [show Moved.Gacs.Paper.Eleven.upper G b.plan.R (j+1) = Moved.Gacs.Paper.Eleven.upper G b.plan.R j*hiFactor b.plan.R j from rfl]
    unfold SelfOrg.lag
    push_cast; ring
  have kk : ((k:ℝ)+1)*Moved.Gacs.Paper.Eleven.upper G b.plan.R j ≤ (SelfOrg.lag b.plan j:ℝ)*Moved.Gacs.Paper.Eleven.upper G b.plan.R j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) u0.le
  have kp : 0 ≤ (k:ℝ)*Moved.Gacs.Paper.Eleven.upper G b.plan.R j := by positivity
  rw [lagTime] at kk
  have obs : (Carried.Gacs.Paper.SelfOrg.observe G b.plan j t:ℝ) ≤ t := by
    exact_mod_cast Nat.sub_le _ _
  set U := (Moved.Gacs.Paper.Eleven.upper G b.plan.R (j+1):ℝ) with hU
  set V := (Moved.Gacs.Paper.Eleven.upper G b.plan.R j:ℝ) with hV
  have time : (Carried.Gacs.Paper.SelfOrg.tile G b.plan j (SelfOrg.smallLeft b.plan j x)
      (Carried.Gacs.Paper.SelfOrg.observe G b.plan j t+6*Moved.Gacs.Paper.Eleven.upper G b.plan.R (j+1)) (i,k)).2 =
      -((Carried.Gacs.Paper.SelfOrg.observe G b.plan j t:ℝ)+6*U)+k*V := by
    unfold Carried.Gacs.Paper.SelfOrg.tile; push_cast; rfl
  refine ⟨j,_,late_hit j h (.inr ?_),?_,?_⟩
  · rw [time]
    rw [n1] at o1
    have : (stay:ℝ)*U = 170*U := by rw [n2]
    have pU : 0 ≤ (Twelve.span₀:ℝ)*U := by positivity
    linarith
  · change |SelfOrg.smallLeft b.plan j x+i*(B b.plan.R j:ℤ)-x| ≤ _
    have w1 : (i:ℤ)*B b.plan.R j ≤ ((2*girth+1)*Q b.plan.R j:ℕ)*(B b.plan.R j:ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (Nat.cast_nonneg _)
    have w2 : (((2*girth+1)*Q b.plan.R j:ℕ):ℤ)*(B b.plan.R j:ℤ) = (2*girth+1)*B b.plan.R (j+1) := by
      rw [B]; push_cast; ring
    have w3 : (0:ℤ) ≤ (i:ℤ)*B b.plan.R j := by positivity
    have w4 : 100000*(B b.plan.R (j+1):ℤ) ≤ reach b.plan j := by
      unfold reach
      push_cast
      have : (0:ℤ) ≤ (wide b.plan j:ℤ)*B b.plan.R (j+1) := by positivity
      have : (0:ℤ) ≤ (b.plan.R:ℤ)^((j+1)*(j+6)) := by positivity
      linarith
    have w5 : (0:ℤ) ≤ (B b.plan.R (j+1):ℤ) := Nat.cast_nonneg _
    rw [w2] at w1
    unfold SelfOrg.smallLeft
    norm_num [girth] at w1 ⊢
    rw [abs_le]
    constructor <;> linarith
  · rw [time]
    have w4 : 100000*U ≤ (reach b.plan j:ℝ)*G.up := by
      unfold reach
      push_cast
      push_cast at sc
      have : (0:ℝ) ≤ 100000*((wide b.plan j:ℝ)+1)*B b.plan.R (j+1)*G.up := by positivity
      linarith
    have : (Twelve.span₀:ℝ)*U ≤ 100*U := mul_le_mul_of_nonneg_right n3 (by linarith)
    rw [n2] at kk o2
    rw [abs_le]
    constructor <;> linarith

/-- The terminal strip fails only next to damage. The window is cut to the time which has passed. -/
theorem fade (paid : funded b.plan) (g : Cr G b.plan n t) (k : Carried.Gacs.Paper.SelfOrg.lasts G u w m.msg n)
    (up : w ∈ Carried.Gacs.Paper.SelfOrg.Y G m u n x) (no : w ∉ Carried.Gacs.Paper.SelfOrg.F G m u x t n) :
    Struck G b w x t := by
  by_contra none
  apply no
  intro y a
  obtain ⟨d1,d2⟩ := Carried.Gacs.Paper.SelfOrg.dates G b.plan n g
  have s := Moved.Gacs.Paper.Eleven.scales_pos G b.plan.large n
  set O := Carried.Gacs.Paper.SelfOrg.observe G b.plan n t with hO
  set A := Carried.Gacs.Paper.SelfOrg.start G b.plan n with hA
  set V := Moved.Gacs.Paper.Eleven.upper G b.plan.R n with hV
  set h := (O-A+V-1)/V with hh
  have h1 : O ≤ A+h*V := by
    have e1 := Nat.div_add_mod (O-A+V-1) V
    have e2 := Nat.mod_lt (O-A+V-1) s.2.2
    rw [← hh,mul_comm] at e1
    have := s.2.2
    omega
  have h2 : h*V ≤ O-A+V-1 := Nat.div_mul_le_self _ _
  have uu : Moved.Gacs.Paper.Eleven.upper G b.plan.R (n+1) = V*hiFactor b.plan.R n := rfl
  have h3 : h ≤ (C₂+stay)*hiFactor b.plan.R n := by
    refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul s.2.2).mpr ?_)
    have : (C₂+stay)*Moved.Gacs.Paper.Eleven.upper G b.plan.R (n+1) = (C₂+stay)*hiFactor b.plan.R n*V := by rw [uu]; ring
    rw [this] at d2
    rw [Nat.succ_mul]
    have := s.2.2
    omega
  have dated : n = 0 ∨ V ≤ A := by
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      right
      have : Carried.Gacs.Paper.SelfOrg.start G b.plan (n+1) = C₂*Carried.Gacs.Paper.SelfOrg.rise G b.plan (n+1) := rfl
      rw [hA,this,Carried.Gacs.Paper.SelfOrg.rise_succ]
      norm_num [C₂,Twelve.span₀]
      omega
  have fit {z : ℤ} (q : |z-y| ≤ SelfOrg.reach b.plan n h) : |z-x| ≤ (wide b.plan n:ℤ)*B b.plan.R n := by
    refine SelfOrg.top_fit n b.plan a (q.trans ?_)
    unfold SelfOrg.reach
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : (h:ℤ) ≤ ((C₂+stay)*hiFactor b.plan.R n:ℕ) := by exact_mod_cast h3
    linarith
  refine k y A O h dated d1 h1 ?_ (fun z q => up z (fit q))
  -- a mark in the window would be struck
  intro z q r hr1 hr2 bad
  apply none
  have q := fit (z := z) (by omega)
  obtain ⟨n1,n2,n3,n4⟩ := numbers
  have hr1 : (r:ℝ) ≤ O+3*V := by exact_mod_cast hr1
  have hr2 : (O:ℝ)+3*V < r+(h+Twelve.span₀+11)*V := by exact_mod_cast hr2
  have h2 : (h:ℝ)*V ≤ O-A+V := by
    have : h*V+A ≤ O+V := by omega
    have : (h:ℝ)*V+A ≤ O+V := by exact_mod_cast this
    linarith
  have v1 : (1:ℝ) ≤ V := by exact_mod_cast s.2.2
  have sc := up_scale (G := G) b.plan paid n
  have dbl := up_next (G := G) b.plan n
  set U := (Moved.Gacs.Paper.Eleven.upper G b.plan.R (n+1):ℝ) with hU
  have OA : (O:ℝ) ≤ A+(C₂+stay)*U := by rw [hU]; exact_mod_cast d2
  have Ot : (O:ℝ) ≤ t := by exact_mod_cast Nat.sub_le _ _
  have tO : (t:ℝ) ≤ O+340*V := by
    have r := Nat.mul_le_mul_left stay (Carried.Gacs.Paper.SelfOrg.rise_bounds G b.plan n).2
    have : t ≤ O+340*V := by
      rw [hO]; unfold Carried.Gacs.Paper.SelfOrg.observe
      norm_num [stay] at r ⊢
      omega
    exact_mod_cast this
  have sV : (Twelve.span₀:ℝ)*V ≤ 100*V := mul_le_mul_of_nonneg_right n3 (by linarith)
  have sU : (Twelve.span₀:ℝ)*U ≤ 100*U := mul_le_mul_of_nonneg_right n3 (by linarith)
  have sV0 : 0 ≤ (Twelve.span₀:ℝ)*V := by positivity
  refine ⟨n,Ten.point z r,late_hit n ⟨Ten.point z r,⟨⟨le_rfl,?_⟩,le_rfl,?_⟩,bad⟩ ?_,?_,?_⟩
  · exact lt_add_of_pos_right _ (by exact_mod_cast (Moved.Gacs.Paper.Eleven.size G b.plan.large n).space)
  · exact lt_add_of_pos_right _ (Moved.Gacs.Paper.Eleven.size G b.plan.large n).period
  · rcases Nat.eq_zero_or_pos n with e|e
    · exact .inl e
    right
    have big : (C₂:ℝ)*V ≤ A := by
      obtain ⟨n,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
      have : Carried.Gacs.Paper.SelfOrg.start G b.plan (n+1) = C₂*Carried.Gacs.Paper.SelfOrg.rise G b.plan (n+1) := rfl
      have : C₂*V ≤ A := by
        rw [hA,this,Carried.Gacs.Paper.SelfOrg.rise_succ]
        exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      exact_mod_cast this
    rw [n1] at big
    change -(r:ℝ)+(V:ℝ) ≤ -(1+10*(V:ℝ))
    linarith
  · change |z-x| ≤ _
    refine q.trans ?_
    have w5 : (B b.plan.R n:ℤ) ≤ B b.plan.R (n+1) := by
      have : B b.plan.R n ≤ B b.plan.R (n+1) := Nat.le_mul_of_pos_right _ (by have := (base_factors b.plan.large n).1; have := b.plan.large; omega)
      exact_mod_cast this
    have w6 : (wide b.plan n:ℤ)*B b.plan.R n ≤ (wide b.plan n:ℤ)*B b.plan.R (n+1) := mul_le_mul_of_nonneg_left w5 (Nat.cast_nonneg _)
    unfold reach
    push_cast
    have : (0:ℤ) ≤ (wide b.plan n:ℤ)*B b.plan.R (n+1) := by positivity
    have : (0:ℤ) ≤ (b.plan.R:ℤ)^((n+1)*(n+6)) := by positivity
    have : (0:ℤ) ≤ B b.plan.R (n+1) := Nat.cast_nonneg _
    linarith
  · change |-(-(r:ℝ))-(t:ℝ)| ≤ _
    have w4 : 100000*U ≤ (reach b.plan n:ℝ)*G.up := by
      unfold reach
      push_cast
      push_cast at sc
      have : (0:ℝ) ≤ 100000*((wide b.plan n:ℝ)+1)*B b.plan.R (n+1)*G.up := by positivity
      linarith
    rw [n1,n2] at OA
    rw [neg_neg,abs_le]
    constructor <;> linarith

/-- **A wrong letter with a blue terminal strip is struck.** -/
theorem struck (paid : funded b.plan) (g : Cr G b.plan n t) (k : Carried.Gacs.Paper.SelfOrg.ColorLaws G u w)
    (up : w ∈ Carried.Gacs.Paper.SelfOrg.Y G m u n x) (bad : w ∈ Moved.Gacs.Paper.SelfOrg.wrong G b m.msg x t) :
    Struck G b w x t := by
  by_contra none
  have top : w ∈ Carried.Gacs.Paper.SelfOrg.F G m u x t n := by
    by_contra no
    exact none (fade m u paid g (k n m.msg).1 up no)
  have all : ∀ i ≤ n, w ∈ Carried.Gacs.Paper.SelfOrg.F G m u x t (n-i) := by
    intro i
    induction i with
    | zero => intro _; exact top
    | succ i ih =>
      intro l
      by_contra no
      have e : n-i = n-(i+1)+1 := by omega
      exact none (fall m u paid g (j := n-(i+1)) (by omega) (k _ m.msg).2 (e ▸ ih (by omega)) no)
  have z := all n le_rfl
  rw [Nat.sub_self] at z
  have h := Carried.Gacs.Paper.SelfOrg.read_at G m u ⟨bad,z⟩
  refine none ⟨0,_,late_hit 0 h (.inl rfl),?_,?_⟩
  · simp [Ten.point]
  · simp only [Ten.point,neg_neg,sub_self,abs_zero,NNReal.coe_natCast]; positivity

end
end Strong32
#print axioms Strong32.struck
