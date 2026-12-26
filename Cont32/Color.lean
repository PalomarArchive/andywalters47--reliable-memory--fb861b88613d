module

public import Cont32.Carry

/-! The color layer on the physical row: a start is blue, a clean blue site shows the
right letter, and the first coin is one of the ground's coins. -/

@[expose] public section

#carry Gacs.Paper.SelfOrg.compEvent

/-- The guard on the output is forgotten. The proof of the original is for the unit period. -/
theorem Moved.Gacs.Paper.SelfOrg.physical_coin (G : Cont32.Ground) {b : _root_.Gacs.Paper.SelfOrg.Bottom}
    (u : _root_.Gacs.Paper.SelfOrg.Orbit b) {c : ℝ} (m : Moved.Gacs.Paper.SelfOrg.Trial G b c)
    (j : Bool) (x : ℤ) (a : _root_.Gacs.Paper.Time) {w : Moved.Gacs.Paper.SelfOrg.Sample G b}
    (h : w ∈ Carried.Gacs.Paper.SelfOrg.compEvent G u m 0 (.rand j) x a) :
    Moved.Gacs.Paper.Ten.broken G b.tr w x a (.rand j) := by
  obtain ⟨_,clean,r,s,k,_,v⟩ := h
  exact ⟨clean,r,s,k,v⟩

#carry Gacs.Paper.SelfOrg.whole Gacs.Paper.SelfOrg.compEvent Gacs.Paper.SelfOrg.randomPaid Gacs.Paper.SelfOrg.StepClean
  Gacs.Paper.SelfOrg.carry_scars Gacs.Paper.Lift21.atSite Gacs.Paper.Lift21.small_bias Gacs.Paper.SelfOrg.Cutoff
  Gacs.Paper.SelfOrg.rise_bounds Gacs.Paper.SelfOrg.below Gacs.Paper.SelfOrg.scars

namespace Moved.Gacs.Paper.SelfOrg
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.Eleven
open _root_.Gacs.Paper.SelfOrg hiding see blue whole Image Trial Sample starts wrong scars hist rob below reliable propagate future compEvent price randomPaid StepClean carry_scars physical_coin rise rise_bounds Cutoff ground deterministic first_random time_bound initial_blue bottom_read
open Carried.Gacs.Paper.SelfOrg
open _root_.Gacs.Strong (Word read line)
open scoped Classical ENNReal
noncomputable section
variable (G : Ground) {b : Bottom} {c : ℝ}

theorem mark_start {w : Sample G b} {a : Word (b.q+1)} (h : w 0 = fun _ => G.init a) (x : ℤ) :
    Ten.mark G b.tr w x 0 = (a,false) := by
  refine Prod.ext ?_ (G.early b.tr w x 0 (by exact_mod_cast G.pos.trans_le G.ordered))
  change (G.mark b.tr w x 0).1 = a
  rw [G.shows,Nat.floor_zero,h,G.back]

theorem see_zero (u : Image G b) (w : Sample G b) (x : ℤ) (t : Time) : see G u 0 w x t =
    if (Ten.mark G b.tr w x t).2 then none else
      some ⟨read b.color (Ten.mark G b.tr w x t).1,u.col (Ten.mark G b.tr w x t).1⟩ := rfl

theorem initial_blue (u : Image G b) {w : Sample G b} {s : Word 1} (h : w 0 = fun _ => G.init (b.init s))
    (a : ℤ) : whole G u w s 0 0 a := by
  let z := Paint.mk s false
  have m (x : ℤ) : see G u 0 w x 0 = some z := by
    simp [see_zero,mark_start G h,b.initial,Image.asleep G u _ (b.sleeps s),z]
  have p : (0:Time) < (Eleven.upper G b.plan.R 0 : Time) := by
    exact_mod_cast (Eleven.scales_pos G b.plan.large 0).2.2
  intro y _ _
  refine ⟨⟨⟨y,z,by simp [B],m y⟩,⟨y,0,z,by simp [across,B],?_,m y⟩,?_⟩,?_⟩
  · refine ⟨le_rfl,?_⟩
    rw [zero_add]
    exact mul_pos (by norm_num [Twelve.span₀]) p
  · intro x t d _ i e
    have r := le_antisymm i.1 (show 0 ≤ t from zero_le)
    rw [r,m,Option.some.injEq] at e
    subst d
    rfl
  intro x d _ e
  rw [m,Option.some.injEq] at e
  subst d
  rfl

/-- A blue bottom site without a flag represents exactly the requested letter. -/
theorem bottom_read (u : Image G b) {w : Sample G b} {s : Word 1} {t : ℕ} {x : ℤ}
    (h : blue G u w s 0 t x) (z : _root_.Gacs.Paper.Ten.point x t ∉ scars G b 0 w) :
    read b.color (G.out (w t x)) = s := by
  have a : (Ten.mark G b.tr w x t).2 ≠ true :=
    (_root_.Gacs.Paper.Ten.damage_iff (_root_.Gacs.Paper.Ten.base b.q).bad (Ten.mark G b.tr w) x t).not.mp z
  let j := (Ten.mark G b.tr w x t).1
  let k := Paint.mk (read b.color j) (u.col j)
  have g : see G u 0 w x t = some k := by rw [see_zero]; simp only [a]; rfl
  have p : (0:Time) < (Eleven.upper G b.plan.R 0 : Time) := by
    exact_mod_cast (Eleven.scales_pos G b.plan.large 0).2.2
  have p : read b.color j = s := h.2.2 x t k (by simp [across,B])
    ⟨le_rfl,lt_add_of_pos_right _ (mul_pos (by norm_num [Twelve.span₀]) p)⟩ g
  have e : j = G.out (w t x) := by
    change (G.mark b.tr w x t).1 = _
    rw [G.shows,Nat.floor_natCast]
  rwa [e] at p

variable (u : Orbit b) (m : Trial G b c)

/-- On a path with the prescribed start every deterministic check holds at the bottom. -/
theorem ground {w : Sample G b} (s : w ∈ starts G m) : reliable G u m 0 w := by
  refine ⟨⟨Ten.regular G b.tr w,rfl⟩,?_⟩
  intro x a i e k l
  apply Ten.prohibited G (x := x) (a := a) (w := w) b.marked s e
  change w ∈ {q | Ten.broken G b.tr q x a i}
  rw [← Eleven.firstEvent G b.latent b.fit b.marked b.plan m.pos (below G m)]
  exact ⟨k,l⟩

theorem deterministic (h : StepClean G u m) {w : Sample G b} (e : w ∈ starts G m) (n : ℕ) :
    reliable G u m n w := by
  induction n with
  | zero => exact ground G u m e
  | succ n ih =>
    obtain ⟨p,a⟩ := h n w e ih
    exact ⟨⟨a.regular,carry_scars G u ih.1 p⟩,robust_checks _ _ a⟩

/-- The first random test is one coin of the ground. -/
theorem first_coin (j : Bool) (x : ℤ) (a : Time) :
    Cont32.tossed m.matrix {z | z.1 = x ∧ a < z.2 ∧ z.2 ≤ a+3*G.up} (ENNReal.ofReal (1/2+m.η)) (ENNReal.ofReal (1/2+m.η))
      (compEvent G u m 0 (.rand j) x a) := by
  refine (G.coin (Trial.near G m) m.pos.le b.marked (b.init m.msg) j x a).widen Set.Subset.rfl fun w h => ?_
  exact ⟨h.1,physical_coin G u m j x a h⟩

theorem coin_place (x : ℤ) (a : Time) : {z : ℤ × Time | z.1 = x ∧ a < z.2 ∧ z.2 ≤ a+3*G.up} ⊆
    _root_.Gacs.Paper.Seven.region (future G b.plan 0 x a) := by
  rintro ⟨y,t⟩ ⟨rfl,l,r⟩
  exact ⟨_root_.Gacs.Paper.Ten.center_in Nat.one_pos y false,l,r⟩

theorem first_random : randomPaid G u m 0 := by
  intro j x a
  refine _root_.Gacs.Paper.Seven.monotone (first_coin G u m j x a).covers (coin_place G x a) Set.Subset.rfl
    (ENNReal.ofReal_le_ofReal ?_)
  simp [bias]

/-- An observation time in units of the physical dwell period. -/
theorem time_bound (f : Layout) (n : ℕ) {t : ℕ} (a : funded f) (b : 2*(C₂+stay) ≤ f.R) (h : Cutoff G f n t) :
    t ≤ G.up * f.R ^ ((n+1)*(n+6)+1) := by
  have m := (rise_bounds G f (n+1)).2.trans (Nat.mul_le_mul_left _ (Eleven.upper_period G f (n+1) a))
  calc
    t ≤ (C₂+stay) * (2 * (G.up * f.R ^ ((n+1)*(n+6)))) := h.after.trans (Nat.mul_le_mul_left _ m)
    _ = 2*(C₂+stay) * (G.up * f.R ^ ((n+1)*(n+6))) := by ring
    _ ≤ f.R * (G.up * f.R ^ ((n+1)*(n+6))) := Nat.mul_le_mul_right _ b
    _ = _ := by ring

end
end Moved.Gacs.Paper.SelfOrg

namespace Moved.Gacs.Paper.Lift21
open MeasureTheory Cont32 _root_.Gacs.Paper _root_.Gacs.Paper.SelfOrg _root_.Gacs.Paper.Eleven _root_.Gacs.Paper.Lift21
open Carried.Gacs.Paper.SelfOrg Carried.Gacs.Paper.Lift21
open scoped Classical ENNReal
noncomputable section
variable (G : Ground) {b : Bottom} {c : ℝ} (m : SelfOrg.Trial G b c) (u : Orbit b) (j : Bool) (x : ℤ) (a : Time)

theorem bottom_lane (h : Ready b.plan) :
    Seven.tossed G m.matrix (atSite G b.plan 0 x a) ticket _root_.Gacs.Paper.Lift21.coin (compEvent G u m 0 (.rand j) x a) := by
  refine ((SelfOrg.first_coin G u m j x a).widen (fun z h => And.intro (SelfOrg.coin_place G x a h) h.1) Set.Subset.rfl).raise
    (G.exact (SelfOrg.Trial.near G m)) (ENNReal.ofReal_le_ofReal ?_) _
  have z := Carried.Gacs.Paper.Lift21.small_bias G m h 0
  simp only [bias,Finset.range_zero,Finset.sum_empty,add_zero] at z
  linarith

end
end Moved.Gacs.Paper.Lift21
