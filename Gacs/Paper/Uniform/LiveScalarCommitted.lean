module

public import Gacs.Paper.Uniform.LiveScalarCompute

/-! §19.7. Transport each completed candidate to the common local vote read, and the single random strip to first Process. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Scalar
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n k j r : ℕ} {y : Wave.Triple s}

open Pulse Pulse.BusRun

variable {root : Turn.seat s.next x = 0}
    (h : Colonies v d) (reads : TwoReads v d root y) (codec : p.codec = Syntax.program)
include h reads codec

theorem stable (a : Wave.inside s.next i) (b : k < Slot.boxes) (hide : sharedSlot k = false)
    (u : ∀ j, n ≤ Wave.count s.next i j →
      spare ((visitAt p s i).compute (clock s.next (Wave.count s.next i j))) k)
    (mn : s.next.compute ≤ n) (lo : date s.next i n ≤ t) (hi : t ≤ entry s.next i) :
    (d.memo v x t i).narrow k = (d.memo v x (date s.next i n) i).narrow k := by
  have room := Wave.arrival s.next a
  induction t,lo using Nat.le_induction with
  | base => rfl
  | succ t lo ih =>
    have c := (h.sound t (by omega) (Wave.paidSince lo mn)).clock
    have late : n ≤ Wave.count s.next i t := by unfold Wave.count;unfold date at lo;omega
    have early : Wave.count s.next i t < s.next.process := by
      rw [entry_date] at hi
      unfold Wave.count; unfold date at hi;omega
    let Z := (d.site v x t i).blur
    have z := stages s.next
    have here : (current Z).head.member = true := decide_eq_true (Seed.member c _ _)
    have ag : (current Z).head.age = Wave.count s.next i t :=
      (Seed.located c root a).2.trans (Nat.mod_eq_of_lt (by omega))
    have young : (current Z).head.age < s.next.process := by rw [ag];exact early
    refine (saved c reads.cost codec b hide ?_ (by rw [ag]; exact mn.trans late) (fun w => Nat.lt_irrefl _
      ((le_trans (Nat.le_add_right _ _) w.1).trans_lt young))).trans (ih (by omega))
    have vi : Access.visit p Z = visitAt p s i := by
      have l : (current Z).head.addr = i := (Seed.located c root a).1
      rw [Access.visit,l];rfl
    change spare (Access.job p Z) k
    rw [Access.job,vi,Visit.issue,ag]
    erw [ite_eq_right (not_and_of_not_left _ early.not_ge),ite_eq_left here]
    exact u t late

variable (md : p.mode = .guarded) (setup : p.setup = 305)
    (cap : Slot.boxes ≤ mailCount s) (ok : Height.Scale s.plan r)
include md setup cap ok

theorem voted (l : Fin 3) (good : Desk.Wave.Inputs (d.trace v y root) l) (j : Draw.Strip s) :
    bankAt v d x j.val (entry s.next j.val-1) l = deterministic v y j := by
  have a := Proc.room reads.cost j
  have lim : halt s.next l + 2*s.next.Q ≤ s.next.process := by
    rw [halt,length _ setup]
    exact (time s.next l (Draw.funded reads.cost)).2
  have endAt : date s.next j.val (halt s.next l) ≤ entry s.next j.val-1 := by
    rw [entry_date];have := (stages s.next).1;unfold date;omega
  refine (stable h reads codec a (k:=dest l) (by unfold Slot.boxes;have := digit l;omega)
     (by fin_cases l <;> decide) ?_ (by unfold halt; have := (time s.next l (Draw.funded reads.cost)).1; omega) endAt (Nat.sub_le _ _)).trans (resultEnd h reads md setup cap ok codec l good j)
  intro u g
  rw [halt,length _ setup] at g
  exact safeCompute _ l a ok _ g

theorem sample (j : Draw.Strip s) :
    (d.memo v x (entry s.next j.val) j.val).narrow randOut =
      if j.val = Desk.stem Access.fixed s.next then Draw.coin p d x else false := by
  have a := Proc.room reads.cost j
  have e := Draw.funded reads.cost
  have lim := (Draw.tailRoom e).trans (Wave.room _ 2).1
  have endAt : date s.next j.val (Draw.endAge p s.next) ≤ entry s.next j.val := by
    rw [entry_date];unfold date;omega
  refine (stable h reads codec a (k:=randOut) (by decide) (by decide)
     ?_ (by unfold Draw.endAge Draw.beginAge Draw.pulse Wave.origin; omega) endAt le_rfl).trans (randEnd h reads md setup cap ok codec (Int.ofNat_lt.mp a.2))
  intro u g
  apply quietZero
  have z := Draw.remaining e ((Nat.le_add_right _ _).trans g)
  exact z.trans (ite_eq_right g.not_gt)


end
end Gacs.Paper.Uniform.Live.Parity.Scalar
