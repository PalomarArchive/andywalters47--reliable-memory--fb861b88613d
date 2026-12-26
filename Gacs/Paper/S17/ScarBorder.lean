module

public import Gacs.Paper.S17.ScarEntry
public import Gacs.Paper.S17.Rims
public import Gacs.Paper.S17.FreshLoad

/-! §17.2(1). An exterior ancestor is necessarily the actual meeting point at one of the two surviving shoulders. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen
variable {l h : ℤ} {u : Time}

/-- Half-open spatial interval [l,h). Each occupied exterior base
can be paid for entirely up to the latest incoming trace. -/
def pins (A : Scene s S D) (l h : ℤ) (u b : Time) :=
  ∀ y, y = l-A.M.B ∨ y = h → ∀ v ∈ Set.Ioc u b, member A y v

/-- Pointwise separation fixes the outside read exactly, even
when the witness was the pre-switch neighbor of a broken link. -/
theorem pins.identify (live : pins A l h u b) (g : Ground A)
    {z w : Event} (before : u < z.t) (last : z.t ≤ b)
    (ext : z.x ∉ Set.Ico l h) (inside : w.x ∈ Set.Ico l h)
    (step : link A z w) :
    z.x = l-A.M.B ∨ z.x = h := by
  obtain ⟨v,late,early,source⟩ := entering_live step
    (fun eq => ext (eq.symm ▸ inside)) before
  have real := (g.letters _ source).1
  have clear (y : ℤ) (pos : y = l-A.M.B ∨ y = h) :=
    (g.letters (A.h y v) (by
      have d : (A.F (A.h y v)).kind = .member := live y pos v ⟨late,early.trans last⟩
      rw [d]; trivial)).1
  have p := g.regular.legal v z.x _ real (clear (l-A.M.B) (Or.inl rfl))
  have q := g.regular.legal v _ z.x (clear (l-A.M.B) (Or.inl rfl)) real
  have c := g.regular.legal v z.x _ real (clear h (Or.inr rfl))
  have d := g.regular.legal v _ z.x (clear h (Or.inr rfl)) real
  have dist := abs_le.mp (Fifteen.displacement A _ _ step).2
  rw [Set.mem_Ico] at ext inside
  omega

/-- Between maintained shoulders, every post-Purge member,
or live letter within 6463 calls of Finish, is a successor of
an actual shoulder. In particular it has exactly the same grid. -/
theorem Scan.inherits (B : Scan f (Set.Ico l h) a b) (p : Purging A)
    (start : u < a) (live : pins A l h u t)
    (early : a+5632*A.M.P.upper ≤ t) (last : t ≤ b)
    (site : x ∈ Set.Ico l h) (v : durable (atCell A ⟨x,t⟩) 6463)
    (occ : (atCell A ⟨x,t⟩).kind.live) :
    ∃ y : Event, (y.x = l-A.M.B ∨ y.x = h) ∧ y.t ∈ Set.Icc a t ∧
      member A y.x y.t ∧ reachesPoint A y ⟨x,t⟩ ∧ (A.M.B:ℤ) ∣ x-y.x := by
  obtain ⟨r,ext,late,_,c⟩ := B.source p early last v occ
  obtain ⟨z,w,order,outside,inside,step,tail⟩ := last_crossing c ext site
  have date := late.trans order
  have prior := start.trans_le date
  have path := (show reachesPoint A z w from ⟨_,.step step (.nil _)⟩).then_step tail
  have endTime : z.t ≤ t := Fifteen.ordered A (Classical.choose_spec path)
  have loc := live.identify B.ground prior endTime outside inside step
  exact ⟨z,loc,⟨date,endTime⟩,live z.x loc z.t ⟨prior,endTime⟩,path,trace_mod path⟩

end
end Gacs.Paper.Seventeen
