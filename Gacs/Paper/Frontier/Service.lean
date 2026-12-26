module

public import Gacs.Paper.Frontier.Letters

/-! Transfer §14.22 and the full §15 protocol to the actual path of the §21 witness. No rule tables are assumed here. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- Removing an adjacency bit cannot invalidate a request on
an already exposed side, since a sibling needs that bit.
Needed for allowed inputs at the unit-spaced base. -/
theorem wish {s : Level} {X Y : Type} {i k : Ten.Input X} (l : Ten.Alphabet X Y)
    (f : X → Fourteen.Repair s) {b : Bool}
    (e : k.center = i.center) (z : k.side = i.side)
    (a : ∀ j, i.adjacent j = true → (f i.center).color = (f (i.side j)).color → k.adjacent j = true)
    (g : Seventeen.memberWish (mapInput f (Fourteen.ports l k)) b) :
    Seventeen.memberWish (mapInput f (Fourteen.ports l i)) b := by
  have w : (mapInput f (Fourteen.ports l k)).center =
      (mapInput f (Fourteen.ports l i)).center := congrArg f e
  have q : (mapInput f (Fourteen.ports l k)).side b =
      (mapInput f (Fourteen.ports l i)).side b := by simp only [mapInput,Fourteen.ports,z]
  have m : (Fourteen.ports l i).adjacent b = true →
      (f i.center).color = (f ((Fourteen.ports l i).side b)).color → (Fourteen.ports l k).adjacent b = true := by
    simp only [Fourteen.ports,e,z]
    split
    · rename_i h
      intro u c
      rw [ite_eq_left h.2] at c
      exact a b u c
    exact fun u _ => u
  rcases g with ⟨⟨c,r,t⟩,v⟩
  unfold Fourteen.repairCells at c r t
  simp only [Thirteen.paired,Fourteen.basis,Fourteen.repairActors,w,q] at c r t v
  exact ⟨⟨c,fun p => r ⟨m p.1 p.2.2.2.2.1,p.2⟩,t⟩,v⟩

theorem heal : Gap15.HealCalls j.fields j.sleeper where
  read w x v b q k h := (j.physical w x v q).heal k b h
  write i v b g m u := by
    obtain ⟨k,c,y,a,_,h⟩ := j.normalize i v g
    exact wish j.M.L j.fields.repair c y a (h.wish m b u)

/-- One protocol for the very same history as the target. -/
def protocol (q : Gap15.funded j.s) : Gap15.Protocol j.fields where
  table := j.table q
  kill := j.mortality
  wait := j.sleeper
  heal := j.heal
  signal v := (j.cell v).2.raise
  renew := j.memberUpdates
  ratio := by
    change j.s.high ≤ 2*j.s.low
    have a := (limits j.s).2.2.2.2
    simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat] at a ⊢
    linarith [(j.s.low).coe_nonneg]

theorem raw {i : Ten.Input j.L.S} {z : j.L.S}
    (h : Control.Follows (j.take (Fourteen.ports j.M.L i)) (j.cell z).2) :
    Control.Follows (Fourteen.ports (Control.alphabet j.s) (j.take i)) (j.cell z).2 :=
  Eq.mpr (congrArg (fun y => Control.Follows y (j.cell z).2) (p.ports j.n i)) h

/-- The deferred clearing delay is the controller's own
stored counter. This proves its update, not its global cost. -/
def clearClock : Gap15.ClearClock j.fields Control.releaseDelay where
  wait v := (j.cell v).2.release
  birth := by
    intro i z g m u
    obtain ⟨_,_,a⟩ := j.side (x := i.center) (y := z) ⟨_,rfl,g⟩
    exact a.loaded m u
  update := by
    intro i z g m u
    obtain ⟨k,c,_,_,real,h⟩ := j.normalize i z g
    refine ⟨k,c,real,?_⟩
    have o := j.raw (i := k) (z := z) h
    have e : (j.cell k.center).2.kind.live := by rw [c]; exact m
    have a := Control.raw_service o e u
    change Gap15.clearStep (j.fields.input k) (j.fields.delay i.center)
      (j.cell i.center).2.release = _
    change Gap15.clearStep (j.fields.input k) (j.fields.delay k.center)
      (j.cell k.center).2.release = _ at a
    rw [c] at a
    exact a

theorem writes : j.fields.writes := by
  intro i z q real l m u
  refine ⟨j.clearClock.active _ _ q real l m (.inl u),?_⟩
  obtain ⟨k,_,_,_,same,h⟩ := j.normalize i z q
  rw [same real] at h
  exact fun t => Control.raw_decay (j.raw (i := i) (z := z) h) t m u

end Stage

end
end Gacs.Paper.Frontier
