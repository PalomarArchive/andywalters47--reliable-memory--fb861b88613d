module

public import Inlet23.Consumer
public import Inlet23.Fjord

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Inlet
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}

open Spine.Passage.Chain
variable {T : Time}

open Stage.Doom Spine Spine.Passage
variable {r : Soundings.Row j e}

/-- A single grid maximum gives both the lower and upper dates. The fallback
at the left endpoint also retains its upper bound. -/
theorem stockDate (dt : d ≤ t) :
    ∃ q n, n < j.s.Q ∧ d ≤ q ∧ q ≤ t ∧
      (q = d ∨ Twelve.colony (pitch j o n) (atCell j.A ⟨pitch j o n,q⟩).toHead = o ∧
        Mature (atCell j.A ⟨pitch j o n,q⟩) (15000000*j.s.Q)) ∧
      Spent (g:=g) j o (q+1) t := by
  let P (k : ℕ) := d ≤ (k:Time) ∧ ∃ y, Twelve.colony y (atCell j.A ⟨y,(k:Time)⟩).toHead = o ∧
    Mature (atCell j.A ⟨y,(k:Time)⟩) (15000000*j.s.Q)
  have last (q : Time) (first : d ≤ q)
      (max : ∀ k : ℕ, (k:Time) ≤ t → P k → (k:Time) ≤ q) : Spent (g:=g) j o (q+1) t := by
    intro v range y base old
    have eq : atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline y v)
    have later := lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))
    rw [eq] at base old
    exact later.not_ge (max _ ((Nat.floor_le zero_le).trans range.2)
      ⟨first.trans later.le,y,base,old⟩)
  by_cases some : ∃ k : ℕ, (k:Time) ≤ t ∧ P k
  · obtain ⟨k,kt,p⟩ := some
    let h := Nat.findGreatest P ⌊t⌋₊
    have found : P h := Nat.findGreatest_spec (P:=P) (Nat.le_floor kt) p
    obtain ⟨start,y,home,old⟩ := found
    obtain ⟨n,site,eq⟩ := Cradle.Splice.writer home
    have ht : (h:Time) ≤ t :=
      (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
    refine ⟨h,n,site,start,ht,Or.inr ?_,last _ start ?_⟩
    · change y = pitch j o n at eq
      rw [←eq]
      exact ⟨home,old⟩
    exact fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)
  exact ⟨d,0,by have := (stages j.s).1; omega,le_rfl,dt,Or.inl rfl,
    last _ le_rfl (fun k early hit => (some ⟨k,early,hit⟩).elim)⟩



/-- Bound post-strike stock at the sender. The owner is obtained at
the signal date independently of any history before the strike. -/
theorem stockAfter (r : Soundings.Row j e)
    (early : r.z+3000000000*j.s.high ≤ a) (stop : a ≤ r.T) :
    ∃ q n, n < j.s.Q ∧ r.z+3000000000*j.s.high ≤ q ∧ q ≤ r.z+1300*halfRead j.s ∧
      (q = r.z+3000000000*j.s.high ∨
       Twelve.colony (pitch j r.o n) (atCell j.A ⟨pitch j r.o n,q⟩).toHead = r.o ∧
       Mature (atCell j.A ⟨pitch j r.o n,q⟩) (15000000*j.s.Q)) ∧
      Spent (g:=g) j r.o (q+1) a := by
  obtain ⟨q,n,on,lo,hi,mark,spent⟩ := stockDate (j:=j) (o:=r.o) early
  refine ⟨q,n,on,lo,?_,mark,spent⟩
  have H := Span.wide j
  have pos := Damage.positive j.s
  rcases mark with eq|⟨base,old⟩
  · rify at eq H pos ⊢;linarith only [eq,H,pos]
  obtain ⟨X,b,owner⟩ := FirstInk.latest (g:=g) (j:=j) r.mem
  have before := r.owners X b owner
  apply le_of_not_ge
  intro later
  apply Home.noLate r.mem owner r.dry (by omega) _ _ (hi.trans stop) (hi.trans stop) base old
  · rify at later H pos before ⊢;linarith only [later,H,pos,before]
  rify at later H pos ⊢;linarith only [later,H,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Inlet
