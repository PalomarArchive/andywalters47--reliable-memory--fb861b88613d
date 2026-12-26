module

public import Lantern23.SealRead
public import Lantern23.CrossWave

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {h t V : Time} {i : ℕ} {k : Fin 3}
  {p : Slot r init} {q : Duet.Any.Record p.p k}
open HighSea.ReadEnd
/-- Only a single call is needed at each protected pitch. No control over
the values or even the existence of members outside this set. -/
def Persist (j : MachineStage g) (I : ℕ → Prop) (Good : Control.D j.s → Prop)
    (z : Control.Decision) :=
  ∀ i, I i → ∀ (l : Ten.Input (Control.S j.s)) d,
    Control.Follows l d → l.center.2.kind = .member → d.kind = .member →
    l.center.2.core.val.addr.val = (i:ℤ) →
    j.s.process ≤ l.center.2.core.val.age.val →
    l.center.2.core.val.age.val < j.s.U-1 →
    l.center.2.result = z →
    (l.center.2.core.val.age.val ≠ j.s.process → Good l.center.2) →
    (Control.growPhase j.s l.center.2.core.val.age.val →
      ∀ b m, next i m b → I m → Control.fieldPort l b → Good (l.side b).2) →
    Good d

def storedOn (j : MachineStage g) (o : ℤ) (I : ℕ → Prop) (Good : Control.D j.s → Prop)
    (c : Config ℤ j.L.S) :=
  ∀ i, I i → j.s.process < (j.A.F (c (Nineteen.place j.s o i))).age.val →
    Good (j.cell (c (Nineteen.place j.s o i))).2

theorem donorHigh {l : Ten.Input (Control.S j.s)} {b : Bool}
    (high : j.s.process ≤ l.center.2.core.val.age.val)
    (safe : l.center.2.core.val.age.val < j.s.U-1)
    (phase : Control.growPhase j.s l.center.2.core.val.age.val) (port : Control.fieldPort l b) :
    j.s.process < (l.side b).2.core.val.age.val := by
  have time : consistentTime l.center.2.core.val (l.side b).2.core.val :=
    (link_facts _ _ _ port.1.1.2).1
  unfold Control.growPhase Control.steady delta at phase
  unfold consistentTime common straddle cutPair layer at time
  rcases time with ((⟨_,_,_⟩|⟨_,_,_⟩)|(⟨_,_,_⟩|⟨_,_,_⟩)) <;> omega

theorem sheltered (band : HighSea.ReadEnd p h V)
    (agree : Voices p.s p.f.vote.arg q) (written : Shown p.s)
    {I : ℕ → Prop} {Good : Control.D j.s → Prop} (quiet : ∀ i, I i → clear p.p i)
    (one : Persist j I Good (Eval.marked (j.U.Tr p.f.vote.arg).1)) :
    ∀ i, I i → holds p Good i h V := by
  intro m hin v dv
  have ok (i : ℕ) (hi : I i) := lt_of_le_of_lt (Nat.le_add_right i _)
    (Nat.lt_of_succ_lt (quiet i hi).1.2)
  have ready := readThrough band agree written (quiet m hin)
  have paid : v ∈ Set.Icc q.a V := ⟨ready.1.trans dv.1,dv.2⟩
  have heat := ((band.window m (ok m hin)).2 v dv).2.1
  have last : j.s.process < heightAt j p.p.y m v := lt_of_le_of_lt (Nat.le_add_right _ _) heat
  suffices block : storedOn j p.p.y I Good (atTime j.h v) from block m hin last
  refine row_induction (g:=j.h) j.gridline _ ?_ paid
  intro w date old i yes high
  have base := (prepared agree.fit (quiet i yes)).1
  change j.s.process < Ballot.ageAt j (point j p.p.y i) w at high
  change Good (j.cell (j.h (point j p.p.y i) w)).2
  obtain ⟨u,atU,same|⟨call,above,result⟩⟩ :=
    (readThrough band agree written (quiet i yes)).2 w date high
  · rw [←same]
    unfold Ballot.ageAt at high
    rw [←same] at high
    exact old u atU i yes high
  have between : u ∈ Set.Icc q.a p.s.summit :=
    ⟨atU.1,atU.2.le.trans (date.2.trans band.summit)⟩
  have start := q.run.passage.strip.rows q.a ⟨le_rfl,q.within.2.1.le⟩
  have addr := Curtain.atPitch (Gap15.affordable (le_trans (by decide) (Assembly.receiver.room g)))
    base start (ok i yes) between
  have live := base.1.live u between
  have safe := base.2.1 u ⟨atU.1,atU.2.trans_le (date.2.trans band.summit)⟩
  refine one i yes (j.inputAt (point j p.p.y i) u) _ (j.physical _ _ _ call.called)
    live (base.1.live _ ⟨date.1,date.2.trans band.summit⟩) addr above safe result
    (fun neq => old u atU i yes (lt_of_le_of_ne above (Ne.symm neq))) ?_
  intro phase b n edge inside port
  have after := donorHigh (j:=j) above safe phase port
  have atN : Gap15.near j.A (Nineteen.place j.s p.p.y i) b = Nineteen.place j.s p.p.y n := by
    cases b
    · change n+1=i at edge
      subst i
      exact (j.pitch_next p.p.y n).2
    change i+1=n at edge
    subst n
    exact (j.pitch_next p.p.y i).1
  have there := (prepared agree.fit (quiet n inside)).1.1.live u between
  change member j.A (Nineteen.place j.s p.p.y n) u at there
  rw [←atN] at there
  have eq := (j.contact_at live there (base.1.tests u between)).2
  change (j.inputAt (point j p.p.y i) u).side b = j.cell (j.h (Gap15.near j.A (Nineteen.place j.s p.p.y i) b) u) at eq
  rw [atN] at eq
  rw [eq] at after ⊢
  exact old u atU n inside after

#print axioms sheltered
end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
