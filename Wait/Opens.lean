module

public import Wait.Open

/-! CLAUDE_1, 22 December 2026. §17.5 → §20.2. A late strike on an intact row that was
not beside its cut always leaves a row that opens. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {a₀ b t u w v : Time} {i : ℕ}

/-- A linked stretch has a full row in each two half reads. -/
theorem linked_row (link : linkedDates j.r j.h oY w oV)
    (wt : w ≤ t) (tv : t ≤ oV) :
    ∃ E, E ≤ t ∧ t < E+2*halfRead j.s ∧ cohort j.r j.h oY E := by
  obtain ⟨z,_,zt,near,row⟩ := link t ⟨wt,tv⟩
  refine ⟨z,zt,near.trans_le (le_of_eq ?_),row.2.2⟩
  unfold Nineteen.lookback halfRead Level.high
  push_cast
  ring

theorem intact_opens (init : j.startBirth) {e : j.Pending} (d : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v)
    (n : e.NearCut w t b u)
    (a1 : leadIn j.s w+j.s.high ≤ a₀) (a2 : a₀+2*j.s.high ≤ b) (clear : Clear j e.y a₀ b)
    (away : ∀ i, Dusk.Bulk j.s i → 4002*j.s.Q ≤ Phase.phase j (pitch j e.y i) b) :
    ¬e.dim u := by
  have wide := Debit.broadWidth j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  have wt : w ≤ t := n.prefixRow.2.1.1
  have tb : t ≤ b := n.prefixRow.1
  have bu := n.jump
  have wu := wt.trans (tb.trans bu)
  have win := NearCut.window (j:=j) (Assembly.receiver.room g) n
  have size : windowEnd j.s u = u+3000000000000*halfRead j.s := by
    unfold windowEnd halfRead
    push_cast
    ring
  have long : u+6*halfRead j.s ≤ e.v := by
    refine le_trans ?_ ((le_self_add.trans win).trans n.time.le)
    rw [size]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have link := d.linked
  obtain ⟨E,El,Eh,last⟩ := linked_row link (wu.trans le_self_add) long
  have Ev : E ≤ e.v := El.trans long
  have dry : j.clearBand e.y u E := fun z m x l r => n.tail z m x l (r.trans (add_le_add_left Ev _))
  have f := Strip.soon init e band a1 a2 (fun z h => (clear z h).1)
    (fun z h k on => by have := (clear z h).2 k on; omega) bu n.close dry
    (fun z h => link z ⟨h.1,h.2.trans Ev⟩) wu Ev (by
      rify at Eh half pos ⊢; linarith only [Eh,half,pos]) last
  obtain ⟨N,rfl⟩ : ∃ N, N = ⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊ := ⟨_,rfl⟩
  have Nlo := Nat.le_ceil (u+60000000*j.s.high+25000000000*j.s.high)
  have Nhi := Nat.ceil_lt_add_one (a:=u+60000000*j.s.high+25000000000*j.s.high) zero_le
  have close := n.close
  have NE : ((⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time) ≤ E := by
    rify at Nhi Eh half unit pos ⊢; linarith only [Nhi,Eh,half,unit,pos]
  have both : Across j e.y e.a e.v (leadIn j.s w) a₀ b u (u+60000000*j.s.high) E
      ⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊ :=
    ⟨f,band,a1,a2,clear,bu.trans le_self_add,Nlo,by
      rify at Nhi close unit pos ⊢; linarith only [Nhi,close,unit,pos],NE,NE.trans Ev⟩
  obtain ⟨s,eq'⟩ := exists_add_of_le (show 4100000000*j.s.high ≤
      ((⌈u+60000000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time) from
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans Nlo))
  have eq := eq'.trans (add_comm _ _)
  clear eq'
  have still : Still j e.y u (u+60000000*j.s.high) E s (4001*j.s.Q) := by
    refine ⟨f,?_,?_,by omega,?_⟩
    · rify at eq Nlo pos ⊢; linarith only [eq,Nlo,pos]
    · intro i inside z h here
      have one := (both.same inside (s:=z) (by
        have := h.1
        rify at eq this pos ⊢; linarith only [eq,this,pos]) (by
        have := h.2
        rify at eq this pos ⊢; linarith only [eq,this,pos]) here).2
      have two := away i inside
      omega
    · rify at eq Nhi Eh half unit pos ⊢; linarith only [eq,Nhi,Eh,half,unit,pos]
  refine still.no_dim le_rfl ?_ ?_
  · rify at eq Nlo pos ⊢; linarith only [eq,Nlo,pos]
  · rw [size]
    rify at eq Nhi half unit pos ⊢; linarith only [eq,Nhi,half,unit,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.intact_opens
