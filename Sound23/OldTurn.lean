module

public import Sound23.Jetty
public import Wait.Gone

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
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w w₀ d d₀ l s z E E₀ T A o' p q r : Time}
    {i k n m N M K : ℕ}


open Soundings
variable {e : j.New} {R : Soundings.Row j e} {init : j.startBirth}
    {slot : Soundings.Slot R init}

structure Turn (j : MachineStage g) (o : ℤ) (a w₀ z E₀ : Time) : Prop where
  near : a ≤ z+3*j.s.high
  entry : candidate j.r j.h o z
  anchor : Nineteen.anchor j.r j.h o z
  row : cohort j.r j.h o E₀
  why : (∃ p : ℕ, w₀+20000000000*j.s.high ≤ (p:Time) ∧ (p:Time) ≤ E₀ ∧ ¬fullHeat j o p ∧
          ∀ v, (p:Time) ≤ v → v ≤ E₀ → candidate j.r j.h o v → ¬patient j.r j.h o v) ∨
        (members j.r j.h o E₀ ∧ j.s.U ≤ (stateRow j.r j.h o E₀ (j.s.Q/2)).age.val+2*j.s.Q)

theorem oldTurn (f : Landing slot b w₀ M a) (no : ¬recentRead R)
    (Af : A ≤ R.z+40000000000000000000*halfRead j.s) (Av : A ≤ R.T)
    (lo : R.z+10000000000000*halfRead j.s ≤ A)
    (choice : Inlet.Post R A ∨ Inlet.Before R)
    (blocked : ∀ s, a ≤ s → s+2*j.s.high ≤ b → ¬Clear j R.o s b) :
    ∃ z E₀, z ≤ b ∧ E₀ ≤ b ∧ b < E₀+2*halfRead j.s ∧ Turn j R.o a w₀ z E₀ := by
  have half := Span.wide j
  have pos := Damage.positive j.s
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have top := f.summit
  have date := f.boundary
  have left := f.left
  have base := f.room
  have endAt := f.less.trans (f.earlier.trans (min_le_left _ _))
  unfold length at base endAt
  have dry := Soundings.cleanBefore slot date top
  have warm : slot.p.u+10*j.s.high ≤ w₀ := by
    have vast := Soundings.summitVast slot
    rify at vast top left half pos ⊢
    linarith only [vast,top,left,half,pos]
  have aw : w₀+20000000000*j.s.high ≤ a := by
    rify at base half pos ⊢
    linarith only [base,half,pos]
  have ab : a+2*j.s.high ≤ b := by
    rify at endAt half pos ⊢
    linarith only [endAt,half,pos]
  rcases turn_anchor dry warm aw f.start f.active ab blocked with
    ⟨p,ap,pb,entry,anchor,cold,_⟩|⟨row,high,z,bz,zb,entry,anchor⟩
  · have nopacket (u : Time) (pu : (p:Time) ≤ u) (uA : u ≤ A)
        (cand : candidate j.r j.h R.o u) (full : patient j.r j.h R.o u) : False := by
      have bound : u ≤ (p:Time)+j.s.next.high := by
        rify at left base ap uA Af next half pos ⊢
        linarith only [left,base,ap,uA,Af,next,half,pos]
      obtain ⟨c,pc,cu,got,_⟩ := Nineteen.first_packet j.gridline entry anchor pu bound cand full
      refine no ⟨c,got,?_,cu.trans (uA.trans Av),?_⟩
      · have low := (le_add_self.trans aw).trans (ap.le.trans pc)
        rify at low pos ⊢
        linarith only [low,pos]
      rify at left base ap pc half pos ⊢
      linarith only [left,base,ap,pc,half,pos]
    rcases choice with ⟨u,⟨zu,uA⟩,cand,full⟩|⟨v,vs,sv,mem,_⟩
    · exact (nopacket u (pb.trans ((le_self_add.trans date.le).trans
        (le_self_add.trans zu))) uA cand full).elim
    have vb : v ≤ b := le_of_add_le_add_right (vs.trans date.ge)
    have bv : b < v+2*halfRead j.s := by
      rify at sv date pos ⊢
      linarith only [sv,date,pos]
    obtain ⟨E₀,pE,Eb,bE,row⟩ : ∃ E₀ : Time,
        (p:Time) ≤ E₀ ∧ E₀ ≤ b ∧ b < E₀+2*halfRead j.s ∧ cohort j.r j.h R.o E₀ := by
      rcases le_total (p:Time) v with h|h
      · exact ⟨v,h,vb,bv,mem⟩
      exact ⟨p,le_rfl,pb,bv.trans_le (add_le_add_left h _),entry.2.2⟩
    refine ⟨p,E₀,pb,Eb,bE,ap.le.trans le_self_add,entry,anchor,row,
      .inl ⟨p,aw.trans ap.le,pE,cold,?_⟩⟩
    intro u pu uE
    exact nopacket u pu (uE.trans (Eb.trans ((le_self_add.trans date.le).trans (le_self_add.trans lo))))
  refine ⟨z,b,zb,le_rfl,?_,(le_self_add.trans ab).trans bz,entry,anchor,row.cohort,.inr ⟨row,high⟩⟩
  exact lt_add_of_pos_right _ (by have := positive j; positivity)

#print axioms oldTurn
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
