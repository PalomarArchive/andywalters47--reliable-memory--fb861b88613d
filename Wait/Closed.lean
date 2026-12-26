module

public import Wait.Through
public import Wait.Gone
public import Wait.Rest

/-! CLAUDE_1, 22 December 2026. §17.5. A strike while the row is turning over is not followed by a
long wait. With this the wait bound is left with the repeated read alone. -/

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
variable {g : Goal} {j : MachineStage g} {a b t u v w z E₀ : Time}

/-- **No long wait after a strike on a turning row.** -/
theorem no_turn (init : j.startBirth) {e : j.Pending} (dd : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v) (cost : 3*j.s.high ≤ w)
    (n : e.NearCut w t b u)
    (open' : ¬∃ a, seedAt j.s w ≤ a ∧ a+2*j.s.high ≤ b ∧ Clear j e.y a b)
    (long : u+7*length j.s ≤ e.v) : False := by
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have mid : j.s.Q/2 < j.s.Q := by omega
  have fund := Sprout.funds j
  have lead : leadIn j.s w+3*j.s.high = w := tsub_add_cancel_of_le cost
  have seed : seedAt j.s w = leadIn j.s w+j.s.high := rfl
  have wt : w ≤ t := n.prefixRow.2.1.1
  have tb : t ≤ b := n.prefixRow.1
  have bu := n.jump
  have ub := n.close
  have old := e.body fund n.prefixRow.2.1.2
  have risk := n.risk
  unfold Stage.Pending.reserveAt at risk
  have sw' : seedAt j.s w+j.s.high ≤ w := by
    rw [seed]; rify at lead pos ⊢; linarith only [lead,pos]
  have sw : seedAt j.s w ≤ w := le_self_add.trans sw'
  have low : 4*(stateRow j.r j.h e.y w (j.s.Q/2)).age.val ≤ 3*j.s.Q :=
    (dd.word.1.1.2.1 w le_rfl le_self_add).2
  have far : w+5*length j.s < t := by
    by_contra! near
    have := j.body_drift (n:=50000000000000000000*j.s.Q)
      (row_run (k:=j.s.Q/2) old.rows old.safe mid sw wt le_rfl) (by
        unfold length halfRead at near
        push_cast
        rify at near ⊢; linarith only [near])
      (fun z h => (old.before_cut mid (sw'.trans h.1) h.2).2)
    change (stateRow j.r j.h e.y t (j.s.Q/2)).age.val ≤
      (stateRow j.r j.h e.y w (j.s.Q/2)).age.val+2*(50000000000000000000*j.s.Q)+2 at this
    omega
  have link := dd.linked
  have uv : u ≤ e.v := le_self_add.trans long
  have bv : b ≤ e.v := bu.trans uv
  have lookEarly : leadIn j.s w+12*j.s.high ≤ w+9*j.s.high := by
    rify at lead ⊢; linarith only [lead]
  have rowEarly := (old.rows (w+9*j.s.high) ⟨sw.trans le_self_add,by
    unfold length at far; rify at far half pos ⊢; linarith only [far,half,pos]⟩).cohort
  have strip {T : Time} (Tb : T ≤ b) (row : cohort j.r j.h e.y T) :
      Strip j e.y (leadIn j.s w) (w+9*j.s.high+57031*j.s.high) T :=
    Strip.start init (fun z m x l r => n.clear z m x l (r.trans (add_le_add_left Tb _)))
      lookEarly rowEarly link le_self_add (Tb.trans bv) row
  have warm : leadIn j.s w+10*j.s.high ≤ w+9*j.s.high+57031*j.s.high := by
    rify at lead pos ⊢; linarith only [lead,pos]
  have clear := clear_prefix n.prefixRow.2.1.2
  have f₁ := strip tb (old.rows t ⟨sw.trans wt,le_rfl⟩).cohort
  obtain ⟨a,alo,ahi,first,heat⟩ := f₁.peak (a:=w+9*j.s.high+57031*j.s.high) le_rfl (by
    unfold length at far ⊢; rify at far half pos ⊢; linarith only [far,half,pos])
  have at' : a+2*j.s.high ≤ t := by
    unfold length at far ahi; rify at far ahi half pos ⊢; linarith only [far,ahi,half,pos]
  have sa : seedAt j.s w ≤ a := by
    refine sw.trans (le_trans ?_ alo)
    rify at half pos ⊢; linarith only [half,pos]
  have reach := n.prefixRow.2.2.1.limit
  rw [bridge_eq] at reach
  obtain ⟨X,c,hit⟩ := n.hit
  -- every capture after w is excluded
  have none (c : Time) (tc : t ≤ c+3*j.s.high) (cv : c ≤ e.v)
      (got : captures j.r j.h e.y c) : False := by
    refine dd.no_new ?_ cv got
    unfold length at far
    rify at far tc half pos ⊢; linarith only [far,tc,half,pos]
  -- an anchor near b and the last full row before the strike suffice
  have finish {z E₀ : Time} (tz : t ≤ z+3*j.s.high) (zb : z ≤ b) (entry : candidate j.r j.h e.y z)
      (anchor : Nineteen.anchor j.r j.h e.y z) (Eb : E₀ ≤ b) (bE : b < E₀+2*halfRead j.s)
      (row : cohort j.r j.h e.y E₀)
      (turn : (∃ p : ℕ, w+9*j.s.high+57031*j.s.high+20000000000*j.s.high ≤ (p:Time) ∧
          (p:Time) ≤ E₀ ∧ ¬fullHeat j e.y p ∧
          ∀ v, (p:Time) ≤ v → v ≤ E₀ → candidate j.r j.h e.y v → ¬patient j.r j.h e.y v) ∨
        (members j.r j.h e.y E₀ ∧
          j.s.U ≤ (stateRow j.r j.h e.y E₀ (j.s.Q/2)).age.val+2*j.s.Q)) : False := by
    have f₀ := strip Eb row
    have aE : w+9*j.s.high+57031*j.s.high+20000000000*j.s.high ≤ E₀ := by
      unfold length at far
      rify at far tb bE half pos ⊢; linarith only [far,tb,bE,half,pos]
    have oa : leadIn j.s w+5*j.s.high ≤ w+9*j.s.high+57031*j.s.high := by
      rify at lead pos ⊢; linarith only [lead,pos]
    have wu := wt.trans (tb.trans bu)
    have Eu := Eb.trans bu
    have uE : u ≤ E₀+3*halfRead j.s := by
      rify at ub bE half pos ⊢; linarith only [ub,bE,half,pos]
    obtain ⟨E,El,Eh,last⟩ := linked_row link (wu.trans le_self_add) long
    have Ev : E ≤ e.v := El.trans long
    have dry : j.clearBand e.y u E := fun z m x l r => n.tail z m x l (r.trans (add_le_add_left Ev _))
    have f := Strip.hit init band hit row (by
        rify at lead aE pos ⊢; linarith only [lead,aE,pos]) Eu (by
        rify at uE half pos ⊢; linarith only [uE,half,pos]) dry
      (fun z h => link z ⟨h.1,h.2.trans Ev⟩) wu Ev (by
        unfold length at Eh; rify at Eh half pos ⊢; linarith only [Eh,half,pos]) last
    obtain ⟨A,lo,hi,rowA,hotA⟩ := f.peak le_rfl (by
      unfold length at Eh ⊢; rify at Eh half pos ⊢; linarith only [Eh,half,pos])
    have AE : A ≤ E := by
      unfold length at Eh hi; rify at Eh hi half pos ⊢; linarith only [Eh,hi,half,pos]
    obtain ⟨N,rfl⟩ : ∃ N, N = ⌈u+200000*j.s.high+25000000000*j.s.high⌉₊ := ⟨_,rfl⟩
    have Nlo := Nat.le_ceil (u+200000*j.s.high+25000000000*j.s.high)
    have Nhi := Nat.ceil_lt_add_one (a:=u+200000*j.s.high+25000000000*j.s.high) zero_le
    have NA : ((⌈u+200000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time)+100000000000000000*j.s.high ≤ A := by
      rify at Nhi lo half unit pos ⊢; linarith only [Nhi,lo,half,unit,pos]
    have uN : u+200000*j.s.high+20000000000*j.s.high ≤
        ((⌈u+200000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time) := by
      rify at Nlo pos ⊢; linarith only [Nlo,pos]
    have near : ((⌈u+200000*j.s.high+25000000000*j.s.high⌉₊:ℕ):Time) ≤
        E₀+2*halfRead j.s+30000000100*j.s.high := by
      rify at Nhi ub bE unit pos ⊢; linarith only [Nhi,ub,bE,unit,pos]
    obtain ⟨c,zc,cA,got⟩ := f.late_capture (K:=3000000000000000000*j.s.Q) uN NA AE
      (rowA A ⟨le_rfl,le_self_add⟩) hotA (by
        unfold length at hi
        unfold Pace.block
        unfold halfRead at hi half
        push_cast
        rify at hi Nlo unit half pos ⊢; linarith only [hi,Nlo,unit,half,pos])
      (by omega) (zb.trans (bu.trans ((le_self_add.trans le_self_add).trans uN))) entry anchor (by
        unfold length at hi
        rify at hi next ub reach tz half unit pos ⊢
        linarith only [hi,next,ub,reach,tz,half,unit,pos])
      (fun _ all => low_after_turn band hit f₀ oa aE f Ev Eu uE uN near
        (le_self_add.trans NA) AE hotA all turn)
    exact none c (tz.trans (add_le_add_left zc _)) (cA.trans (AE.trans Ev)) got
  rcases turn_anchor n.clear warm (by
      rify at alo half pos ⊢; linarith only [alo,half,pos]) first heat (at'.trans tb)
      (fun c ac cb full => open' ⟨c,sa.trans ac,cb,full⟩) with
    ⟨p,ap,pb,entry,anchor,cold,k,on,top⟩|⟨row,high,z,bz,zb,entry,anchor⟩
  · have tp : t ≤ (p:Time) := by
      by_contra! lt
      have := (clear p ⟨sa.trans ap.le,lt.le⟩).2 k on
      change (stateRow j.r j.h e.y p k).age.val+200000000001 < j.s.U at this
      omega
    obtain ⟨E₁,E₁b,bE₁,row₁⟩ := linked_row link (wt.trans tb) bv
    have pack : ∃ E₀, (p:Time) ≤ E₀ ∧ E₀ ≤ b ∧ b < E₀+2*halfRead j.s ∧ cohort j.r j.h e.y E₀ := by
      rcases le_total (p:Time) E₁ with h|h
      · exact ⟨E₁,h,E₁b,bE₁,row₁⟩
      exact ⟨p,le_rfl,pb,bE₁.trans_le (add_le_add_left h _),entry.2.2⟩
    obtain ⟨E₀,pE,Eb,bE,row⟩ := pack
    refine finish (tp.trans le_self_add) pb entry anchor Eb bE row (.inl ⟨p,?_,pE,cold,?_⟩)
    · unfold length at far
      rify at far tp half pos ⊢; linarith only [far,tp,half,pos]
    intro v pv vE cand full
    obtain ⟨c,pc,cv,got,_⟩ := Nineteen.first_packet j.gridline entry anchor pv (by
      rify at tp vE Eb reach next half pos ⊢
      linarith only [tp,vE,Eb,reach,next,half,pos]) cand full
    exact none c (tp.trans (pc.trans le_self_add)) (cv.trans (vE.trans (Eb.trans bv))) got
  refine finish (tb.trans bz) zb entry anchor le_rfl ?_ row.cohort (.inr ⟨row,high⟩)
  rify at half pos ⊢; linarith only [half,pos]

/-- The turning case does not occur. -/
theorem Turning.none (init : j.startBirth) {e : j.Pending} (dd : e.Record e.v w v)
    (band : j.protectedBand e.y e.a (leadIn j.s w) e.v) (cost : 3*j.s.high ≤ w)
    (n : Turning e w t b u) : False := by
  refine no_turn init dd band cost n.near n.open' (le_trans ?_ n.long.le)
  have rr : 10^40 ≤ j.s.plan.R :=
    (by decide : 10^40 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have pay : 10^40*j.s.Q ≤ j.s.plan.R*j.s.Q := Nat.mul_le_mul_right j.s.Q rr
  have spare : 1000000000000000000000000000000*j.s.Q ≤ spareWait j.s := by
    unfold spareWait
    norm_num at pay ⊢
    omega
  have spare' : (1000000000000000000000000000000*j.s.Q:Time)*j.s.high ≤
      (spareWait j.s:Time)*j.s.high := mul_le_mul_of_nonneg_right (by exact_mod_cast spare) zero_le
  have reach := n.near.prefixRow.2.2.1.limit
  rw [bridge_eq] at reach
  have close := n.near.close
  have wide := Debit.broadWidth j
  have pos := Damage.positive j.s
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  unfold length
  unfold halfRead at reach half ⊢
  rify at spare' reach close half pos ⊢
  linarith only [spare',reach,close,half,pos]

/-- The one situation that is still open: the repeated read. -/
def readCase (g : Goal) (j : MachineStage g) (e : j.Pending) : Prop :=
  e.remaining ∧ ∃ w v, e.Record e.v w v ∧ 3*j.s.high ≤ w ∧
    j.protectedBand e.y e.a (leadIn j.s w) e.v ∧
    ¬e.roomAt w ∧ ∃ u z, e.Successive u z w ∧ WorkBand.Loading.scar e u w ∧
      ∃ q : j.RecoveryWindow, q.y = e.y ∧ q.a = e.a ∧ q.u = u ∧ q.v = w ∧
        Shelter.Launched q ∧ ¬WorkBand.Forwarded g j q (e.readAt u)

/-- **The wait bound, but for the repeated read.** -/
theorem wait_read (init : j.startBirth) (e : j.Pending) (h : WorkBand.account g j e) :
    e.v+6*j.s.high < e.u+j.s.next.high ∨ readCase g j e := by
  rcases wait_rest init e h with paid|⟨left,w,v,d,cost,band,first|⟨_,t,b,u,turn⟩⟩
  · exact .inl paid
  · exact .inr ⟨left,w,v,d,cost,band,first⟩
  exact (turn.none init d band cost).elim

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.no_turn
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.wait_read
