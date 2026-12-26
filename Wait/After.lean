module

public import Wait.Held
public import Wait.Closed

/-! CLAUDE_1, 23 December 2026. §§17.5, 19.2. A strike after a whole row in Growing. The next capture
still comes within a few passages of the strike: the row that settles after it would otherwise have
been captured before. -/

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
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o X : ℤ} {a b c t u w d d₀ w₀ E M' : Time} {i k M : ℕ}

/-- What two successive captures leave between them. -/
structure Between (j : MachineStage g) (oY : ℤ) (oA oV : Time) (u w : Time) : Prop where
  band : j.protectedBand oY oA (leadIn j.s u) oV
  link : linkedDates j.r j.h oY u oV
  none : ∀ c, u < c → c < w → ¬captures j.r j.h oY c
  stop : w ≤ oV
  last : cohort j.r j.h oY w
  cost : 3*j.s.high ≤ u

theorem between_of {e : j.Pending} {z : Time} (p : e.Successive u z w) (stop : w ≤ e.v) :
    Between j e.y e.a e.v u w :=
  ⟨p.guard,p.coverage,fun c uc cw got => cw.ne (p.next c uc (cw.le.trans stop) got),stop,
    p.repeated.fresh.1.2.2,p.initial⟩

theorem struck_soon (init : j.startBirth) (H : Between j oY oA oV u w)
    (hit : j.strike oY (leadIn j.s u) oV X c)
    (before : j.clearBand oY d₀ b) (after : j.clearBand oY t w)
    (bt : b ≤ t) (tb : t ≤ b+100*j.s.high)
    (warm₀ : d₀+10*j.s.high ≤ w₀) (oa : leadIn j.s u+5*j.s.high ≤ w₀) (uw₀ : u ≤ w₀)
    (strip : ∀ T ≤ b, cohort j.r j.h oY T → Strip j oY d₀ w₀ T)
    (early : w₀+6*length j.s ≤ (M:Time)) (Mb : (M:Time) ≤ b) (bM : b ≤ (M:Time)+6*length j.s)
    (row : members j.r j.h oY M)
    (old : j.s.U ≤ (stateRow j.r j.h oY M (j.s.Q/2)).age.val+4003*j.s.Q)
    (far : ∀ A, t ≤ A → A ≤ t+7*length j.s → A ≤ w → cohort j.r j.h oY A → hot j oY A → Far j oY A) :
    w ≤ t+7*length j.s := by
  by_contra! long
  have wide := Debit.broadWidth j
  have big := large j
  have pos := Damage.positive j.s
  have unit := Shoulder.unit j
  have half : 100000000000000000000000000000000*j.s.high ≤ halfRead j.s := by
    unfold halfRead
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast wide) zero_le
  have next := Stage.passage_room j.s (Assembly.receiver.room g)
  have lenBig : 10000000000000000000*halfRead j.s = length j.s := rfl
  have ut : u ≤ t := uw₀.trans ((le_self_add.trans early).trans (Mb.trans bt))
  have tv : t ≤ oV := (le_self_add.trans long.le).trans H.stop
  have bv : b ≤ oV := bt.trans tv
  have ub : u ≤ b := uw₀.trans ((le_self_add.trans early).trans Mb)
  -- the last full row before the strike, not before M
  obtain ⟨E₁,E₁b,bE₁,row₁⟩ := linked_row H.link ub bv
  -- after the strike
  obtain ⟨E,El,Eh,last⟩ := linked_row H.link (t:=t+7*length j.s) (ut.trans le_self_add)
    (long.le.trans H.stop)
  have Ew : E < w := El.trans_lt long
  have Ev : E ≤ oV := Ew.le.trans H.stop
  have tE : t+6*length j.s ≤ E := by
    rw [←lenBig] at Eh ⊢
    rify at Eh half pos ⊢; linarith only [Eh,half,pos]
  have dry : j.clearBand oY t E := fun z m x l r => after z m x l (r.trans (add_le_add_left Ew.le _))
  have finish {E₀ : Time} (Eb : E₀ ≤ b) (bE : b < E₀+2*halfRead j.s) (row : cohort j.r j.h oY E₀) :
      Strip j oY t (t+200000*j.s.high) E := by
    refine Strip.hit init H.band hit row ?_ (Eb.trans bt) ?_ dry
      (fun z h => H.link z ⟨h.1,h.2.trans Ev⟩) ut Ev ?_ last
    · rw [←lenBig] at early
      rify at oa early Mb bE half pos ⊢; linarith only [oa,early,Mb,bE,half,pos,NNReal.coe_nonneg j.s.high]
    · rify at tb bE half pos ⊢; linarith only [tb,bE,half,pos]
    rw [←lenBig] at tE
    rify at tE half pos ⊢; linarith only [tE,half,pos]
  have f := finish E₁b bE₁ row₁
  obtain ⟨A,lo,hi,rowA,hotA⟩ := f.peak le_rfl (by
    rw [←lenBig] at tE ⊢; rify at tE half pos ⊢; linarith only [tE,half,pos])
  have tA : t ≤ A := (le_self_add.trans le_self_add).trans lo
  have hi' : A ≤ t+4*length j.s := by
    rw [←lenBig] at hi ⊢; rify at hi half pos ⊢; linarith only [hi,half,pos]
  have AE : A ≤ E := hi'.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans tE)
  have farA := far A tA (hi'.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le))) (AE.trans Ew.le) (rowA A ⟨le_rfl,le_self_add⟩) hotA
  obtain ⟨N,Neq⟩ : ∃ N, N = ⌈t+200000*j.s.high+25000000000*j.s.high⌉₊ := ⟨_,rfl⟩
  have Nlo := Nat.le_ceil (t+200000*j.s.high+25000000000*j.s.high)
  have Nhi := Nat.ceil_lt_add_one (a:=t+200000*j.s.high+25000000000*j.s.high) zero_le
  rw [←Neq] at Nlo Nhi
  have NA : (N:Time)+100000000000000000*j.s.high ≤ A := by
    rify at Nhi lo half unit pos ⊢; linarith only [Nhi,lo,half,unit,pos]
  have uN : t+200000*j.s.high+20000000000*j.s.high ≤ (N:Time) := by
    rify at Nlo pos ⊢; linarith only [Nlo,pos]
  have NE : (N:Time) ≤ E := (le_self_add.trans NA).trans AE
  have tN : t ≤ (N:Time) := (le_self_add.trans le_self_add).trans uN
  have cap : (N:Time) ≤ b+30000000000*j.s.high := by
    rify at Nhi tb unit pos ⊢; linarith only [Nhi,tb,unit,pos]
  have aM := early.trans Mb
  have lenNext : 10000*length j.s ≤ j.s.next.high := by
    rw [←lenBig]; refine le_trans ?_ next
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  -- every capture found below lies strictly between the two
  have stopAt {c : Time} (Mc : (M:Time) ≤ c+6*length j.s) (cA : c ≤ A) (got : captures j.r j.h oY c)
      (strict : w₀ < c) : False :=
    H.none c (uw₀.trans_lt strict) (cA.trans_lt (AE.trans_lt Ew)) got
  have w₀E {E₀ : Time} (bE : b < E₀+2*halfRead j.s) : w₀+20000000000*j.s.high ≤ E₀ := by
    rw [←lenBig] at aM
    rify at aM bE half pos ⊢; linarith only [aM,bE,half,pos]
  -- the launch row not long before M
  obtain ⟨m₁,eq₁⟩ := exists_add_of_le (show 5*length j.s ≤ (M:Time) from
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans le_add_self).trans early)
  rw [add_comm] at eq₁
  have w₀m : w₀+length j.s ≤ m₁ := by
    rify at early eq₁ ⊢; linarith only [early,eq₁]
  have fM := strip M Mb row.cohort
  obtain ⟨a,alo,ahi,first,heat⟩ := fM.peak (le_self_add.trans w₀m) (by
    rw [eq₁]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le))
  have Ma : (M:Time) ≤ a+5*length j.s := by
    rw [eq₁]; exact add_le_add_left (le_self_add.trans alo) _
  have w₀a : w₀+length j.s ≤ a := w₀m.trans (le_self_add.trans alo)
  have lenHigh : 100000000000000000000*j.s.high ≤ length j.s := by
    rw [←lenBig]; rify at half pos ⊢; linarith only [half,pos]
  have aw : w₀+20000000000*j.s.high ≤ a := by
    rify at w₀a lenHigh pos ⊢; linarith only [w₀a,lenHigh,pos]
  have ab : a+2*j.s.high ≤ b := by
    rify at ahi eq₁ Mb lenHigh pos ⊢; linarith only [ahi,eq₁,Mb,lenHigh,pos]
  by_cases open' : ∀ s, a ≤ s → s+2*j.s.high ≤ b → ¬Clear j oY s b
  · -- an anchor near b and the last full row before the strike suffice
    have settle {z E₀ : Time} (az : a ≤ z+3*j.s.high) (zb : z ≤ b) (entry : candidate j.r j.h oY z)
        (anchor : Nineteen.anchor j.r j.h oY z) (Eb : E₀ ≤ b) (bE : b < E₀+2*halfRead j.s)
        (rowE : cohort j.r j.h oY E₀)
        (turn : (∃ p : ℕ, w₀+20000000000*j.s.high ≤ (p:Time) ∧
            (p:Time) ≤ E₀ ∧ ¬fullHeat j oY p ∧
            ∀ v, (p:Time) ≤ v → v ≤ E₀ → candidate j.r j.h oY v → ¬patient j.r j.h oY v) ∨
          (members j.r j.h oY E₀ ∧
            j.s.U ≤ (stateRow j.r j.h oY E₀ (j.s.Q/2)).age.val+2*j.s.Q)) : False := by
      have f₀ := strip E₀ Eb rowE
      have near : (N:Time) ≤ E₀+2*halfRead j.s+30000000100*j.s.high := by
        rify at Nhi tb bE unit pos ⊢; linarith only [Nhi,tb,bE,unit,pos]
      have uE : t ≤ E₀+3*halfRead j.s := by
        rify at tb bE half pos ⊢; linarith only [tb,bE,half,pos]
      obtain ⟨c,zc,cA,got⟩ := f.late_capture (K:=6000000000000000000*j.s.Q) uN NA AE
        (rowA A ⟨le_rfl,le_self_add⟩) hotA (by
          rw [←lenBig] at hi'
          unfold Pace.block
          unfold halfRead at hi' half
          push_cast
          have := zero_le (a:=(j.s.Q:Time)*j.s.high)
          rify at hi' tN unit half pos this ⊢; nlinarith only [hi',tN,unit,half,pos,this])
        (by omega) (zb.trans (bt.trans tN)) entry anchor (by
          rify at hi' tb bM az Ma lenHigh pos lenNext ⊢
          linarith only [hi',tb,bM,az,Ma,pos,lenNext,lenHigh])
        (fun _ all => low_after_turn H.band hit f₀ oa (w₀E bE) f Ev (Eb.trans bt) uE uN near
          (le_self_add.trans NA) AE hotA all turn)
      refine stopAt ?_ cA got ?_
      · rify at az Ma zc lenHigh pos ⊢; linarith only [az,Ma,zc,lenHigh,pos]
      rify at az w₀a zc lenHigh pos ⊢; linarith only [az,w₀a,zc,lenHigh,pos]
    have few : 10*halfRead j.s ≤ length j.s := by
      rw [←lenBig]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    rcases turn_anchor before warm₀ aw first heat ab open' with
      ⟨p,ap,pb,entry,anchor,cold,_⟩|⟨rowB,high,z,bz,zb,entry,anchor⟩
    · have pack : ∃ E₀, (p:Time) ≤ E₀ ∧ E₀ ≤ b ∧ b < E₀+2*halfRead j.s ∧ cohort j.r j.h oY E₀ := by
        rcases le_total (p:Time) E₁ with h|h
        · exact ⟨E₁,h,E₁b,bE₁,row₁⟩
        exact ⟨p,le_rfl,pb,bE₁.trans_le (add_le_add_left h _),entry.2.2⟩
      obtain ⟨E₀,pE,Eb,bE,rowE⟩ := pack
      refine settle (ap.le.trans le_self_add) pb entry anchor Eb bE rowE
        (.inl ⟨p,aw.trans ap.le,pE,cold,?_⟩)
      intro v pv vE cand full
      obtain ⟨c,pc,cv,got,_⟩ := Nineteen.first_packet j.gridline entry anchor pv (by
        rify at ap vE Eb bM Ma lenHigh lenNext pos ⊢
        linarith only [ap,vE,Eb,bM,Ma,lenHigh,lenNext,pos]) cand full
      refine stopAt ?_ (cv.trans (vE.trans (Eb.trans (bt.trans tA)))) got ?_
      · rify at ap pc Ma lenHigh pos ⊢; linarith only [ap,pc,Ma,lenHigh,pos]
      rify at ap pc w₀a lenHigh pos ⊢; linarith only [ap,pc,w₀a,lenHigh,pos]
    refine settle ((le_self_add.trans ab).trans bz) zb entry anchor le_rfl ?_ rowB.cohort (.inr ⟨rowB,high⟩)
    rify at half pos ⊢; linarith only [half,pos]
  push Not at open'
  obtain ⟨s,as,sb,clear⟩ := open'
  have rowB := (clear b ⟨le_self_add.trans sb,le_rfl⟩).1
  have path : Across j oY oA oV (leadIn j.s u) s b t (t+200000*j.s.high) E N := {
    toStrip := f, band := H.band, oa := by
      rify at oa aw as pos ⊢; linarith only [oa,aw,as,pos]
    before := sb, rows := clear, bw := bt.trans le_self_add
    start := Nlo, cost := cap, stop := NE, tv := NE.trans Ev }
  obtain ⟨c,Mc,cA,got⟩ := path.captured (strip b le_rfl rowB.cohort) (by
    rify at early lenHigh pos ⊢; linarith only [early,lenHigh,pos]) Mb row old NA AE farA (by
    rify at hi' tb bM lenHigh pos lenNext ⊢
    linarith only [hi',tb,bM,pos,lenNext,lenHigh])
  refine stopAt (Mc.trans (add_le_add le_rfl ?_)) cA got ?_
  · rify at lenHigh pos ⊢; linarith only [lenHigh,pos]
  rify at early Mc lenHigh pos ⊢; linarith only [early,Mc,lenHigh,pos]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.struck_soon
