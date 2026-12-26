module

public import Ports.Armline
public import Ports.Beside

/-! CLAUDE_1, 24 December 2026. §§19.5, 21.4. **The gaps are filled.** Around every sample but three both rows stand on dry ground, and one of them
has its arm in the gap: the task's own row on the right, the working colony on the left, or the task's own row beside a colony past its work. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
open Cradle.Glass
open Thrust (arc blindAges Ready)
open Gacs.Paper.SteadyBirth (Rowpair highN machine)
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
variable {e : j.Task} {q : Six.Schedule (completed e).window} {b c i l m : ℕ} {k : Bool} {o x y z : ℤ} {d s t v₀ lo S L H : Time}

theorem read_cast (j : Stage (Assembly.receiver.design g) g.val) : ((j.s.Q*highN j.s:ℕ):Time) = halfRead j.s := by
  unfold halfRead; push_cast; rw [Gacs.Paper.SteadyBirth.high_cast]

theorem grow_room (j : Stage (Assembly.receiver.design g) g.val) : j.s.compute+1000000000000000000*j.s.Q ≤ Gap15.growAt j.s ∧ j.s.process ≤ Gap15.growAt j.s := by
  have F := (machine j).fund
  have p := Gacs.Paper.SteadyBirth.grow_place F
  obtain ⟨s1,s2,s3,s4⟩ := Thrust.shares j
  obtain ⟨_,Q,bl,sc,_,_⟩ := slot_sizes j
  have hi : 10000000000000000000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have pp : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have h := Nat.mul_le_mul_right j.s.Q (hi.trans (Nat.le_mul_of_pos_right _ pp))
  have pr : j.s.process = j.s.compute+j.s.compute := rfl
  omega

/-- **Two strips make a pair of rows.** -/
theorem pair_of (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀) (ed : e.u ≤ d) (Hv : H ≤ e.v)
    (off : H+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ d) (dS : d+57000000*j.s.high ≤ S)
    (left : e.x-2*(j.s.next.B:ℤ) ≤ y) (right : z ≤ e.x+2*(j.s.next.B:ℤ)) (at' : z = y+(((j.s.Q:ℤ)+c)*j.s.B+l)) (cQ : c < j.s.Q) (lB : l < j.s.B)
    (rowE : ∀ t, S ≤ t → t ≤ H → members j.r j.h y t) (rowR : ∀ t, S ≤ t → t ≤ H → members j.r j.h z t)
    (lead : S+3000000000000000*halfRead j.s ≤ L) (LH : L ≤ H)
    (lowE : ∀ t, S ≤ t → t ≤ H → heightAt j y (j.s.Q-1) t ≤ Gap15.growAt j.s) (lowR : ∀ t, S ≤ t → t ≤ H → heightAt j z 0 t ≤ Gap15.growAt j.s) :
    Rowpair j e.x y z c d S L H := by
  have M := machine j
  have pos : (0:Time) < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  refine ⟨M.fund,M.K,M.R,M.wide,dS,fun w w1 w2 t lo hi => ?_,left,right,?_,?_,cQ,fun t a b => (rowE t a b).cohort,fun t a b => (rowR t a b).cohort,?_,LH,lowE,lowR⟩
  · refine undamaged near hit ?_ ?_ (hi.trans (add_le_add_left Hv _)) ?_
    · rw [Ten.in_I]
      simp only [ite_true]
      omega
    · refine ed.trans_lt (lo.trans ?_)
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) t
    rcases off with h|h
    · left; rify at hi h pos ⊢; linarith only [hi,h,pos]
    right; rify at lo h pos ⊢; linarith only [lo,h,pos]
  · rw [at']
    have : (0:ℤ) ≤ l := by positivity
    linarith only [this]
  · rw [at']
    have : (l:ℤ) < j.s.B := by exact_mod_cast lB
    linarith only [this]
  · rw [read_cast]; exact lead

/-- **The gap beside one sample.** -/
theorem Plan.fills {P T : ℕ → Time} {L H : ℕ → ℕ → Time} (p : Plan e q P T L H) (on : b < 32) (hm : m < 16) (init : j.startBirth)
    (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀)
    (off : Away j v₀ (L b m) (H b m)) (work : ¬Crosses e (L b m) (H b m)) (side : Ten.nearSide j.s.next.B e.x k o)
    (ready : ∀ t ∈ Set.Icc (L b m) (H b m), Ready j o t) (cQ : c < j.s.Q) (lB : l < j.s.B) (at' : e.x = landAt j.s (!k) o c l) :
    ∃ mine, OneArm j (!k) mine o c l (L b m) (H b m) := by
  obtain ⟨one,half,big,_⟩ := Thrust.arc_sizes j
  obtain ⟨_,Q,bl,sc,_,_⟩ := slot_sizes j
  obtain ⟨gr,gp⟩ := grow_room j
  obtain ⟨_,s2,_,s4⟩ := Thrust.shares j
  have pr : j.s.process = j.s.compute+j.s.compute := rfl
  obtain ⟨ed,eq⟩ := p.back on hm
  have openH := Thrust.soon_open init (p.soonAt on hm init wide).2
  have io := (p.inside on hm).2.1
  obtain ⟨own,young,old,short,_⟩ := p.own_row on hm init wide near hit off
  obtain ⟨s',sl,body⟩ := p.beside_row on hm init wide near hit off side ready
  have lastR := ready _ ⟨io,le_rfl⟩
  have firstR := ready _ ⟨le_rfl,io⟩
  unfold Away at off
  generalize L b m = L at *
  generalize H b m = H at *
  generalize L-1001*arc j.s = d at *
  have fit : 5000000000000000*halfRead j.s ≤ L := by rify at big half one eq ⊢; linarith only [big,half,one,eq,NNReal.coe_nonneg d]
  generalize hs : L-5000000000000000*halfRead j.s = s at *
  have eqs : s+5000000000000000*halfRead j.s = L := by rw [← hs]; exact tsub_add_cancel_of_le fit
  obtain ⟨S,eS⟩ : ∃ S, S = s+1000000000000000*halfRead j.s := ⟨_,rfl⟩
  have eSL : S+4000000000000000*halfRead j.s = L := by rw [eS,← eqs]; ring
  have SL : S ≤ L := le_self_add.trans eSL.le
  have ms : EarlyStrip.margin j s ≤ S := by
    unfold EarlyStrip.margin; rw [eS]; rify at half one ⊢; linarith only [half,one]
  have ms' : EarlyStrip.margin j s' ≤ S := by
    unfold EarlyStrip.margin; rify at half one sl eSL ⊢; linarith only [half,one,sl,eSL]
  have dS : d+57000000*j.s.high ≤ S := by rify at big half one eq eSL ⊢; linarith only [big,half,one,eq,eSL]
  have lead : S+3000000000000000*halfRead j.s ≤ L := by rify at half one eSL ⊢; linarith only [half,one,eSL]
  have rowX : ∀ t, S ≤ t → t ≤ H → members j.r j.h e.x t := fun t a b => own.rows t ⟨(le_self_add.trans ms).trans a,b⟩
  have rowO : ∀ t, S ≤ t → t ≤ H → members j.r j.h o t := fun t a b => body.rows t ⟨(le_self_add.trans ms').trans a,b⟩
  have capX (n) (hn : n < j.s.Q) (t) (a : S ≤ t) (b : t ≤ H) : heightAt j e.x n t ≤ j.s.compute :=
    (Thrust.rising own hn (ms.trans a) b le_rfl).trans (young n hn)
  have capO (n) (hn : n < j.s.Q) (t) (a : S ≤ t) (b : t ≤ H) : heightAt j o n t ≤ heightAt j o n H :=
    Thrust.rising body hn (ms'.trans a) b le_rfl
  have safeO (t) (r : Ready j o t) (n) (hn : n < j.s.Q) : 20000000000000*j.s.Q < heightAt j o n t ∧ heightAt j o n t+20000000000000*j.s.Q ≤ j.s.process := by
    have := r.2 n hn
    simp only [Uniform.Live.safe,decide_eq_true_eq] at this
    change Uniform.Live.margin j.s < heightAt j o n t ∧ heightAt j o n t+Uniform.Live.margin j.s ≤ j.s.process at this
    omega
  have back (t : Time) (h : L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time)) : S ≤ t := by
    rw [read_cast] at h
    rify at h eSL half one ⊢; linarith only [h,eSL,half,one]
  -- just before the sample the ages are not much smaller
  have lag {y : ℤ} {s : Time} (B : j.BodyStrip y s H (j.s.Q/2)) (ms : EarlyStrip.margin j s ≤ S) (n) (hn : n < j.s.Q) (t : Time)
      (h : L ≤ t+4000000000*((j.s.Q*highN j.s:ℕ):Time)) (tH : t ≤ H) : 264*heightAt j y n L ≤ 264*heightAt j y n t+800+3*(4000000000*j.s.Q) := by
    have St := back t h
    rcases le_total t L with a|a
    · refine Thrust.slow_ages (C:=4000000000) B hn (ms.trans St) a io ?_
      rw [read_cast] at h; exact_mod_cast h
    have := Thrust.rising B hn (ms.trans SL) a tH
    omega
  have near' : e.x-2*(j.s.next.B:ℤ) ≤ o ∧ o ≤ e.x+2*(j.s.next.B:ℤ) := by
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side <;> constructor <;> omega
  have BB : (0:ℤ) ≤ j.s.next.B := by positivity
  cases k
  · -- the colony on the left
    have ex : e.x = o+(((j.s.Q:ℤ)+c)*j.s.B+l) := by rw [at']; unfold landAt; simp only [Bool.not_false,ite_true]; ring
    have G : Rowpair j e.x o e.x c d S L H := pair_of near hit ed openH.2.le off dS near'.1 (by omega) ex cQ lB rowO rowX lead io
      (fun t a b => (capO _ (by omega) t a b).trans (by have := (safeO _ lastR (j.s.Q-1) (by omega)).2; omega))
      (fun t a b => (capX 0 (by omega) t a b).trans (by omega))
    have even (n) (hn : n < j.s.Q) (t) (a : S ≤ t) (b : t ≤ H) := Thrust.even_row (rowO t a b) hn (show 0 < j.s.Q by omega)
    have even' (n) (hn : n < j.s.Q) (t) (a : S ≤ t) (b : t ≤ H) := Thrust.even_row (rowO t a b) (show 0 < j.s.Q by omega) hn
    by_cases before : heightAt j o 0 H < j.s.compute-1000000000000000*j.s.Q
    · refine ⟨false,other_right G fun t h tH => ?_⟩
      have a := lag body ms' (j.s.Q-1) (by omega) t h tH
      have b := (safeO _ firstR (j.s.Q-1) (by omega)).1
      have c' := capO (j.s.Q-1) (by omega) t (back t h) tH
      have d' := even (j.s.Q-1) (by omega) H (SL.trans io) le_rfl
      omega
    · have after : j.s.compute+1000000000000000*j.s.Q ≤ heightAt j o 0 H := by
        by_contra lt
        exact work ⟨o,side,ready,by omega,by omega⟩
      refine ⟨true,own_left G ex (fun t h tH => ?_) fun t a tH n hn => ?_⟩
      · have a := lag own ms 0 (by omega) t h tH
        have b := old 0 (by omega)
        have c' := capX 0 (by omega) t (back t h) tH
        omega
      · have r := Thrust.slow_ages (C:=4000001000000000) body (show 0 < j.s.Q by omega) ms' (a.trans tH) le_rfl (w:=S) (t:=H) (by
          push_cast; rify at short eSL half one ⊢; linarith only [short,eSL,half,one])
        have m := Thrust.rising body (show 0 < j.s.Q by omega) ms' a tH
        have := even' n hn t a tH
        omega
  · -- the colony on the right
    have ex : o = e.x+(((j.s.Q:ℤ)+c)*j.s.B+l) := by rw [at']; unfold landAt; simp only [Bool.not_true,Bool.false_eq_true,ite_false]; ring
    have G : Rowpair j e.x e.x o c d S L H := pair_of near hit ed openH.2.le off dS (by omega) near'.2 ex cQ lB rowX rowO lead io
      (fun t a b => (capX _ (by omega) t a b).trans (by omega))
      (fun t a b => (capO 0 (by omega) t a b).trans (by have := (safeO _ lastR 0 (by omega)).2; omega))
    refine ⟨true,own_right G ex fun t h tH => ?_⟩
    have a := lag own ms (j.s.Q-1) (by omega) t h tH
    have b := old (j.s.Q-1) (by omega)
    have c' := capX (j.s.Q-1) (by omega) t (back t h) tH
    omega

/-- **The gaps are filled**: the last input of the mail. -/
theorem filled (g : Goal) (j : Stage (Assembly.receiver.design g) g.val) : Filled g j := by
  intro e init wide near ⟨v₀,hit⟩ P T L H p
  obtain ⟨lost,few,good⟩ := p.few_lost init wide near hit
  refine ⟨lost,few,fun b hb m hm out _ _ k o side ready c gap _ cQ gB at' => ?_⟩
  obtain ⟨off,work⟩ := good b hb m hm out
  exact p.fills hb hm init wide near hit off work side ready cQ gB at'

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.filled
