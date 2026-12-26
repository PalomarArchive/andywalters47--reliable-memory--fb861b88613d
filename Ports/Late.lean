module

public import Ports.Newborn
public import Ports.Held
public import Ports.Lone

/-! CLAUDE_1, 24 December 2026. §§19.5, 20.2–3. **An old word.** On a stretch which is clean for a little more than one
upper dwell before a capture, either the row is newly printed or there was an earlier capture inside the stretch, and then
the word is the output of a period seen from its start. So a strike long after the capture finds a codeword too. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open Damage Gacs.Paper.Frontier.Start.LiftSlot
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x y : ℤ} {a b c d p t u v₀ : Time} {scar : Fin 2 → ℕ}

theorem open_window (dry : j.clearBand o d t) (paid : d+attribSpan j.s+56000010*j.s.high ≤ p) : OpenWindow j o p t := by
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (1200:Time) ≤ 56000010) zero_le).trans
    (le_add_self.trans paid),?_⟩
  intro q done after i site z near u date past
  have paid : d+attribSpan j.s+2*j.s.high ≤ p :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (2:Time) ≤ 56000010) zero_le) _).trans paid
  have prior : d+attribSpan j.s ≤ q := le_of_add_le_add_right (paid.trans after)
  have inside : z ∈ Ten.I j.s.next.B o false :=
    protected_pitch site (by rw [sub_self,abs_zero];exact_mod_cast (limits j.s).2.1) near
  apply dry z _ u ((lt_of_add_lt_add_right (prior.trans_lt past)).trans_le le_self_add)
    (date.trans (add_le_add_left done _))
  rw [Ten.in_I] at inside
  simp only [Bool.false_eq_true,ite_false] at inside
  unfold Stage.reach
  omega

theorem open_reserve (dry : j.clearBand o d t) (paid : d+attribSpan j.s+56000010*j.s.high ≤ p) {v : Time}
    (after : p ≤ v) (done : v ≤ t) : Nineteen.reserve j.s j.L j.h o v := by
  rintro y l r ⟨z,near,bad⟩
  have margin : d+56000001*j.s.high ≤ p :=
    (add_le_add le_self_add (mul_le_mul_of_nonneg_right
      (by norm_num : (56000001:Time) ≤ 56000010) zero_le)).trans paid
  have bound := lt_of_add_lt_add_right ((margin.trans after).trans_lt l)
  refine dry z ?_ y (bound.trans_le le_self_add) (r.trans (add_le_add_left done _)) bad
  rw [Ten.in_I] at near
  simp only [Bool.false_eq_true,ite_false] at near
  unfold Stage.reach
  omega

theorem attrib_size (j : MachineStage g) : attribSpan j.s = 846302829*halfRead j.s := by
  have cost : attribSpan j.s = (attribUnits:Time)*j.s.Q*j.s.high := by
    unfold attribSpan destruction tau attribUnits
    push_cast
    ring
  rw [cost,show attribUnits=846302829 by decide]
  unfold halfRead
  push_cast
  ring

/-- **A little more than one clean dwell**: a new print, or an earlier capture inside it. -/
theorem clean_capture (init : j.startBirth) (cap : captures j.r j.h o t) (dry : j.clearBand o d t)
    (span : d+j.s.next.high+100000000000000000000000000000000000000*halfRead j.s ≤ t) :
    (∃ dye, Duet.Letters (g:=g) j o t dye (fun _ => 0)) ∨
      ∃ c, d+1000000000000*j.s.high ≤ c ∧ c < t ∧ captures j.r j.h o c := by
  obtain ⟨one,half,next⟩ := sizes j
  have on : 0 < j.s.Q := by have := (stages j.s).1; omega
  have row : cohort j.r j.h o t := cap.1.2.2
  obtain ⟨x,b,owner⟩ := Duet.FirstInk.latest (Sprout.stamped row on)
  have Z := NNReal.coe_nonneg (halfRead j.s)
  have D := NNReal.coe_nonneg d
  rcases le_or_gt b (d+1000000000000000000000000000000*halfRead j.s) with old|new
  · right
    have f := owned init dry owner le_rfl row row
    have up : max b (d+10*j.s.high) ≤ d+1000000000000000000000000000000*halfRead j.s := by
      refine max_le old ?_
      rify at half one ⊢; linarith only [half,one,Z]
    obtain ⟨c,wc,ct,got⟩ := f.capture (by rify at up span ⊢; linarith only [up,span,Z])
    refine ⟨c,?_,ct,got⟩
    have lo : d+10*j.s.high ≤ max b (d+10*j.s.high) := le_max_right _ _
    rify at lo wc half one ⊢; linarith only [lo,wc,half,one,Z]
  have aspan := attrib_size j
  have cycle := Blank.duration j
  have clock := Blank.clockCost j
  have res := Blank.reserveCost j
  have M (n : Time) : n*(j.s.Q:Time)*j.s.high = n*halfRead j.s := mul_assoc _ _ _
  by_cases long : b+(j.s.compute:Time)*j.s.low ≤ t+1033*(j.s.Q:Time)*j.s.high
  · right
    obtain ⟨p,hp⟩ : ∃ p, p+1200*halfRead j.s = b := ⟨_,tsub_add_cancel_of_le (by
      rify at new ⊢; linarith only [new,D,Z])⟩
    have paid : d+attribSpan j.s+56000010*j.s.high ≤ p := by
      rw [aspan]; rify at new hp half one ⊢; linarith only [new,hp,half,one,Z]
    have src : OpenSource j o p x b t := ⟨open_window dry paid,by rw [M]; exact hp.le,owner⟩
    obtain ⟨c,bc,ct,got⟩ := src.occupied init row (fun h k => open_reserve dry paid h k) long
    refine ⟨c,?_,ct,got⟩
    rify at new bc half one ⊢; linarith only [new,bc,half,one,Z]
  left
  push Not at long
  rw [M] at long
  have charge := Blank.bandCharge j d
  obtain ⟨p,hp,broken⟩ := break_in_band dry (charge.trans (by
    rify at span cycle ⊢; linarith only [span,cycle,Z,NNReal.coe_nonneg (Blank.cycleCost j)]))
  have src : FreshSource j o p x b t := ⟨broken.window,by
    rw [M]
    rify at hp charge long clock cycle res span ⊢
    linarith only [hp,charge,long,clock,cycle,res,span,Z],owner⟩
  exact FreshReturn.letters ⟨p,x,b,src,by rw [M]; exact long⟩ row

/-- The same from the very start. -/
theorem dawn_capture (init : j.startBirth) (cap : captures j.r j.h o t) (dry : j.clearBand o 0 t) :
    (∃ dye, Duet.Letters (g:=g) j o t dye (fun _ => 0)) ∨
      ∃ c, 0+1000000000000*j.s.high ≤ c ∧ c < t ∧ captures j.r j.h o c := by
  have row : cohort j.r j.h o t := cap.1.2.2
  have room : 1200*j.s.high ≤ t :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (capture_late cap)
  have entry := startEntry init dry room
  rcases entry.split init cap.2.1 (fun s => (startStocked init dry row s).elim) with recent|⟨c,pc,ct,got,_⟩
  · exact .inl (recent.letters row)
  refine .inr ⟨c,?_,ct,got⟩
  obtain ⟨one,half,_⟩ := sizes j
  have M : 1200*(j.s.Q:Time)*j.s.high = 1200*halfRead j.s := mul_assoc _ _ _
  rw [M] at pc
  have := le_add_self.trans pc
  rify at this half one ⊢; linarith only [this,half,one]

/-- A clean stretch with an earlier capture inside it holds the whole previous period. -/
theorem cut_within {q : j.RecoveryWindow} (cap : captures j.r j.h q.y q.u) (s : Six.Schedule q)
    (dry : j.clearBand q.y d q.u) (first : captures j.r j.h q.y c) (cu : c < q.u)
    (dc : d+1000000000000*j.s.high ≤ c) (previous : Any.Prior q) : ∃ w z b, Any.Cut q w z b := by
  obtain ⟨w,z,link⟩ := Any.linkedPrior (e:=q) cap (s.above.date.1.trans s.above.date.2) previous
  have cw : c ≤ w := by
    by_contra! h
    exact link.gap c h cu first
  have cost : 3*j.s.high ≤ w :=
    ((mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans (le_add_self.trans dc)).trans cw
  have lead : w ≤ leadIn j.s w+3*j.s.high := le_tsub_add
  have dl : d ≤ leadIn j.s w := by
    have := NNReal.coe_nonneg j.s.high
    rify at dc cw lead ⊢; linarith only [dc,cw,lead,this]
  have clean : j.clearBand q.y (leadIn j.s w) (q.u-18*j.s.high) := fun x r t lo hi =>
    dry x r t (dl.trans_lt lo) (hi.trans (add_le_add_left tsub_le_self _))
  obtain ⟨p,b,eq,_,fin,go⟩ := link.swept s cost clean
  exact ⟨w,z,b,link,cost,clean,fin,p,eq,go⟩

/-- One late strike beside a wide guard leaves the reach of the colony clean for five dwells before it. -/
theorem clean_before {q : j.RecoveryWindow} (wide : Twenty.guarded j.r j.h x a true)
    (hit : hitAt j.s j.L j.h x a false y v₀) (close : |q.y-x| ≤ 2*(j.s.next.B:ℤ))
    (old : 4*q.u+9*j.s.next.high < 4*v₀) (lo : v₀+3*j.s.high ≤ d+5*j.s.next.high) : j.clearBand q.y d q.u := by
  obtain ⟨one,half,next⟩ := sizes j
  intro z near w l r bad
  have pos : (0:ℤ) < j.s.next.B := by exact_mod_cast (limits j.s.next).2.1
  have place := Ten.in_I.mp hit.1
  simp only [Bool.false_eq_true,ite_false] at place
  have cl := abs_le.mp close
  have inside : y ∈ Ten.I j.s.next.B x true := by
    rw [Ten.in_I]; simp only [ite_true]; omega
  have grip : |y-z| < Ten.grip (j.s.next.B:ℤ) := by
    unfold Stage.reach at near
    unfold Ten.grip
    rw [abs_lt]
    omega
  have narrow := (Any.lone_near wide ⟨inside,hit.2⟩ grip
    (by rify at lo l ⊢; linarith only [lo,l]) (by rify at r old half one next ⊢; linarith only [r,old,half,one,next,NNReal.coe_nonneg v₀,NNReal.coe_nonneg q.u]) bad).2
  have := (abs_lt.mp narrow).2
  rify at r old half one next this
  linarith only [r,old,half,one,next,this]

/-- **An old word is a codeword**, off any mask that covers the window. -/
theorem late_word (init : j.startBirth) {q : j.RecoveryWindow} (wide : Twenty.guarded j.r j.h x a true)
    (hit : hitAt j.s j.L j.h x a false y v₀) (close : |q.y-x| ≤ 2*(j.s.next.B:ℤ)) (cov : Curtain.Covers q scar)
    (s : Six.Schedule q) (cap : captures j.r j.h q.y q.u) (old : 4*q.u+9*j.s.next.high < 4*v₀)
    (tight : a+1000000000000000000000000000000000000000*halfRead j.s ≤ q.u+j.s.next.high) :
    ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
  obtain ⟨one,half,next⟩ := sizes j
  have Z := NNReal.coe_nonneg (halfRead j.s)
  have act : v₀ ≤ a+3*j.s.next.high := hit.2.1.2
  have spell (dye : Bool) (ink : Duet.Letters (g:=g) j q.y q.u dye (fun _ => 0)) :
      ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) :=
    ⟨asleep j.s dye,Any.asleep_clean j dye,
      Any.Spells.ofRails fun f away k => ink f (fun l => cov.1 ▸ away 0) k⟩
  have finish {d c : Time} (dry : j.clearBand q.y d q.u) (dc : d+1000000000000*j.s.high ≤ c) (cu : c < q.u)
      (first : captures j.r j.h q.y c) (lead : q.u ≤ c+2*j.s.next.high) :
      ∃ z : j.U.S, Any.Solid z ∧ Any.Spells g j scar z (Any.oldAt q) := by
    rcases captured_before init cap first cu dry dc lead with previous|⟨dye,ink⟩
    · obtain ⟨w,z,b,cut⟩ := cut_within cap s dry first cu dc previous
      obtain ⟨x,b,_,live,_,word⟩ := cut.existing init cov s cap
      exact ⟨_,fun gone => (live gone).elim,word⟩
    exact spell dye ink
  rcases le_total (j.s.next.high+100000000000000000000000000000000000000*halfRead j.s) q.u with late|early
  · obtain ⟨d,hd⟩ : ∃ d, d+(j.s.next.high+100000000000000000000000000000000000000*halfRead j.s) = q.u :=
      ⟨_,tsub_add_cancel_of_le late⟩
    have dry : j.clearBand q.y d q.u := clean_before wide hit close old (by
      rify at hd act tight half one ⊢; linarith only [hd,act,tight,half,one,Z])
    rcases clean_capture init cap dry (by rw [add_assoc]; exact hd.le) with ⟨dye,ink⟩|⟨c,dc,cu,first⟩
    · exact spell dye ink
    refine finish dry dc cu first ?_
    rify at hd dc next one ⊢; linarith only [hd,dc,next,one,Z]
  have dry : j.clearBand q.y 0 q.u := clean_before wide hit close old (by
    rify at early act tight half one ⊢; linarith only [early,act,tight,half,one,Z])
  rcases dawn_capture init cap dry with ⟨dye,ink⟩|⟨c,dc,cu,first⟩
  · exact spell dye ink
  refine finish dry dc cu first ?_
  rify at early next ⊢; linarith only [early,next,Z,NNReal.coe_nonneg c]

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.late_word
