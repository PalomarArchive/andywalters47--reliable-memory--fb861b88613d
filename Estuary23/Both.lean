module

public import Estuary23.FirstPayment23

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Harbor
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Stage.WindowCost Stage.Pending WorkBand WorkBand.Cycle
open scoped Classical
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1550000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New} {o x y : ℤ} {T z c D : Time} {d : Bool}
local notation "A" => Ribbon.receiver305 g


theorem paidDisplay (init : j.startBirth) (side : o = Ten.shift e.x d j.s.next.B)
    (stamp : captures j.r j.h o c) (first : c ≤ T)
    (at₀ : e.a ≤ T) (last₀ : T ≤ e.v) (date : T ≤ c+j.s.next.high)
    (link : linkedDates j.r j.h o c T)
    (paid : ∀ t ∈ Set.Icc c T, captures j.r j.h o t → signaled j e d (Wings.word (g:=g) j o t)) :
    signaled j e d (decoded j.r j.h o T) := by
  have wide : Twenty.guarded j.r j.h o e.a false := by
    apply e.wideAt.side
    rw [side]
    cases d <;> simp [Ten.shift]
  have clear : protectedReads j.r j.h := fun _ _ =>
    Nineteen.transparent j.r j.h j.gridline j.ground.regular (j.guarded_handover (Assembly.receiver.room g) init)
  obtain ⟨v,sv,vt,life,cd⟩ := link T ⟨first,le_rfl⟩
  obtain ⟨i,rfl⟩ := grid_candidate _ _ _ j.gridline cd
  have choice : i ∈ choices j.r j.h o ⌊T⌋₊ := (in_choices ..).mpr ⟨vt,life,cd⟩
  let p := (show (choices j.r j.h o ⌊T⌋₊).Nonempty from ⟨i,choice⟩)
  let r : Time := ((choices j.r j.h o ⌊T⌋₊).max' p : ℕ)
  have lt₀ : Nineteen.last j.r j.h o r T := latest j.r j.h o j.gridline T p
  have sr : c ≤ r := sv.trans (Nat.cast_le.mpr (Finset.le_max' _ _ choice))
  have fee : r ≤ c+2*j.s.next.high := by
    rw [two_mul]; exact lt₀.1.trans (date.trans (add_le_add_right le_self_add _))
  have old : Nineteen.supported j.r j.h o c r :=
    ⟨stamp,sr,fee,fun u h => link _ ⟨h.1,h.2.trans lt₀.1⟩⟩
  obtain ⟨n,rfl⟩ := grid_candidate _ _ _ j.gridline stamp.1
  have inc : n ∈ commits j.r j.h o r := (in_commits ..).mpr old
  let pub := (show (commits j.r j.h o r).Nonempty from ⟨n,inc⟩)
  have chosen := last_capture j.gridline pub
  have license := paid _ ⟨Nat.cast_le.mpr (Finset.le_max' _ _ inc),chosen.1.2.1.trans lt₀.1⟩ chosen.1.1
  have ok := Twenty.read_prior j.r j.h clear wide at₀ (last₀.trans e.soon)
    T le_rfl (by
      have pos : 0 < Nineteen.lookback j.s := by
        have := (stages j.s).1
        have := (scales_pos j.s.plan.large j.s.n).2.2
        unfold Nineteen.lookback
        positivity
      exact lt_add_of_pos_right _ (by exact_mod_cast pos : (0:Time) < Nineteen.lookback j.s))
  exact (congrArg (signaled j e d)
    ((Nineteen.at_last j.r j.h j.gridline lt₀ ok.1 ok.2).trans (retained_at j.gridline chosen))).mpr license

theorem bothPayments (p : Charge j e o T x z) (done : installed j p.actual)
    (side : o = Ten.shift e.x d j.s.next.B)
    (stamp : captures j.r j.h o c) (first : c ≤ T)
    (cost : e.a+3*j.s.high ≤ c) (date : T ≤ c+j.s.next.high)
    (dry : j.clearBand o e.a T) (mem : belonging j.A o y T)
    (late : j.s.process+4*j.s.Q < (j.data y T).core.val.age.val)
    (flag : (j.data y T).core.val.growing (!d) = true)
    (ink : (j.data y T).core.val.color = e.read.2.1.core.val.color)
    (pay : double j e d o y T) :
    (∃ w, Newborn.ArmAt j e (d,w)) ∧ standing j.r j.h o e.v := by
  have left : e.a ≤ leadIn j.s c := le_tsub_of_add_le_right cost
  have funded := le_add_self.trans cost
  have past : j.clearBand o (leadIn j.s c) T := fun i h t lo => dry i h t (left.trans_lt lo)
  obtain ⟨D,b⟩ := truncate stamp funded past first mem late
  have letter := pay c funded stamp past first date mem late flag ink D (.inl b)
  obtain ⟨link,words⟩ := readBoth stamp funded past date b letter
  have live := paidDisplay p.actual side stamp first ((le_self_add.trans cost).trans first)
    p.recent.le date link words
  apply payment p done side live dry mem late flag ink
  intro u f st clear start stop own high allowed color t paid
  exact (pay u f st clear start stop own high allowed color t paid).2.2
end
end Gacs.Paper.Frontier.Cradle.Glass.Harbor
