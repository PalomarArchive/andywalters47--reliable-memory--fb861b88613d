module

public import Gacs.Paper.Frontier.ShelterBindGoal
public import Mine.NearFull
public import Gacs.Paper.S17.Relight.CensusUse
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! At the two real endpoints, the local Purge clock forces contact
even when we have no information about the pitch being claimed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow.Spread
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v u : Time}

theorem here.located (seed : here j x k t) (on : k < j.s.Q) :
    Twelve.index (atCell j.A ⟨Seventeen.baseAt j.A x k,t⟩).toHead = (k:ℤ) := by
  have ha := seed.2
  change (atCell j.A ⟨Seventeen.baseAt j.A x k,t⟩).addr.val = _ at ha
  rw [Twelve.index,ha,Int.emod_eq_of_lt (by omega) (by exact_mod_cast on)]

variable (h : StripOn j x a b)
include h

/-- Only the source and the true endpoint have to be retained.
Neither the intervening positions nor the destination are assumed occupied. -/
theorem StripOn.fast_pair (f : funded j.s) (on : k+1 < j.s.Q)
    (early : a ≤ u) (room : u+308*j.s.high ≤ b)
    (sides : (k ≤ 20 ∧ here j x 0 u ∧ here j x k u) ∨
      (j.s.Q ≤ k+22 ∧ here j x (j.s.Q-1) u ∧ here j x (k+1) u)) :
    here j x k (u+308*j.s.high) ∧ here j x (k+1) (u+308*j.s.high) := by
  have bounds : u ∈ Set.Icc a b := ⟨early,le_self_add.trans room⟩
  have safe : j.watchedRow x u (u+308*j.s.high) :=
    fun i valid => (h.safe i valid).narrow early room
  have all {m t} (grid : m < j.s.Q) (seed : here j x m u)
      (date : t ∈ Set.Icc u (u+308*j.s.high)) :=
    h.stable f grid bounds seed (t:=t) ⟨date.1,date.2.trans room⟩
  have meet : ∃ z ∈ Set.Icc u (u+308*j.s.high), joint j.A x z k := by
    by_contra! cut
    rcases sides with ⟨n,tip,seed⟩|⟨n,tip,seed⟩
    · refine near_no_stub_left safe n on le_rfl
        ((h.run (by omega) bounds seed).during le_rfl le_self_add room)
        (fun w hw => (all (by omega) seed hw).facing (by omega) on) (fun w hw => ?_) cut
      unfold endCell endAddr
      rw [(all (by omega) tip hw).located (by omega)]
      simp
    refine near_no_stub_right safe n on le_rfl
      ((h.run on bounds seed).during le_rfl le_self_add room)
      (fun w hw => (all on seed hw).facing on (by simp)) (fun w hw => ?_) cut
    unfold endCell endAddr
    rw [(all (by omega) tip hw).located (by omega)]
    change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
    omega
  obtain ⟨z,date,joined⟩ := meet
  have time : z ∈ Set.Icc a b := ⟨early.trans date.1,date.2.trans room⟩
  have lo : k < j.s.Q := by omega
  rcases sides with ⟨_,_,seed⟩|⟨_,_,seed⟩
  · have claim := actual_peer (j:=false) (h.safe _ on) j.ground (j.protocol f).table
      time.1 time.2 (h.age _ on)
    have back : near j.A (Seventeen.baseAt j.A x (k+1)) false =
        Seventeen.baseAt j.A x k := by
      rw [←forward_site j.A x k]
      exact opposite_pitch ..
    rw [back] at claim
    have at₀ := all lo seed date
    have member₀ := claim at₀.1 (at₀.facing (dir:=true) lo on) joined
    exact ⟨all lo seed ⟨le_self_add,le_rfl⟩,
      h.stable f on time (at₀.transmit member₀ joined (by simp [sign])) ⟨date.2,room⟩⟩
  have claim := actual_peer (j:=true) (h.safe _ lo) j.ground (j.protocol f).table
    time.1 time.2 (h.age _ lo)
  rw [forward_site] at claim
  have at₀ := all on seed date
  have touch := Thirteen.swap _ _ true joined
  have member₀ := claim at₀.1 (at₀.facing (dir:=false) on (by simp)) touch
  exact ⟨h.stable f lo time (at₀.transmit member₀ touch (by simp [sign])) ⟨date.2,room⟩,
    all on seed ⟨le_self_add,le_rfl⟩⟩


omit h
def sprint (j : Stage p d) (a : Time) (n : ℕ) := a + (n:Time)*(308*j.s.high)

/-- Two inward propagation fronts independent of the number, positions
and timing of all the early losses between their starting points. -/
theorem StripOn.race (h : StripOn j x a b) (f : funded j.s) (size : 100 ≤ j.s.Q)
    (left : here j x 0 a) (right : here j x (j.s.Q-1) a)
    {n : ℕ} (small : n ≤ 21) (room : sprint j a n ≤ b) :
    here j x n (sprint j a n) ∧ here j x (j.s.Q-1-n) (sprint j a n) := by
  induction n with
  | zero => simpa [sprint] using And.intro left right
  | succ n ih =>
    have step : sprint j a (n+1) = sprint j a n + 308*j.s.high := by
      simp [sprint,Nat.cast_succ,add_mul,add_assoc]
    rw [step] at room ⊢
    have over : a ≤ sprint j a n := le_self_add
    have thru := le_self_add.trans room
    have hold {m} (on : m < j.s.Q) (seed : here j x m a) :=
      h.stable f on ⟨le_rfl,over.trans thru⟩ seed (t:=sprint j a n) ⟨over,thru⟩
    obtain ⟨l,r⟩ := ih (by omega) thru
    refine ⟨(h.fast_pair f (k:=n) (by omega) over room
      (.inl ⟨by omega,hold (by omega) left,l⟩)).2,?_⟩
    refine (h.fast_pair f (k:=j.s.Q-1-(n+1)) (by omega) over room
      (.inr ⟨by omega,hold (by omega) right,?_⟩)).1
    rwa [show j.s.Q-1-(n+1)+1 = j.s.Q-1-n by omega]

def outside (j : Stage p d) (x : ℤ) (a : Time) :=
  ∃ r : Rims j.s, ∀ k < j.s.Q, k < r.L ∨ r.R ≤ k → here j x k a

theorem StripOn.close (h : StripOn j x a b) (f : funded j.s) (size : 100 ≤ j.s.Q)
    (left : here j x 0 a) (right : here j x (j.s.Q-1) a)
    (out : outside j x a) (room : sprint j a 21 ≤ b) :
    cover j x (sprint j a 21) 11 := by
  obtain ⟨r,place⟩ := out
  have hold {m} (on : m < j.s.Q) (seed : here j x m a) :=
    h.stable f on ⟨le_rfl,le_self_add.trans room⟩ seed (t:=sprint j a 21) ⟨le_self_add,room⟩
  obtain ⟨l,r'⟩ := h.race f size left right le_rfl room
  intro k on
  by_cases lo : k ≤ 11
  · exact ⟨0,by omega,hold (by omega) left,by omega,by omega⟩
  by_cases lo' : k ≤ 32
  · exact ⟨21,by omega,l,by omega,by omega⟩
  by_cases hi : j.s.Q ≤ k+12
  · exact ⟨j.s.Q-1,by omega,hold (by omega) right,by omega,by omega⟩
  by_cases hi' : j.s.Q ≤ k+33
  · exact ⟨j.s.Q-1-21,by omega,r',by omega,by omega⟩
  by_cases out : k < r.L ∨ r.R ≤ k
  · exact ⟨k,on,hold on (place k on out),by omega,by omega⟩
  have end₀ := r.ends
  unfold delta at end₀
  have split : 0 < r.L ∧ k ≤ r.L+10 ∨ r.R < j.s.Q ∧ r.R ≤ k+11 := by
    by_cases l0 : 0 < r.L
    · by_cases small : r.R < j.s.Q
      · have middle := r.middle l0 small
        unfold delta at middle
        omega
      omega
    omega
  rcases split with ⟨l0,w⟩|⟨r0,w⟩
  · exact ⟨r.L-1,by omega,hold (by omega) (place _ (by omega) (.inl (by omega))),by omega,by omega⟩
  exact ⟨r.R,r0,hold r0 (place _ r0 (.inr le_rfl)),by omega,by omega⟩

theorem StripOn.tail (h : StripOn j x a b) (lo : a ≤ t) : StripOn j x t b :=
  ⟨fun _ on => (h.safe _ on).narrow lo le_rfl,
    fun k on u d => h.stay k on u ⟨lo.trans d.1,d.2⟩,
    fun k on u tu => h.age k on u (lo.trans tu)⟩

variable {e : j.RecoveryWindow}

theorem lit_of_outside (q : e.Urgent i v a b) (f : funded j.s)
    (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (out : outside j e.y (start j v)) (tips : ¬clipped e v a) (after : ¬late e v) :
    e.lit v := by
  have size : 100 ≤ j.s.Q := by have := q.core.size; omega
  have strip : StripOn j e.y (start j v) (last j v) :=
    interval (u:=v+45490*j.s.high) q f init big le_rfl (deadline j v) (afterLoss after)
  have tip (m) (valid : m < j.s.Q) (end₀ : outer j.s m) :=
    (survivor q f valid (fun h => tips ⟨m,valid,end₀,.inl h⟩)
      (fun h => tips ⟨m,valid,end₀,.inr h⟩)).2
  let t₀ := sprint j (start j v) 21
  let done := finish j (start j v) 17
  have enough : finish j t₀ 11 ≤ done := by
    unfold t₀ done sprint finish Slow.date
    rw [←NNReal.coe_le_coe]
    push_cast
    have H : 0 ≤ (j.s.high : ℝ) := by positivity
    linarith
  have room : t₀ ≤ last j v := le_self_add.trans (le_self_add.trans
    (le_self_add.trans (enough.trans le_self_add)))
  have seeds := strip.close f size (tip 0 (by omega) (.inl rfl))
    (tip (j.s.Q-1) (by omega) (.inr (by omega))) out room
  have floor : v+200*j.s.high ≤ start j v :=
    add_le_add (le_self_add (a:=v) (b:=45490*j.s.high))
      (mul_le_mul_of_nonneg_right (by norm_num : (200:Time) ≤ 5700) zero_le)
  have ready : v+200*j.s.high ≤ done :=
    floor.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have last₀ := deadline j v
  have base : start j v = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _
    rw [add_assoc,←add_mul]; norm_num
  refine ⟨done,ready,last₀,?_,.inr fun k on m ad w h => ?_⟩
  swap
  · rw [←base] at m ad h
    exact afterLoss after k on _ ⟨le_rfl,h.1.trans (h.2.trans le_self_add)⟩ ⟨m,ad⟩ w ⟨h.1,h.2.trans le_self_add⟩
  intro t ht
  have bt := (q.land.drySide.le.trans le_self_add).trans (ready.trans ht.1)
  exact q.land.one_period f q.core q.room ⟨bt,ht.2.le.trans last₀⟩
    ((strip.tail (t:=t₀) le_self_add).row f seeds (enough.trans ht.1) ht.2.le)
    (paidTips q f tips after _ ht)


end
end Gacs.Paper.Frontier.Stage.RecoveryWindow.Spread

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open Stage Stage.RecoveryWindow Stage.RecoveryWindow.Spread
noncomputable section
variable [Gacs.Paper.Frontier.Shift]
/-- One real exterior at clearance, only in histories with no tip
injury or later departure. -/
def ClearingExterior : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e →
    ∀ {i v a b r}, e.Remaining i v a b r → ¬clipped e v a → ¬late e v →
      outside j e.y (start j v)

/-- The same request as actual, restricted to a clipped endpoint
or an addressed member subsequently lost. No charge for clusters. -/
def TipOrLate : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e →
      ∀ {i v a b r}, e.Remaining i v a b r → e.PendingService v a b →
        e.disrupted v a b → (e.nearEdge ∨ e.chargedLosses v a) →
        (clipped e v a ∨ late e v) →
        (e.Marginal v ∨ twice e v a ∨ late e v) → e.lit v

theorem actual_of_tip_late (base : ClearingExterior) (rest : TipOrLate) : actualOn ‹_› := by
  intro g j init e req i v a b r rem pending halt toll _ repeat₀
  by_cases edge : clipped e v a ∨ late e v
  · exact rest g j init e req rem pending halt toll edge repeat₀
  obtain ⟨tips,after⟩ := not_or.mp edge
  exact lit_of_outside rem.toUrgent (Stage.paid (Assembly.receiver.room g) j) init
    (le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g))
    (base g j init e req rem tips after) tips after

end
end Gacs.Paper.Frontier.GTargets
