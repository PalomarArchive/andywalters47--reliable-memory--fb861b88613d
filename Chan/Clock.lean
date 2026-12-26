module

public import Chan.Base
public import Cont.Due

/-! **The clock of a blocker** under the candidate law. While a ready growth sender addresses it, a blocker leaves within
growDelay + 269 periods. It leaves at the first call after it fell asleep. A newborn one is in sight for 47 lower dwells. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

/-- What a blocker reads: one growth sender on side j, no member offer, and the sender has its request up. -/
structure Served {s : Level} (i : Input (Control.S s)) (j : Bool) : Prop where
  asked : extRequest i j false
  only : ∀ k, claimed i k → k = j
  calm : ∀ k, ¬Seventeen.offer (Control.read i) k
  off : i.adjacent j = false
  ready : clears i

def debt {s : Level} (j : Bool) (d : Control.D s) : ℕ :=
  if d.kind = .vac then 0 else if d.kind = .latent then (if d.death.dying then 1 else growDelay+268)
  else if dueCost (d.growWait j false) = 0 then 1+Fourteen.left d.death else 266+dueCost (d.growWait j false)

section call
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s} {j : Bool}

theorem left_le (d : Control.D s) : 1 ≤ Fourteen.left d.death ∧ Fourteen.left d.death ≤ 265 := by
  have r := Fourteen.range d.death (by decide : 0 < p₁)
  have e : p₁ = 132 := rfl
  omega

theorem debt_le (d : Control.D s) : debt j d ≤ growDelay+268 := by
  have a := left_le d
  have b := dueCost_le (d.growWait j false)
  have big : 1 < growDelay := by decide
  unfold debt
  generalize growDelay = G at *
  split_ifs <;> omega

/-- A dying dormant blocker leaves at once. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.leavesC (o : Obeys i d) (v : Served i j) (l : i.center.2.kind = .latent) (dy : i.center.2.death.dying = true) :
    d.kind = .vac := by
  rw [o.kind,ite_eq_left l,claimed_leaves ⟨dy,false,v.asked⟩ v.only v.off v.calm v.ready]
  rfl

/-- A live cell which is not live after the call is asleep and dying. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.sleepsC (o : Obeys i d) (l : i.center.2.kind.live) (n : ¬d.kind.live) :
    d.kind = .latent ∧ d.death.dying = true := by
  have on : d.kind ≠ .vac := by
    rw [o.kind,ite_eq_right l.2]
    exact living_stays _ l
  have lat : d.kind = .latent := by
    by_contra h
    exact n ⟨on,h⟩
  refine ⟨lat,?_⟩
  have k := o.kind
  have e := o.death on
  rw [ite_eq_right l.2] at k e
  rw [e]
  rw [lat] at k
  unfold living at k ⊢
  cases t : timerOut i with
  | none =>
    dsimp only
    unfold timerOut at t
    split at t
    · have := (Fourteen.last _ (by decide : 0 < p₁)).1.mp t
      change i.center.2.death.dying = true
      by_contra q
      unfold Fourteen.left at this
      rw [ite_eq_right q] at this
      have pe : p₁ = 132 := rfl
      split_ifs at this <;> omega
    · contradiction
  | some r =>
    rw [t] at k
    dsimp only at k ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at k
      unfold finish at k ⊢
      split
      · rfl
      · rename_i q
        rw [ite_eq_right q] at k
        exact absurd (show Kind.latent = Kind.member from k) (by decide)
    · rename_i h
      rw [ite_eq_right h] at k
      exact (l.2 k.symm).elim

/-- A dormant cell which is not dying does not stay dormant. -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.wakesC (o : Obeys i d) (l : i.center.2.kind = .latent) (dy : i.center.2.death.dying = false)
    (calm : ∀ k, ¬Seventeen.offer (Control.read i) k) : d.kind ≠ .latent := by
  have rk (j : Bool) (k : Kind) (hk : k ≠ .latent) : (receive i j k (germStart i)).kind ≠ .latent := by
    unfold receive
    split
    · split
      · dsimp only; split
        · exact hk
        · exact fun h => Kind.noConfusion (show Kind.germ = .latent from h)
      · exact fun h => Kind.noConfusion (show Kind.germ = .latent from h)
    · exact fun h => Kind.noConfusion (show Kind.vac = .latent from h)
  have g : (germStart i).kind ≠ .latent := fun h => Kind.noConfusion (show Kind.germ = .latent from h)
  rw [o.kind,ite_eq_left l,same]
  have p : (prefer i).kind ≠ .latent := by
    unfold prefer
    rw [dite_eq_right (calm _),dite_eq_right (calm _)]
    rw [other_fresh i dy]
    simp only [plainOther,dy,Bool.false_eq_true,false_and,ite_false]
    split_ifs <;> first | exact g | exact rk _ _ (fun h => Kind.noConfusion h)
  unfold dormant
  rw [ite_eq_left dy]
  split
  · exact g
  · exact p

theorem _root_.Gacs.Paper.SteadyBirth.Obeys.timerC (o : Obeys i d) (l : i.center.2.kind.live) (new : d.kind.live) : timerOut i = some d.death := by
  obtain ⟨d₀,f,k,e,_⟩ := o.old (fun h => (l.2 h).elim)
  rw [e]
  exact (f.survivor l (k ▸ new)).1

/-- **Each call at a served blocker pays.** -/
theorem _root_.Gacs.Paper.SteadyBirth.Obeys.paysC (o : Obeys i d) (v : Served i j) (on : i.center.2.kind ≠ .vac) : debt j d = 0 ∨ debt j d < debt j i.center.2 := by
  have big : 1 < growDelay := by decide
  by_cases dv : d.kind = .vac
  · left; simp [debt,dv]
  right
  by_cases l : i.center.2.kind = .latent
  · by_cases dy : i.center.2.death.dying = true
    · exact (dv (o.leavesC v l dy)).elim
    have nl := o.wakesC l (Bool.eq_false_iff.mpr dy) v.calm
    have a := left_le d
    have b := dueCost_le (d.growWait j false)
    unfold debt
    rw [ite_eq_right dv,ite_eq_right nl,ite_eq_right on,ite_eq_left l,ite_eq_right dy]
    generalize growDelay = G at *
    split_ifs <;> omega
  have live : i.center.2.kind.live := ⟨on,l⟩
  have a := left_le i.center.2
  by_cases dl : d.kind = .latent
  · have dy := (o.sleepsC live (fun h => h.2 dl)).2
    unfold debt
    rw [ite_eq_right dv,ite_eq_left dl,ite_eq_left dy,ite_eq_right on,ite_eq_right l]
    split_ifs <;> omega
  have a' := left_le d
  have w : d.growWait j false = growTick i j false := by rw [o.grow dv (.inr live)]
  have t := o.timerC live ⟨dv,dl⟩
  unfold debt
  rw [ite_eq_right dv,ite_eq_right dl,ite_eq_right on,ite_eq_right l,w]
  by_cases one : (i.center.2.growWait j false).val = 1
  · have due : dueExt i j false ∧ i.center.2.kind.live := ⟨⟨v.asked,one⟩,live⟩
    have z : dueCost (i.center.2.growWait j false) = 0 := ite_eq_left one
    have ch : charged i := .inr (.inr (.inr (.inr (.inl ⟨live,j,false,due.1⟩))))
    rw [growTick,ite_eq_left due]
    rw [ite_eq_left z,ite_eq_left z]
    unfold timerOut at t
    rw [ite_eq_left ch] at t
    have := Fourteen.drops _ (by decide : 0 < p₁) t
    omega
  · have no : ¬(dueExt i j false ∧ i.center.2.kind.live) := fun h => one h.1.2
    have nz : dueCost (i.center.2.growWait j false) ≠ 0 := by
      unfold dueCost; rw [ite_eq_right one]; split_ifs <;> omega
    rw [growTick,ite_eq_right no,decide_eq_true v.asked,ite_eq_right nz]
    have st := dueCost_step (i.center.2.growWait j false) one
    split_ifs <;> omega

end call
end
end Gacs.Paper.SteadyBirth.Chan
