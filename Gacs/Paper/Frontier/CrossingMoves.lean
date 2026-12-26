module

public import Gacs.Paper.Frontier.CrossingProcess

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Crossing
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1200000

variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ} {o : ℤ} {lo hi u t w : Time}
    {i k pivot : ℕ} {r : Fin 3}


open Live.TailRails
variable {s : Level}

theorem restrict {x y y' : Thread} {k : ℕ} (b : Bool)
    (agree : ∀ i < Live.Ribbon.count, y i = y' i)
    (step : life s k b x y') : life s k b x y := by
  have co : combined y b = combined y' b := by
    funext r
    rw [combined,combined,agree _ (by cases b <;> decide),
      agree _ (by fin_cases r <;> cases b <;> decide)]
  have ch : checks y b = checks y' b := by
    funext r
    exact agree _ (by fin_cases r <;> cases b <;> decide)
  have vo : pulses y b = pulses y' b := by
    funext r
    exact agree _ (by fin_cases r <;> cases b <;> decide)
  have ho : held y b = held y' b := agree _ (by cases b <;> decide)
  unfold life
  rw [co,ch,vo,ho]
  exact step

variable {x y : j.L.S}
    (paid : Ten.allowed j.M.L j.M.Tr x y)
    (member : (j.cell x).2.kind = .member)
    (still : (j.cell y).2.kind = .member)
    (early : (j.cell x).2.core.val.age.val < j.s.U-1)

include paid member still early
theorem activeMove (bit : Bool)
    (start : first j.s ≤ (j.cell x).2.core.val.age.val)
    (kept : tag false (Caller.bank a.frame j.n x).votes.order) :
    life j.s (j.cell x).2.core.val.age.val bit
      (Caller.bank a.frame j.n x).narrow (Caller.bank a.frame j.n y).narrow := by
  have openNow : (j.cell y).2.kind.live := by rw [still];decide
  rcases lt_or_ge (j.cell x).2.core.val.age.val j.s.growing with before|late
  · obtain ⟨cfg,I,march,mode,setup,live,germ,_,age,old,rows⟩ :=
      actual a j paid openNow member early
    apply restrict _ rows
    rw [←old,←age]
    by_cases test : I.center.head.age < commitAt j.s
    · exact Crossing.inside live setup march bit (age.symm ▸ start) test
    have h : I.center.old.votes.order % 4 ≠ 1 := by
      rw [old]
      change 2 ≤ _ % 4 at kept
      omega
    exact Crossing.ending live germ mode setup march bit h (le_of_not_gt test) (age.symm ▸ before)
  have bill := funded a j
  have bound := relative j.s
  have done : commitAt j.s + j.s.Q < j.s.growing := bill
  unfold life
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right
    (show ¬ (j.cell x).2.core.val.age.val < doneAt j.s by omega)]
  exact ((Caller.rails a j paid openNow).idle member (Or.inr late) (Or.inl early.ne) bit).2

theorem wipeMove (bit : Bool)
    (start : j.s.process ≤ (j.cell x).2.core.val.age.val)
    (place : (j.cell x).2.core.val.addr.val.toNat < j.s.Q)
    (gone : tag true (Caller.bank a.frame j.n x).votes.order) :
    held (Caller.bank a.frame j.n y).narrow bit = held (Caller.bank a.frame j.n x).narrow bit := by
  have openNow : (j.cell y).2.kind.live := by rw [still];decide
  rcases lt_or_ge (j.cell x).2.core.val.age.val j.s.growing with before|late
  · obtain ⟨cfg,I,march,mode,setup,live,germ,pitch,age,old,rows⟩ :=
      actual a j paid openNow member early
    have erased : I.center.old.votes.order % 4 = 1 := by rw [old]; exact gone
    have action := Crossing.reset (s:=j.s) live germ mode setup a.scale
      (by rwa [pitch]) march bit erased (by rwa [age]) (by rwa [age])
    rw [old] at action
    exact (rows _ (by cases bit <;> decide)).trans action
  exact ((Caller.rails a j paid openNow).idle member (Or.inr late) (Or.inl early.ne) bit).2

end
end Gacs.Paper.Frontier.WorkBand.Crossing
