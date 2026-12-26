module

public import Gacs.Paper.Frontier.BankMargin

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Banks
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity Stage Stage.Ballot
open scoped Classical Template.Eval
noncomputable section
set_option maxRecDepth 3800
set_option maxHeartbeats 1100000

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ) {o : ℤ} {lo hi t v q : Time}
    {i k pivot : ℕ} {r : Fin 3}

open Loading.Serving Pulse Pulse.BusRun
open scoped Control
variable (b : Stretch j o lo hi pivot)
variable {d e n u z l : ℕ}
open Parity.Height Cycle.Deposit

open Live.Protection
variable {s : Level} {x : Ten.Input j.U.S}

/-- The two ordinary inputs, the two copied inputs, and the three destinations. -/
def guardedPin (k : ℕ) :=
  (8 ≤ k ∧ k < 16) ∨ (108 ≤ k ∧ k < 112) ∨ (58 ≤ k ∧ k < 60)
def external (k : ℕ) := (8 ≤ k ∧ k < 16) ∨ 110 ≤ k ∧ k < 112

theorem freeKey (h : guardedPin k) : own k := by unfold guardedPin at h;unfold own;omega

theorem wirePlain (h : external k) : clearAt copyPair k := by
  have n : ∀ a, a = 58 ∨ a = 59 ∨ a = 108 ∨ a = 109 → k ≠ a := by
    unfold external at h;omega
  have off {p : ℕ} (b : Bool) (w : p = Slot.buffer ∨ p = markedSlot) : k ≠ Slot.box p b :=
    n _ (by rcases w with rfl|rfl <;> cases b <;> decide)
  refine ⟨rfl,rfl,?_⟩
  simp only [copyPair,Orders.pair,Orders.take,Orders.act,ite_eq_right (off _ (.inl rfl)),
    ite_eq_right (off _ (.inr rfl))]

theorem onceQuiet (scale : Scale s.plan n) (on : i < s.Q) (h : guardedPin k)
    (paste : external k ∨ duplex s r ≤ d)
    (away : Warp.away k (Slot.vote r.val)) :
    clearAt (routeAt s r d i) k := by
  unfold routeAt
  split
  · exact ⟨rfl,rfl,rfl⟩
  split
  next l => exact wirePlain (paste.resolve_right l.not_ge)
  split
  · exact ⟨rfl,rfl,rfl⟩
  split
  · exact Recover.Receiver.quietOrderAt
      (u:=⟨s,i,_,.complement,true,whole Slot.buffer,whole resultSlot⟩)
      ⟨rfl,rfl,by change Slot.buffer < 30;decide,by change resultSlot < 30;decide⟩
      (by unfold guardedPin at h;unfold Recover.Tree.Reserved;omega)
      (by change k ≠ 50;unfold guardedPin at h;omega)
  split
  · unfold wipeRest
    split
    · exact ⟨rfl,rfl,rfl⟩
    have e : k ≠ Slot.box resultSlot false := by change k ≠ 50;unfold guardedPin at h;omega
    have f : k ≠ Slot.box resultSlot true := by change k ≠ 51;unfold guardedPin at h;omega
    exact ⟨rfl,rfl,by simp only [Orders.constant,Orders.act,ite_eq_right e,ite_eq_right f]⟩
  exact cleanPrint s r _ i scale on away

theorem lateQuiet (s : Level) (i : ℕ) (l : Crossing.first s ≤ d) (h : d ≤ Crossing.tallyAt s)
    (key : guardedPin k) : clearAt (Banks.branch s i d) k := by
  have eq : Crossing.first s = opened s + 3*spanOf s := rfl
  have lim := Crossing.relative s
  have q := (stages s).1
  have out : ¬ d-opened s < 3*(visit s i).passCost := by
    change ¬ d-opened s < 3*spanOf s;omega
  have last : d-opened s + (visit s i).s.Q < cut (visit s i) := by
    change d-opened s + s.Q < 3*spanOf s + 120*s.Q;omega
  unfold Banks.branch Protection.branch
  unfold opened at out last
  rw [ite_eq_right out]
  split
  · exact ⟨rfl,rfl,rfl⟩
  refine ⟨rfl,rfl,?_⟩
  have off (r : ℕ) (d : r < 3) (b : Bool) : k ≠ Slot.box (Slot.check r) b := by
    unfold guardedPin at key
    unfold Slot.box Slot.check
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  simp only [Protection.tally,combineOne,Orders.act,ite_eq_right (off 0 (by decide) _),ite_eq_right (off 1 (by decide) _),
    ite_eq_right (off 2 (by decide) _)]

theorem skipOther (k : ℕ) (h : k < 10 ∨ 16 ≤ k) (key : guardedPin k) (r : Fin 3) :
    Warp.away k (Slot.vote r.val) := by
  unfold guardedPin at key
  unfold Warp.away Live.low Live.high Slot.box Slot.vote Systematic.relay Slot.work
  simp only [Bool.toNat_false,Bool.toNat_true]
  omega

include b in
theorem unbroken (on : i < j.s.Q) (key : guardedPin k) (day : opened j.s ≤ n)
    (last : e ≤ Crossing.tallyAt j.s + 1)
    (skip : ∀ r : Fin 3, n < leave j.s r →
      (external k ∨ duplex j.s r ≤ n) ∧ Warp.away k (Slot.vote r.val)) :
    Loading.Serving.fixed j o lo hi i n e (Loading.Serving.pin j k) := by
  intro q v l h call first stop
  have xx := (sequence j.s 0).full
  apply unchangedAt a j (late a j b on l h call (day.trans first) (by omega)) (freeKey key)
  rcases lt_or_ge (heightAt j o i q) (Crossing.first j.s) with early|done
  · obtain ⟨r,u,w⟩ := available _ (day.trans first) early
    rw [running u w,dispatch u]
    have p := skip r (first.trans_lt w)
    exact onceQuiet a.scale on key (p.1.imp_right (fun q => q.trans first)) p.2
  exact lateQuiet _ _ done (by omega) key

end
end Gacs.Paper.Frontier.WorkBand.Banks
