module

public import Gacs.Paper.Uniform.LiveEntryPins

/-! §19.5. One projected low data bit follows exactly the
information-thread passes. No assumption on old scratch
values or on the phase of the adjacent column. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.Recover
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


theorem pinStable {w : ℕ} {u z : ℕ → Strong.Word w} {q : Task}
    (m : Moves q u z) (j : Fin w) (hk : needed k)
    (e : ∀ b, k = 2*b → watches b → readsAs q b .keep) :
    pinsAt z j k = pinsAt u j k := by
  by_cases h : real k
  · have eq : 2*(k/2) = k := by unfold real at h;omega
    have r : watches (k/2) := ⟨by unfold real at h;omega,by rw [eq];exact hk.1⟩
    rw [pinsAt,ite_eq_left h,pinsAt,ite_eq_left h,m.keep _ r (e _ eq.symm r)]
  rw [pinsAt,ite_eq_right h,pinsAt,ite_eq_right h]

theorem copyLow (v : Visit) (on : Bool) (e : a < 22) (g : b < 22)
    (out : watch (2*b)) (t : ℕ) :
    Models (v.comp on a b t) (Systematic.transfer (2*a) (2*b)) := by
  intro w u z m j k hk
  have act := direct v on a b t (by omega)
  by_cases h : k = 2*b
  · subst k
    have value := m.copy b a ⟨g,out⟩ e
      (show readsAs _ _ (copyAct a) by simpa [Repair.modify] using fromInstall act b)
    rw [Systematic.transfer,ite_eq_left rfl,lowPin _ _ e,lowPin _ _ g,value]
  rw [Systematic.transfer,ite_eq_right h]
  exact pinStable m _ hk (fun l eq _ => by
    have n : l ≠ b := by omega
    simpa only [Repair.modify,ite_eq_right n] using fromInstall act l)

theorem voteLow (h : b ≤ 3) :
    Models (tally b (Slot.check 0)) (tallyInto b) := by
  intro w u z m j k hk
  have op := installs_vote b (Slot.check 0)
  by_cases e : k = 2*b
  · subst k
    have eq := m.tally b ⟨by omega,hk.1⟩
      (show readsAs _ _ (voteAct 19) by
        simpa only [Repair.modify,ite_true,Slot.check] using fromInstall op b) j
    change pinsAt z j (2*b) = tallyInto b (pinsAt u j) (2*b)
    rw [lowPin _ _ (by omega),tallyInto,ite_eq_left rfl]
    rw [show 38 = 2*19 by rfl, show 40 = 2*20 by rfl, show 42 = 2*21 by rfl,
      lowPin _ _ (by decide), lowPin _ _ (by decide), lowPin _ _ (by decide)]
    exact eq
  rw [tallyInto,ite_eq_right e]
  exact pinStable m _ hk (fun t eq _ => by
    have n : t ≠ b := by omega
    simpa only [Repair.modify,ite_eq_right n] using fromInstall op t)

theorem gapJob (v : Visit) (side : Bool) (t : ℕ) :
    Models (v.work (.adjacent side) true (.adjacency side) (.adjArgument side) t)
      (Systematic.transfer (Ribbon.adj side) (Ribbon.arg side)) := by
  intro w u z m j k hk
  by_cases h : k = Ribbon.arg side
  · rw [Systematic.transfer,ite_eq_left h,h,pinsAt,ite_eq_right
      (show ¬real (Ribbon.arg side) by unfold real;cases side <;> decide),
      pinsAt,ite_eq_right (show ¬real (Ribbon.adj side) by unfold real;cases side <;> decide)]
  rw [Systematic.transfer,ite_eq_right h]
  apply pinStable m _ hk
  intro a _ _
  cases side <;> exact ⟨rfl, fun _ l _ p => ⟨l,p⟩⟩

theorem noOutput (v : Visit) (name : Scope) (source : Track) (t : ℕ)
    (scope : name.number = 5 ∨ name.number = 6)
    (notInner : b ≠ Slot.inner false ∧ b ≠ Slot.inner true)
    (small : ¬watches b) :
    Models (v.work name false source (whole b) t) id := by
  apply skipped
  intro k hk
  refine ⟨rfl,fun o l _ e => ⟨l,?_⟩⟩
  let r : Need := ⟨v.s,v.addr,t,name,false,source,whole b⟩
  have eq : (wires r).wide = ({} : Orders).constant b false := by
    have no : ¬ name.number ≤ 2 := by omega
    simp only [wires,ribbon,r,whole,Track.slot,ite_eq_right (not_or.mpr notInner),
      ite_eq_right no,ite_eq_left scope]
  change Mail.code (Live.merge o (wires r).wide) k false = _
  have ne : k ≠ b := fun y => small (y ▸ hk)
  rw [eq]
  simp only [Mail.code,Live.merge,Orders.constant,Orders.act,Mail.equality,ne,false_and,ite_false]
  exact e


end
end Gacs.Paper.Uniform.Live.Systematic.Recover
