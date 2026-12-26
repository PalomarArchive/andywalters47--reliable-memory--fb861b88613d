module

public import Gacs.Paper.Uniform.LiveLegDest
public import Gacs.Paper.Uniform.LiveSeparation
public import Gacs.Paper.Uniform.LiveSystematic
public import Gacs.Paper.Uniform.LiveMailBanks

/-! §19.11. Five kinds of Process register matter for the
narrow header. An ordinary bulk action, including a copy via
a temporary buffer, leaves all seven low bits unchanged. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve
open scoped Classical
noncomputable section

namespace Proc


def test (k : ℕ) := saved k ∨ k = randOut ∨ k = low resultSlot ∨ ∃ r : Fin 3, k = low (Slot.vote r.val)
def spares (o : Orders) := ∀ j, saved j → action o j = Mail.idle
def unchanged (f : Orders → Orders) := ∀ o, spares o → spares (f o)

def base (q : Task) (advance : Bool) (s : Level) (z : Ten.Input View) (o : Orders) :=
  (carrying s z q.leg (q.assign o) advance).2

def run (q : Task) (advance : Bool) (s : Level) (z : Ten.Input View) (o : Orders) (u : Bool → Bool) :=
  let a := base q advance s z o
  weave z (visible (narrowRow a ((q.pending.map wires).getD {}) q.pending) u)

def acts (q : Task) (f : Thread → Thread) :=
  ∀ advance s z o u, spares o → ∀ k, test k → run q advance s z o u k = f z.center.old.narrow k

theorem small {k : ℕ} (h : test k) : k < Ribbon.count ∧ Ribbon.stored k = true := by
  have e : k < Slot.boxes := by
    unfold test saved randOut drawSlot low Slot.box resultSlot Slot.plUpdate Slot.work Slot.boxes at *
    rcases h with h|h|h|⟨r,h⟩
    · omega
    · omega
    · simp only [Bool.toNat_false] at h;omega
    simp only [Slot.vote,Bool.toNat_false] at h;omega
  exact ⟨by unfold Slot.boxes at e;unfold Ribbon.count;omega,decide_eq_true (Or.inl e)⟩

theorem hidden {k : ℕ} (h : test k) (m : ¬saved k) : sharedSlot k = false := by
  rcases h with e|e|e|⟨r,e⟩
  · exact (m e).elim
  · subst k; decide
  · subst k; decide
  subst k; fin_cases r <;> decide

theorem standby (o : Orders) (y : spares o) (k : ℕ) (h : test k) :
    action (mirror o) k = Mail.idle := by
  by_cases a : saved k
  · simp only [action,mirror]
    split
    · exact y _ a
    rfl
  simp only [action,mirror,hidden h a,Bool.false_eq_true,ite_false];rfl

theorem agrees (b : Ten.Input View) (o : Orders) (u : Bool → Bool)
    (k : ℕ) (h : test k) (q : action (mirror o) k = Mail.idle) :
    weave b (visible (merge (mirror o) {}) u) k = b.center.old.narrow k := by
  have l : (mirror o).move k = none := congrArg Prod.fst q
  have r : (mirror o).action k = .keep := congrArg Prod.snd q
  simp [weave,visible,merge,l,r,(small h).2,actBit,screen]
  intro _; rfl

theorem plain (q : Task) (legs : safe q.leg) (old : unchanged q.assign)
    (bulk : bulkOnly q.pending) : acts q id := by
  intro advance s b o u ho k h
  have rest : spares (base q advance s b o) := fun j m =>
    (courier (q.assign o) s b _ advance (legs j m)).trans (old _ ho _ m)
  have pause := agrees b (base q advance s b o) u k h (standby _ rest k h)
  unfold run
  cases e : q.pending with
  | none => exact pause
  | some n =>
    rw [e] at bulk
    obtain ⟨j,x⟩ := bulk
    simp only [narrowRow,Option.map_some,Option.getD_some,scalarJob,x]
    exact pause

theorem rest : acts blank id :=
  plain _ empty (fun _ h => h) trivial

theorem travel {l : Option Leg} (h : safe l) : acts (copy l) id :=
  plain _ h (fun _ e => e) trivial

theorem spare {f : Orders → Orders} (h : unchanged f) : acts (assign f) id :=
  plain _ empty h trivial

theorem packed (v : Visit) (r : Bool) (a b : Track) (n : ℕ) :
    acts (v.payload r a b n) id :=
  plain _ empty (fun _ e => e) ⟨_,rfl⟩

end Proc

end
end Gacs.Paper.Uniform.Live.Systematic
