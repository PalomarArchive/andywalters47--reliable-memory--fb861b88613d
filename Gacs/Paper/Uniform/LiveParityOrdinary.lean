module

public import Gacs.Paper.Uniform.LiveParityFixed

/-! §19.1. Classify all other calls at Compute. At every information or terminal pin the ordinary narrow and broad operations of the parity literal are the projected direct operations. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section


open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open scoped Classical Template.Eval
namespace Warp
open Systematic
variable {v : Visit} {i j t n b k : ℕ}

open Pulse Pulse.BusRun Systematic.Repair
variable {p : Plan} {m : ℕ} {V : Literal p m} {s : Level} {D : Seed s}
    {x : ℤ} {z r : ℕ} {y : Wave.Triple s}

def sibling (o q : Orders) (k : ℕ) := o.move k = q.move k ∧ o.action k = q.action k

def matching (a b : Rows) (k : ℕ) :=
  sibling a.wide b.wide k ∧ sibling a.narrow b.narrow k

private theorem decoding (c : Clock) {u : Need}
    (f : (v.compute c).pending = some u) (y : u.scope = .result ∨ u.scope = .random) :
    u.level = v.s ∧ u.addr = v.addr ∧ u.output = whole u.output.slot := by
  have side (a b : ℕ) (e : (v.legalize a b).pending = some u) : False := by
    unfold Visit.legalize at e
    dsimp only at e
    split at e
    · cases e
    split at e
    · cases e
    split at e <;> cases e <;> rcases y with g|g <;> cases g
  unfold Visit.compute at f
  split at f
  · cases f
  split at f
  · split at f
    · unfold Visit.flags at f
      dsimp only at f
      split_ifs at f <;> first | (cases f;done) | (cases f;rcases y with g|g <;> cases g)
    cases f
  split at f
  · unfold Visit.prepare at f
    dsimp only at f
    split at f
    · exact (side _ _ f).elim
    split at f <;> split at f
    all_goals try (cases f;rcases y with g|g <;> cases g)
    all_goals split at f
    all_goals first | (cases f) | (split at f <;> cases f <;> rcases y with g|g <;> cases g)
  split at f
  · cases f;exact ⟨rfl,rfl,rfl⟩
  split at f
  · cases f;exact ⟨rfl,rfl,rfl⟩
  cases f

theorem oldJobs {U : Need} (q : U.scope = .result ∨ U.scope = .random)
    (l : U.output = whole U.output.slot) (a : away k U.output.slot)
    (hk : Systematic.watch k) :
    clearAt (wires U).wide k ∧ clearAt (wires U).narrow k := by
  have x : k ≠ Systematic.relay := a.2.1
  have p₀ : k ≠ Systematic.randOut := by
    unfold Systematic.watch at hk;unfold Systematic.randOut drawSlot Slot.work; omega
  have jl : k ≠ Slot.box U.output.slot false := a.2.2.1
  have jr : k ≠ Slot.box U.output.slot true := a.2.2.2
  have pt : k ≠ Systematic.pin U.output := by
    rw [l]; simpa [Systematic.pin,whole,Track.number,Track.slot,Slot.box] using jl
  rcases q with e|e <;>
    simp [wires,Systematic.ribbon,e,Scope.number,clearAt,Systematic.broadcast,Systematic.direct,
      Orders.act,x,p₀,pt] <;>
    split <;> simp [Orders.constant,Orders.act,jl,jr]

theorem matchingAt {c : Clock} (a : ordinary (v.compute c)) (pos : Wave.inside v.s v.addr)
    (ok : Height.Scale v.s.plan r) (hk : Systematic.watch k) (U : Need)
    (q : (v.compute c).pending = some U) :
    matching (Syntax.program U) (wires U) k := by
  by_cases e : Syntax.preserve U
  · simp only [Syntax.program,Syntax.broad,Syntax.narrow,ite_eq_left e]
    exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  have w : U.decode ≠ true := fun l => e (.inl l)
  obtain ⟨kz,um⟩ := (a U q).resolve_left w
  obtain ⟨l,rp,ol⟩ := decoding c q kz
  have hp : away k U.output.slot := by
    unfold Systematic.watch at hk
    simp only [away,Systematic.relay,Live.low,Live.high,Slot.box,Bool.toNat_true,
      Bool.toNat_false,Slot.work]
    unfold drawSlot Slot.work at um;omega
  have b := headers U (by rw [l];exact ok : Height.Scale U.level.plan r)
    (by rw [l,rp];unfold Wave.inside at pos;omega) (Or.inr kz)
    (Bool.eq_false_iff.mpr w) (by omega) hp
  have t := oldJobs kz ol hp hk
  exact ⟨⟨b.1.2.1.trans t.1.2.1.symm,b.1.2.2.trans t.1.2.2.symm⟩,
    ⟨b.2.2.1.trans t.2.2.1.symm,b.2.2.2.trans t.2.2.2.symm⟩⟩


end Warp

end
end Gacs.Paper.Uniform.Live.Parity

