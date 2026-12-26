module

public import Gacs.Paper.S17.LastAnimation

/-! G → 16.3. An actual receipt either keeps its one-unit debit or pays for delayed release on that very lifetime. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

/-- Stop the tests at a preceding donor observation. -/
theorem Column.short (c : Column A x a b) (l : t ≤ b) : Column A x a t :=
  ⟨c.ground,c.width,c.low,c.high,c.ready,
    fun _ e => c.check _ ⟨e.1,e.2.trans l⟩,fun _ _ e => c.other _ _ ⟨e.1,e.2.trans l⟩⟩

namespace Taken
variable (e : Taken A x a b o u v j)
include e

/-- The sampled giver has exactly the recipient's origin
and is a live member. -/
theorem parent (rights : Table A) (c : Column A x a b) :
    belonging A o (Gap15.near A x j) u := by
  have child := e.kept v ⟨le_rfl,e.latest⟩
  have q := e.grant.copy rights c.width
  exact ⟨q.2.1.trans child.1,q.2.2.1.trans child.2⟩

/-- The receipt lasts without losing its occupied place. -/
theorem interval (c : Column A x a b) : Occupation A x v b := by
  refine ⟨c.ground,e.change,e.latest,?_,?_⟩
  · intro z hz
    have live : (atCell A ⟨x,z⟩).kind.live := by rw [(e.kept z hz).2]; trivial
    exact (c.ground.letters _ live).1
  intro z hz sw
  have before := e.first.trans_le (le_self_add.trans e.read)
  exact arm_self A.M (c.check z ⟨before.trans hz.1,hz.2⟩ sw).2

/-- A discharge costs the actual clear delay in lower dwells.
If that time has not passed the final count charges the grant. -/
theorem price (c : Column A x a b) (d : Protocol p) (clock : ClearClock p q) :
    loadAt p ⟨x,b⟩ = loadAt p ⟨Gap15.near A x j,u⟩ + 1 ∨ v+(q:Time)*s.low ≤ b := by
  have k := (e.kept v ⟨le_rfl,e.latest⟩).2
  have read := e.grant.issued k d.heal
  have reset := clock.birth _ _ e.grant.1 read.1 k
  have live (w : Time) (l : w ∈ Set.Icc v b) : (A.F (A.h x w)).kind.live := by
    have on : (A.F (A.h x w)).kind = .member := (e.kept w l).2
    rw [on]; trivial
  have y := (e.interval c).retention (k := q) (fun z => (p.repair z).healing)
    (fun z => (clock.wait z).val) (by rw [reset]; exact le_rfl)
    (fun _ h _ g l => clock.step l (live _ h) (live _ g))
  rw [c.low] at y
  exact y.imp (fun m => (congrArg Fin.val m).trans read.2.2.2.2) id

end Taken

/-- A physical Healing value is always at most the arm length. -/
theorem load_bound (p : Gap15.Fields A) (z : Event) : loadAt p z ≤ healSpan :=
  Nat.lt_succ_iff.mp (p.repair (A.h z.x z.t)).healing.isLt

end
end Gacs.Paper.Seventeen.Locus
