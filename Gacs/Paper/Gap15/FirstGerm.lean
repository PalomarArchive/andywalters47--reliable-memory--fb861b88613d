module

public import Gacs.Paper.Gap15.SingleIsland
public import Gacs.Paper.S17.RimConflict
public import Gacs.Paper.Frontier.Prelude

/-! G → F. Start-up for handover. A first full member row needs time for at least one cut or a remote donor. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {i k : ℕ}

open Control

/-- In the backwards cone from a clean first observation every
live letter is still a germ, with bounded age. Dormant letters need
not have valid ages or clean counters for this implication. -/
def FirstGerm (n : ℕ) (x : Control.D s) :=
  x.kind.live → x.kind = .germ ∧ x.core.val.age.val ≤ n

/-- At one step, only the two actual adjacent inputs can
supply age. The control table excludes a non-germ donor from
a germ and a non-germ conversion before the end of a period. -/
theorem first_step {v : Ten.Input (Control.S s)} {x : Control.D s} {n : ℕ}
    (act : Control.Follows v x) (seen : v.center.2.kind ≠ .vac)
    (base : FirstGerm n v.center.2)
    (side : ∀ i, v.adjacent i = true → FirstGerm n (v.side i).2)
    (room : n+1 < s.U) : FirstGerm (n+1) x := by
  intro live
  by_cases l : v.center.2.kind.live
  · obtain ⟨g,b⟩ := base l
    rcases (act.survivor l live).2 with ⟨_,keep⟩|⟨cut,_⟩
    · have eq : x.core.val.toHead = (change v).core.val.toHead := act.head live.1
      rw [keep] at eq
      have k := congrArg Head.kind eq
      have a := congrArg Head.age eq
      change x.core.val.age = ageOut v at a
      refine ⟨k.trans g,?_⟩
      rw [a]
      exact (age_limit (i:=v) (fun z => by rw [g] at z;contradiction)).trans (by omega)
    have end₀ : v.center.2.core.val.age.val = s.U-1 := cut.1
    omega
  have q : v.center.2.kind = .latent := by_contradiction (fun h => l ⟨seen,h⟩)
  have germ : x.kind = .germ := by
    by_contra other
    obtain ⟨i,k,w,_,_,move,_,valid,eq⟩ := act.nongerm q live other
    have adj := ((animate_iff _ _).mp move).2.2
    have donor := side i adj valid.2.1
    have result := (valid.2.2.1).mpr donor.1
    exact other ((congrArg (fun c => c.kind) eq).trans result)
  refine ⟨germ,?_⟩
  rcases act.germ q germ with start|⟨i,w,m,source,_,write⟩
  · have age : x.core.val.age.val = 0 := congrArg (fun h => h.age.val) start
    omega
  have g : (v.side i).2.kind.live := by
    change (v.side i).2.kind = .germ at source
    rw [source];trivial
  have donor := side i (((animate_iff _ _).mp m.2).2.2) g
  have age : x.core.val.age.val = (v.side i).2.core.val.age.val :=
    congrArg (fun c => c.age.val) write
  exact age.le.trans (donor.2.trans (Nat.le_succ _))

end
end Gacs.Paper.Frontier
