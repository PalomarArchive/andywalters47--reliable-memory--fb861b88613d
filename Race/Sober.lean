module

public import Race.Late

/-! §18.4. The mark of 18.4 is set on members only. A germ starts without it and keeps its record, so no germ near the
round is marked. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
namespace Ripe
variable {g : Goal} {e : Round g} {c : ℤ} {i k l : Address e.j.s} {r : Bool} {q t v : Time} {a n : ℕ}

theorem germDoom {s : Level} {i : Input (Control.S s)} {d : D s} (step : Follows i d) (old : i.center.2.kind = .germ)
    (on : d.kind = .germ) : d.core.val.doomed = i.center.2.core.val.doomed := by
  have alive : i.center.2.kind.live := by simp [old,Kind.live]
  have live : d.kind.live := by simp [on,Kind.live]
  have keep : change i = proceed i d.death := by
    rcases (step.survivor alive live).2 with e|⟨_,_,e⟩
    · exact e.2
    have new := step.kind.symm.trans on
    rw [e] at new
    exact (Kind.noConfusion new)
  obtain ⟨r,eq⟩ := step.on live.1
  rw [eq,put_core,keep]
  have no : ¬i.center.2.kind = .member := fun h => Kind.noConfusion (old.symm.trans h)
  change (if Control.decision i then _ else headDoom i) = _
  have off : ¬doomPhase s (cells i).center.age.val := fun bad => by have := bad.2.1; have := bad.2.2; have := (stages s).1; omega
  rw [ite_eq_right (fun h => no h.2.2),headDoom,ite_eq_right off,ite_eq_right (fun h => no h.1)]
  rfl

theorem sober (seed : Seeded) (space : farBand e.j.s e.x c 0) (cap : t ≤ byFinish (installed g).plan e.j.n) (on : here e c i t) :
    (col e.j c i.val t).core.val.doomed = false := by
  suffices ∀ m : ℕ, ∀ t : Time, ⌊t⌋₊ = m → t ≤ byFinish (installed g).plan e.j.n → ∀ i : Address e.j.s, here e c i t →
      (col e.j c i.val t).core.val.doomed = false from this _ t rfl cap i on
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t date cap i on
    have live : (col e.j c i.val t).kind.live := by rw [show (col e.j c i.val t).kind = .germ from on.1]; decide
    obtain ⟨q,z,older,lag,_,_,_,there,act⟩ := priorWide (seed g e.j) e.waiting.1 space cap live
    have early : q ≤ t := le_self_add.trans lag
    rcases previousKind act (((installed g).present _ _).mp there) on.1 with old|born
    · have was : here e c i q := ⟨old,(congrArg Subtype.val (captured act old on.1).1).symm.trans on.2⟩
      have clean := ih _ (older.trans_eq date) q rfl (early.trans cap) i was
      exact (germDoom act old on.1).trans clean
    rcases act.germ born on.1 with fresh|⟨r,b,terms,src,pos,copy⟩
    · exact congrArg (fun x => x.doomed) fresh
    have see := ((animate_iff _ _).mp terms.2).2.2
    have ad : (col e.j c i.val t).core.val.addr = b := congrArg (fun x => x.addr) copy
    have place : ((atCol e.j c i.val q).side r).2.core.val.addr.val = i.val + sign r := by
      have : b.val = i.val := (congrArg Subtype.val ad).symm.trans on.2
      exact pos.trans (by rw [this])
    have same := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) see place
    have mark : (col e.j c i.val t).core.val.doomed = ((atCol e.j c i.val q).side r).2.core.val.doomed := congrArg (fun x => x.doomed) copy
    have germ : ((atCol e.j c i.val q).side r).2.kind = .germ := src
    generalize kk : ((atCol e.j c i.val q).side r).2.core.val.addr = k at same
    rw [←same] at mark germ kk
    exact mark.trans (ih _ (older.trans_eq date) q rfl (early.trans cap) k ⟨germ,congrArg Subtype.val kk⟩)
#print axioms sober

end Ripe
end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
