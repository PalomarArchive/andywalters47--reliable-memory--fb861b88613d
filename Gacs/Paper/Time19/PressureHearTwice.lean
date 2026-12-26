module

public import Gacs.Paper.Time19.PressureSplitCause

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
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

def ready (e : Round g) (c : ℤ) (i : Address e.j.s) (q : Time) :=
  mayMarch (cells (atCol e.j c i.val q))

theorem hearTwice (seed : Seeded) (cap : q ≤ e.stop) (clear : steady e c q)
    (st : stands e c i q) (now : stands e c i t)
    (act : Follows (atCol e.j c i.val q) (col e.j c i.val t)) :
    datedAge e c i t = datedAge e c i q ∨
    (datedAge e c i t ≤ datedAge e c i q + 1 ∧ ready e c i q ∧
      ∃ u, Probe e c i q u ∧ ready e c i u ∧ datedAge e c i u = datedAge e c i q) := by
  let v := atCol e.j c i.val q
  let w := v.center.2.marchWait
  have age := (marchData act st.on now.on).1
  by_cases same : (march (cells v) w).1 = (cells v).center
  · rw [same] at age
    exact .inl (congrArg Fin.val age)
  obtain ⟨due,ok⟩ := (Thirteen.moves _ _).mp same
  refine .inr ⟨?_,ok,marchBack seed g e c q cap clear i st due ok⟩
  have bound := advance (i:=v) st.on
  rw [←(readout act st.on now.on).2.1] at bound
  exact bound

theorem ready.sibling {s : Level} {a : Input (Control.S s)} {x : Cell s}
    (allow : mayMarch (cells a)) (on : a.center.2.kind = .germ) (adj : a.adjacent r = true) (src : (a.side r).2.core.val = x)
    (linked : siblings a.center.2.core.val x r) :
    siblings (plus a.center.2.core.val) x r := by
  have side : (cells a).side r = x := src
  have old : siblings (cells a).center ((cells a).side r) r := by rw [side];exact linked
  have after := allow.2.2 r adj old
  rw [side] at after
  exact after.resolve_right fun hp => Kind.noConfusion (on.symm.trans hp.1)

theorem ready.child (ok : ready e c i q) (clear : steady e c q) (cap : q ≤ e.stop)
    (close : closer e c i k r q) (st : stands e c i q)
    (layer : inStep e c i k q) (good : concord e c i k q) :
    datedAge e c i q + 1 ≤ datedAge e c k q := by
  obtain ⟨side,see⟩ := st.next close.2.2.1 (clear i q le_rfl st).1 cap close.2.1
  have see := see close.2.2.2
  have paired := ready.sibling ok st.on see (congrArg (fun x => x.core.val) side)
    (good.link close st layer)
  exact (plus_age ok.2.1).1.symm.trans_le ((layerMoves (r:=r) (close.distance st) layer).1
    ok.2.1 paired)

theorem ready.parent (ok : ready e c k q) (clear : steady e c q) (cap : q ≤ e.stop)
    (close : closer e c i k r q) (st : stands e c i q)
    (layer : inStep e c i k q) (good : concord e c i k q) :
    datedAge e c k q + 1 ≤ datedAge e c i q + 1 := by
  have parent := close.2.2.1
  have pos : i.val = k.val + sign (!r) := by rw [reverse_sign,close.2.1];ring
  obtain ⟨side,see⟩ := parent.next st (clear k q le_rfl parent).1 cap pos
  have see := see close.2.2.2.symm
  have paired := ready.sibling ok parent.on see (congrArg (fun x => x.core.val) side)
    (Thirteen.swap _ _ _ (good.link close st layer))
  exact (plus_age ok.2.1).1.symm.trans_le ((layerMoves (r:=r) (close.distance st) layer).2
    ok.2.1 paired)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
