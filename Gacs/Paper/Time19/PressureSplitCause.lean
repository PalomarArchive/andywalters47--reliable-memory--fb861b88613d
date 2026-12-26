module

public import Gacs.Paper.Time19.PressureParentFlag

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

def concord (e : Round g) (c : ℤ) (i k : Address e.j.s) (b : Time) :=
  gAgree (col e.j c i.val b).core.val (col e.j c k.val b).core.val

theorem splitCause : SplitCause := by
  intro seed g e c b cap clear sizes i k r st close prior bad
  obtain ⟨u,early,_,span,present,act,hist,older⟩ := datedRead seed cap clear st
  obtain ⟨parent,eq⟩ := parentFlag seed cap clear st close prior older hist
    (((installed g).present _ _).mp present) act
  refine ⟨u,early,span,parent,fun same => bad ?_⟩
  intro _ _ grow more
  exact ⟨Classical.byContradiction fun diff => sizes ⟨i,k,r,st,close,grow,more,diff⟩,eq.trans same⟩

theorem oneMatch (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (plain : ∀ t ≤ b, ¬atypical e c t) (st : stands e c i b) (close : closer e c i k r b)
    (prior : earlierPair e c i k r b)
    (old : stands e c i u) (time : u+2*e.j.s.high ≤ b) (hi : b < u+4*e.j.s.high) :
    concord e c i k b ∨ concord e c i k u := by
  by_contra! failed
  have early : u ≤ b := le_self_add.trans time
  have pair := close.back seed clear cap st early old
  have earlier := splitCause seed g e c u (early.trans cap) (clear.earlier early)
    (fun z => plain u early (.inl z)) i k r old pair
    (fun t o l => prior t (o.trans_le (Nat.floor_mono early)) (l.trans early)) failed.2
  have latest := splitCause seed g e c b cap clear
    (fun z => plain b le_rfl (.inl z)) i k r st close prior failed.1
  exact plain b le_rfl (.inr ⟨k,u,close.2.2.1,time,hi,pair.2.2.1,earlier,latest⟩)

theorem concord.link (ok : concord e c i k q)
    (close : closer e c i k r q) (st : stands e c i q) (layer : inStep e c i k q) :
    siblings (col e.j c i.val q).core.val (col e.j c k.val q).core.val r := by
  apply related close st
  rintro ⟨k',r',next,w⟩
  obtain ⟨rfl,rfl⟩ := close.forced next
  obtain ⟨a,b,bad⟩ := w.resolve_left (not_not.mpr layer)
  obtain ⟨x,y⟩ := ok st.on close.2.2.1.on a b
  exact bad.elim (fun h => h x) (fun h => h y)

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
