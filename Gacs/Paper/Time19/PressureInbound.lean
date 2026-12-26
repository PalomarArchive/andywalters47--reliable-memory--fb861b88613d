module

public import Gacs.Paper.Time19.PressureColorStable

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
variable {s : Level} {i : Input (Control.S s)} {d : D s} {r : Bool}
theorem inwardStep {a : Cell s} (step : Follows i d) (on : d.kind = .germ)
    (offer : d.sprout.wish (!r) = .germ) (position : d.core.val.addr.val = a.addr.val+sign r) :
    outward a (!r) := by
  have wants := step.germWants on (!r) offer
  have go : (!r) = outwardAttempt i.center.2.sprout := wants.2.2.2.2.2.2.2.1
  rw [(captured step wants.1 on).1] at position
  unfold outwardAttempt at go
  split at go
  · rename_i h
    change i.center.2.core.val.addr.val = center s at h
    cases r <;> simp [outward,sign] at position ⊢ <;> omega
  change (!r) = decide (center s < i.center.2.core.val.addr.val) at go
  cases r <;> simp [outward,sign] at go position ⊢ <;> omega

variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem besideGuard (space : near (installed g).plan e.j.n e.x (body e.j c i.val))
    (h : k.val = i.val+sign r) : coreGuard (installed g).plan e.j.n e.x (body e.j c k.val) := by
  have big : 0 < e.j.s.B ∧ (e.j.s.B:ℤ) ≤ big (installed g).plan e.j.n := by
    have q : 1 ≤ e.j.s.Q := by have := (stages e.j.s).1; omega
    refine ⟨(limits e.j.s).2.1,?_⟩
    change (e.j.s.B:ℤ) ≤ (e.j.s.B*e.j.s.Q:ℕ)
    exact_mod_cast Nat.le_mul_of_pos_right _ q
  unfold near at space
  unfold coreGuard body at *
  rw [abs_le,h]
  cases r <;> simp only [sign] <;> constructor <;> simp <;> nlinarith

/-- A cell woken by the offer of a neighbour lies off the centre. -/
theorem wokenOff (seed : Seeded) (endAt : t ≤ e.stop)
    (space : near (installed g).plan e.j.n e.x (body e.j c i.val)) (before : q ≤ t)
    (place : k.val = i.val+sign r) (was : markedAt e (body e.j c k.val) k.val q)
    (bid : (col e.j c k.val q).sprout.wish (!r) = .germ) : i.val ≠ center e.j.s := by
  obtain ⟨_,_,_,_,step⟩ := priorHere (seed g e.j) (besideGuard space place) (before.trans endAt)
    (by change (col e.j c k.val q).kind.live;rw [show (col e.j c k.val q).kind = .germ from was.1];decide)
  intro mid
  have face := inwardStep (a:={(col e.j c k.val q).core.val with addr := i}) step was.1 (r:=r) bid
    (was.2.trans place)
  have face : if !r then center e.j.s < i.val else i.val < center e.j.s := face
  cases r <;> simp at face <;> omega

theorem donorCloser (seed : Seeded) (endAt : t ≤ e.stop) (clear : steady e c t)
    (live : stands e c i t) (read : Follows (atCol e.j c i.val q) (col e.j c i.val t))
    (was : (col e.j c i.val q).kind = .latent) (hist : Step e (body e.j c i.val) q t) (off : i.val ≠ center e.j.s) :
    ∃ k r, closer e c i k r t := by
  have before := hist.lt.le
  let v := atCol e.j c i.val q
  rcases read.germ was live.on with fresh|⟨r,z,terms,src,pos,copy⟩
  · have h : (col e.j c i.val t).core.val.addr.val = center e.j.s :=
      congrArg (fun x => x.addr.val) fresh
    exact (off (live.addr.symm.trans h)).elim
  let k := (v.side r).2.core.val.addr
  have label : (col e.j c i.val t).core.val.addr = z := congrArg (fun x => x.addr) copy
  have place : k.val = i.val+sign r := by rw [←live.addr,label];exact pos
  have see := ((animate_iff _ _).mp terms.2).2.2
  have atK := sameRootSide (i:=i) (j:=e.j) (c:=c) (r:=r) (q:=q) see place
  change col e.j c k.val q = (v.side r).2 at atK
  have germ : (col e.j c k.val q).kind = .germ := by rw [atK];exact src
  have old : stands e c k q := hist.source live ⟨germ,by
    change (col e.j c k.val q).core.val.addr.val = k.val
    rw [atK]⟩ place off
  have space := (clear k q before old).1
  have own := clear.stay seed endAt old before le_rfl
  refine ⟨k,r,?_,place,own,?_⟩
  · obtain ⟨_,_,_,_,step⟩ := priorHere (seed g e.j) (nearGuard space) (before.trans endAt)
      (by change (col e.j c k.val q).kind.live;rw [germ];decide)
    apply inwardStep step germ (r:=r)
    · change (col e.j c k.val q).sprout.wish (!r) = .germ
      rw [atK];exact terms.1.2.2
    change (col e.j c k.val q).core.val.addr.val = _
    rw [old.addr,live.addr,place]
  · rw [←colorStable seed g e c t endAt clear k q old before,atK]
    exact congrArg (fun x => x.color) copy

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
