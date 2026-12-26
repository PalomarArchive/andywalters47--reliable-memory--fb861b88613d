module

public import Gacs.Paper.S17.Pursuit

/-! G → §15.17. A true member is exposed on any recurring absence, without requiring shared ages or a nonstraddling row. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

open Fifteen Seventeen.Locus

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)
variable {o : ℤ} {m i k : ℕ} {w : Event}

set_option maxRecDepth 4096 in
/-- Inspect the entire physical row on the second missed date.
The anchor is now a member. A live straddling neighbor cannot
be a nonmember because it would have supplied the earlier date. -/
theorem pursuit (f : Gap15.funded j.s)
    (g : Search j.s j.L j.h (Nineteen.place j.s o i) a b)
    (internal : Internal j.s a t b)
    (inside : i < j.s.Q) (late : a+j.s.high < u) (time : u+spanCost j.s 22 ≤ t)
    (prior : ¬atIndex j.r j.h o i u) (miss : ¬atIndex j.r j.h o i t)
    (chain : Precursory j.A a o (Nineteen.place j.s o i) t b m w k) :
    ∃ e : Pursuit j.A o (Nineteen.place j.s o i) a t b,
      e.root = w ∧ e.k = k ∧ ¬away (atCell j.A ⟨e.root.x,t⟩) (m+e.k) := by
  have anchor := j.true_member f g inside late time prior chain
  obtain ⟨n,nk,dir,route⟩ := approach chain.base inside chain.reached.reach
  have before := chain.alive.1.trans chain.reached.ordered
  have cost : 25*n ≤ j.s.Q := (Nat.mul_le_mul_left 25 nk).trans chain.near
  have live := le_self_add.trans internal.first.le
  have leg (z : ℤ) (dist : |z-Nineteen.place j.s o i| ≤ (n:ℤ)*j.s.B)
      (l : (atCell j.A ⟨z,t⟩).kind.live) :
      Twelve.legal (atCell j.A ⟨z,t⟩).toHead := by
    have pos := inspect cost dist
    have c := strip_scan (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl rfl
      j.ground g.dry g.old g.span z pos
    exact c.legal (j.protocol f).table internal.first l (j.see g pos live before)
  have direct := (route.address anchor (leg _ route.dist.le
    (chain.alive.2.2 t ⟨le_rfl,chain.alive.1⟩))).1
  obtain yes|⟨z,r,pos,h,tr,off,owner,hint,base,inward,missing⟩ :=
    route.first_open rfl anchor leg (fun x d l e =>
      j.cannot_be_old f g late time before prior e ((Nat.mul_le_mul_left 25 l).trans cost))
  · exact False.elim (miss (present_member (c:=j.c) (M:=j.M) rfl yes j.ground inside))
  have charged := inspect ((Nat.mul_le_mul_left 25 h).trans cost) off.dist.le
  have time' : a ≤ t-Gap15.splitDuration j.s := le_tsub_of_add_le_right internal.room
  have area (v : Time) (fromA : a ≤ v) :=
    room_edge (r:=j.r) (c:=j.c) (M:=j.M) rfl rfl rfl
      g.dry g.span fromA internal.before charged
  have signal : CoveredStart j.A o z t dir :=
    ⟨⟨owner,hint,base,inward,missing,g.old.trans live,area t live⟩,
      (add_le_add_left g.old _).trans internal.room,area _ time'⟩
  exact ⟨⟨w,k,n,r,z,dir,signal,chain.near,pos,h,nk,route,off,
    direct,tr,chain.alive,chain.reached⟩,rfl,rfl,chain.phase.resolve_left (not_not.mpr anchor)⟩

end Stage

end
end Gacs.Paper.Frontier
