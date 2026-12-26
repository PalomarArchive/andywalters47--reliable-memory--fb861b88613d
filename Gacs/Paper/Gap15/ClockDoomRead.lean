module

public import Gacs.Paper.Gap15.ClockDoomSite

/-! G · §16.4 → §20.2. A late matched neighbour is bound by the same raw origin. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}


theorem callAt (lt : a < t) (sw : switch j.h x t) (safe : guard j.M j.h x t true)
    (past : ∀ w ∈ Set.Ico a t, member j.A x w) :
    ∃ u, u < t ∧ t < u+j.s.high ∧ j.h x u = j.h x (max a u) ∧
      Control.Follows (j.inputAt x u) (j.data x t) := by
  obtain ⟨z,stamp,step,_⟩ := Thirteen.prior j.ground.regular.finite (zero_le.trans_lt lt) sw
  have old : (j.A.F (j.h x z)).kind = .member := by
    have h := past _ ⟨le_max_left a z,max_lt lt step.1⟩
    unfold Seventeen.member at h
    rw [throughout j.ground.regular.right step (le_max_right a z) (max_lt lt step.1)] at h
    exact h
  have active : (j.A.F (j.h x z)).kind.live := by rw [old];trivial
  obtain ⟨u,zu,lag,upper,eq,write⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite stamp step (j.ground.letters _ active).1 safe
  have ut : u < t := (lt_add_of_pos_right _ (by
    have := j.M.P.pos; positivity : 0 < j.M.P.lower/4)).trans_le lag
  exact ⟨u,ut,upper,eq.trans (throughout j.ground.regular.right step
    (zu.le.trans (le_max_right a u)) (max_lt lt ut)).symm,j.physical _ _ _ write⟩

theorem beforeSeal (now : belonging j.A o x u)
    (paid : members j.r j.h o u ∨
      ∀ r, belonging j.A o (Gap15.near j.A x r) u →
        shut (j.r.state (j.h (Gap15.near j.A x r) u))) :
    ¬(cut j.s (Control.cells (j.inputAt x u)).center.age.val ∧
      ∃ r, (j.inputAt x u).adjacent r = true ∧
        Matched (Control.cells (j.inputAt x u)).center
          ((Control.cells (j.inputAt x u)).side r) r ∧
        ((Control.cells (j.inputAt x u)).side r).age.val = 0) := by
  rintro ⟨last,r,adj,mat,zero⟩
  have eq := (j.nearby adj).2
  change Matched (j.data x u).core.val (((j.inputAt x u).side r).2.core.val) r at mat
  change (((j.inputAt x u).side r).2.core.val).age.val = 0 at zero
  rw [eq] at mat zero
  have h := (Twelve.adjacent_origin x r (j.data x u).core.val.toHead
    (j.data (Ten.shift x r j.M.B) u).core.val.toHead).mpr mat.next
  unfold consistent at h
  rw [site_eq] at h
  have other : belonging j.A o (Gap15.near j.A x r) u :=
    ⟨h.symm.trans now.1,mat.that.1⟩
  change (j.r.state (j.h (Gap15.near j.A x r) u)).age.val = 0 at zero
  rcases paid with row|all
  · obtain ⟨i,on,loc⟩ := aligned now
    obtain ⟨k,ok,peer⟩ := aligned other
    change (j.r.state (j.h x u)).age.val = j.s.U-1 at last
    rw [loc] at last
    rw [peer] at zero
    change (stateRow j.r j.h o u i).age.val = j.s.U-1 at last
    change (stateRow j.r j.h o u k).age.val = 0 at zero
    have dist := pitch_distance (s:=j.s) (n:=j.s.Q) row.2.1 ok i on (by omega) (by omega)
    have big := (stages j.s).1
    rw [zero,last] at dist
    unfold Level.U Level.stop Level.growing at dist
    omega
  have old := (all r other).1
  unfold late at old
  omega

/-- The neighbour read through a field port is the member at the next pitch of the same row. -/
theorem portPeer (now : belonging j.A o x u) {r : Bool} (port : Control.fieldPort (j.inputAt x u) r) :
    belonging j.A o (Gap15.near j.A x r) u ∧
      ((Control.cells (j.inputAt x u)).side r).doomed =
        (j.r.state (j.h (Gap15.near j.A x r) u)).doomed := by
  have link : siblings (Control.cells (j.inputAt x u)).center
      ((Control.cells (j.inputAt x u)).side r) r := port.1.1.2
  have mc : (Control.cells (j.inputAt x u)).center.kind = .member := port.2.1
  have my : ((Control.cells (j.inputAt x u)).side r).kind = .member := port.2.2
  have lc : Twelve.legal (Control.cells (j.inputAt x u)).center.toHead :=
    Control.legal_actor (j.inputAt x u).center
  have ly : Twelve.legal ((Control.cells (j.inputAt x u)).side r).toHead :=
    Control.legal_actor ((j.inputAt x u).side r)
  have ic : innerAddr j.s (Control.cells (j.inputAt x u)).center.addr.val := by
    simpa only [Twelve.legal,mc] using lc
  have iy : innerAddr j.s ((Control.cells (j.inputAt x u)).side r).addr.val := by
    simpa only [Twelve.legal,my] using ly
  have next : ((Control.cells (j.inputAt x u)).side r).addr.val =
      (Control.cells (j.inputAt x u)).center.addr.val + sign r := by
    rcases link.2.2.1 with work|cross
    · exact work.2.1
    have eq := cross.address
    have i₁ : index (Control.cells (j.inputAt x u)).center.toHead =
        (Control.cells (j.inputAt x u)).center.addr.val := Int.emod_eq_of_lt ic.1 ic.2
    have i₂ : index ((Control.cells (j.inputAt x u)).side r).toHead =
        ((Control.cells (j.inputAt x u)).side r).addr.val := Int.emod_eq_of_lt iy.1 iy.2
    rwa [i₁,i₂] at eq
  have eq := (j.nearby port.1.1.1).2
  change (((j.inputAt x u).side r).2.core.val).addr.val = (j.data x u).core.val.addr.val + sign r at next
  change (((j.inputAt x u).side r).2.core.val).kind = .member at my
  change _ ∧ (((j.inputAt x u).side r).2.core.val).doomed = _
  rw [eq] at next my ⊢
  have h := (Twelve.adjacent_origin x r (j.data x u).core.val.toHead
    (j.data (Ten.shift x r j.M.B) u).core.val.toHead).mpr next
  unfold consistent at h
  rw [site_eq] at h
  exact ⟨⟨h.symm.trans now.1,my⟩,rfl⟩

/-- With both row neighbours marked, a member reads no reason to clear its own mark, at the center with a full run. -/
theorem beforeClearAt (now : belonging j.A o x u)
    (all : ∀ r : Bool, belonging j.A o (Gap15.near j.A x r) u →
      (j.r.state (j.h (Gap15.near j.A x r) u)).doomed = true)
    (full : (j.r.state (j.h x u)).addr.val = center j.s →
      ∃ d, ((j.data x u).doomDepth d).val = healSpan) :
    ¬Control.cleared (j.inputAt x u) :=
  Control.uncleared_marked _ (fun _ port => (portPeer now port).2.trans (all _ (portPeer now port).1)) full

theorem beforeClear (now : belonging j.A o x u)
    (all : ∀ y, belonging j.A o y u → (j.r.state (j.h y u)).doomed = true)
    (full : (j.r.state (j.h x u)).addr.val = center j.s →
      ∃ d, ((j.data x u).doomDepth d).val = healSpan) :
    ¬Control.cleared (j.inputAt x u) :=
  beforeClearAt now (fun _ => all _) full

theorem partners (now : belonging j.A o x u)
    (all : closedRow j o (atTime j.h u)) : peers (j.inputAt x u) := by
  right
  intro r adj mat
  have eq := (j.nearby adj).2
  change Matched (j.data x u).core.val (((j.inputAt x u).side r).2.core.val) r at mat
  change late (((j.inputAt x u).side r).2.core.val)
  rw [eq] at mat ⊢
  have h := (Twelve.adjacent_origin x r (j.data x u).core.val.toHead
    (j.data (Ten.shift x r j.M.B) u).core.val.toHead).mpr mat.next
  unfold consistent at h
  rw [site_eq] at h
  exact (all _ (h.symm.trans now.1) mat.that.1).1
end Doom


end Stage

end
end Gacs.Paper.Frontier
