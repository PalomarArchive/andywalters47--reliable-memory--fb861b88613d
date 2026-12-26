module

public import Gacs.Paper.Gap15.ClockChild
public import Gacs.Paper.Gap15.ClockReach

/-! G · §16.4 → §20.2. The very call that writes a fresh extension identifies an earlier physical blocker, with the same address root. Therefore use the ordinary inward link of 16.4, even if the same site is activated again. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ}

theorem arm_issuer
    (act : Control.Follows (j.inputAt x u) (j.data x v))
    (silent : (j.data x u).kind = .latent)
    (now : resident j.r j.h o ⟨x,v⟩)
    (out : (headAt j.r j.h ⟨x,v⟩).kind ≠ .member)
    (young : (headAt j.r j.h ⟨x,v⟩).age.val < j.s.U-1) :
    ∃ (b : Bool) (y : ℤ),
      let c := headAt j.r j.h ⟨x,v⟩
      let z := headAt j.r j.h ⟨y,u⟩
      resident j.r j.h o ⟨y,u⟩ ∧
      |y-x| = (j.s.B:ℤ) ∧ z.age = c.age ∧
      radius j.r j.h ⟨y,u⟩+1 = radius j.r j.h ⟨x,v⟩ ∧
      siblings c z b ∧ ¬ siblings (plus c) z b := by
  obtain ⟨b,c,i,rule,_,ad,eq,fit,child⟩ := act.nongerm silent now.1 now.2.1
  have zz : (j.data x v).kind = c := congrArg (fun y : Cell j.s => y.kind) child
  obtain ⟨g,kind,_⟩ := rule.2.2.resolve_left (fun h => out (zz.trans h.1))
  let y := Ten.shift x b j.M.B
  have see := (animate_iff _ _).mp ad
  have adj : (j.inputAt x u).adjacent b = true := see.2.2
  have read : ((Control.front (j.inputAt x u)).side b).toCell = headAt j.r j.h ⟨y,u⟩ :=
    congrArg (fun z => z.repair.toCell) (nearby adj).2
  have sib := animation (Control.front (j.inputAt x u)).center.toCell _ b eq fit
  rw [← child,read] at sib
  let z := headAt j.r j.h ⟨y,u⟩
  let k := headAt j.r j.h ⟨x,v⟩
  have link : z.addr.val = k.addr.val + sign b := by
    change (headAt j.r j.h ⟨y,u⟩).addr.val = (j.data x v).repair.toCell.addr.val + sign b
    rw [← read,child];exact eq
  have loc : y = x+sign b*j.s.B := by
    change Ten.shift x b j.s.B = _
    cases b <;> simp [Ten.shift,sign,sub_eq_add_neg]
  have rad := parent_radius (c:=k) (z:=z) (zz.trans kind) (j.legal_read x v) link
  have same : z.age = k.age := sib.2.1.symm
  refine ⟨b,y,?_,?_,same,rad,sib.1,
    first_blocked rad same (arm_formed act silent now.1 now.2.1 out) young⟩
  · refine ⟨sib.1.2.1,?_,?_⟩
    · intro bad
      apply now.2.1
      apply zz.trans
      exact fit.2.2.1.mpr (by rwa [read])
    change y = o+z.addr.val*j.s.B
    rw [link,add_mul,← add_assoc,← show x = o + k.addr.val * j.s.B from now.2.2,loc]
  rw [loc,add_sub_cancel_left,abs_mul,show |sign b| = 1 by cases b <;> decide,one_mul,
    abs_of_nonneg (by positivity)]

end Stage

end
end Gacs.Paper.Frontier
