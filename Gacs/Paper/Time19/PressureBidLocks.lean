module

public import Gacs.Paper.Time19.PressureGrowthLock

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
variable {j m : Address e.j.s}

/-- While the count of a stage is taken anywhere in the home, no tip bids: the first bid of the
stage comes a twentieth of the stage after the count. -/
theorem followsCount.tooSoon (d : followsCount e c k u i b) (seed : Seeded)
    (ok : Ordered e c b) (st : stands e c j u) (prior : stands e c j q)
    (early : u ≤ q+2*e.j.s.high) (qb : q ≤ b)
    (wish : (col e.j c j.val q).sprout.wish r = .germ) : False := by
  obtain ⟨z,_,zq,price,_,act,_⟩ := historyStep seed (ok.before qb) prior
  have want := act.germWants prior.on r wish
  have growth := want.2.1
  rcases le_total u z with left|right
  swap
  · have paid : u ≤ z+backSpan e.j.s (radius e c k u) := by
      refine early.trans ((add_le_add_left price.le _).trans ?_)
      rw [add_assoc]
      exact add_le_add_right (backSpan.price _ _) _
    exact (calmAt_proof seed g e c u (ok.before d.2.1) k d.1 j st z right paid).2.2 growth
  have zb := zq.le.trans qb
  have later := ok.clear.stay seed ok.cap st left zb
  obtain ⟨f,book⟩ := ok.rules
  have after : datedAge e c k u < datedAge e c j z := by
    by_contra! small
    have before := d.1.sameGate seed (ok.before zb) left st small
    exact before.2.not_ge ((later.ready seed ok.clear ok.cap zb).beyond growth)
  have core := d.1.read.1
  have coreZ := ok.clear.stay seed ok.cap core left zb
  obtain ⟨y,ymid,_,low,_⟩ := centerAge seed (zb.trans ok.cap) (ok.clear.earlier zb) (ok.paired z zb) later
  obtain rfl : y = k := Subtype.ext (ymid.trans d.1.mid.symm)
  have raw := d.written seed ok book later zb after
  have same := raw.trans (d.written seed ok book coreZ zb (after.trans_le low)).symm
  have width : sizeAt e c j z = sizeAt e c y z := congrArg Stamp.width same
  have more := centerMonotone seed (zb.trans ok.cap) (ok.clear.earlier zb) (book.before zb) ymid core left
  have known := already seed g e c b ok y u i d
  have dist := (ok.before d.2.1).bound seed ymid known
  have here := ok.clear.stay seed ok.cap later zb le_rfl
  obtain ⟨p,pmid,_,_,high⟩ := centerAge seed ok.cap ok.clear (ok.paired b le_rfl) d.2.2.1.1
  obtain ⟨w,wmid,_,lo,_⟩ := centerAge seed ok.cap ok.clear (ok.paired b le_rfl) here
  obtain rfl : w = p := Subtype.ext (wmid.trans pmid.symm)
  have old := d.1.read.raw seed (ok.before d.2.1)
  have room : datedAge e c y u + 1 < (Stamp.series e.j.s.plan.R f (datedAge e c y u)).limit := by
    rw [←book _ d.2.1 _ core,old]
    exact lt_of_le_of_lt after (d.endAge seed ok later zb)
  have start : (col e.j c j.val z).core.val.stageStart.val = (col e.j c y.val u).core.val.stageStart.val := by
    have a := congrArg Stamp.start raw
    rw [(Stamp.forward (Nat.le_succ _) room).1,←book _ d.2.1 _ core,old] at a
    exact a
  have forward := agesForward seed ok.cap ok.clear later zb
  have count := d.1.read.2
  have good := core.ready seed ok.clear ok.cap d.2.1
  rw [threshold,good.2.1 d.1.read.before.2,Nat.add_sub_cancel_left] at count
  have bid : 20*(col e.j c j.val z).core.val.stageStart.val + 3*(e.j.s.plan.R*sizeAt e c j z) ≤
      20*datedAge e c j z := want.2.2.2.2.2.2.2.2.2.2
  have price₀ : 400000000*sizeAt e c y u ≤ e.j.s.plan.R*sizeAt e c y u := Nat.mul_le_mul_right _ (huge g)
  have price₁ : e.j.s.plan.R*sizeAt e c y u ≤ e.j.s.plan.R*sizeAt e c j z :=
    Nat.mul_le_mul_left _ (more.trans_eq width.symm)
  have pos : 0 < sizeAt e c y u := good.2.2.1
  have agrees := d.2.2.2
  change datedAge e c y u + 2 = _ + (e.j.s.plan.R*sizeAt e c y u)/10 at count
  omega

theorem orderingOutside (seed : Seeded) (ok : Ordered e c t)
    (dt : u ≤ t) (mid : k.val = center e.j.s) (core : stands e c k u)
    (old : stands e c j u) (new : stands e c m t) (fresh : ¬stands e c m u)
    (pos : m.val = j.val+sign r) : closer e c m j (!r) t := by
  have beginAt := ok.before dt
  have face : outward (col e.j c m.val t).core.val (!(!r)) := by
    have no : ¬interiorAddr j.val (center e.j.s) m.val := by
      intro h
      obtain ⟨z,yes,eq⟩ := beginAt.cover seed old h
      obtain rfl : z = m := Subtype.ext eq
      exact fresh yes
    unfold outward
    rw [new.addr]
    have eq : center ((installed g).lev e.j.n) = center e.j.s := rfl
    by_contra h
    apply no
    unfold interiorAddr
    rw [eq] at h
    cases r <;> simp only [sign,Bool.not_not,Bool.false_eq_true,ite_true,ite_false] at pos h <;> omega
  have off : m.val ≠ center e.j.s := by
    intro same
    obtain rfl : m = k := Subtype.ext (same.trans mid.symm)
    exact fresh core
  obtain ⟨a,x,close⟩ := lineage seed g e c t ok.cap ok.clear m new off
  have way : x = !r := sameDirection close.1 face
  subst x
  have equal : a = j := Subtype.ext (by rw [close.2.1,pos,reverse_sign];ring)
  subst a
  exact close

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
