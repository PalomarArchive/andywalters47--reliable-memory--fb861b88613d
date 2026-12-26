module

public import Gacs.Paper.Gap15.StrongColumn
public import Gacs.Paper.Gap15.EndRun

/-! G → §15.17, x3. Turn a mature loss into a real death, without supposing the neighbor stayed a member. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus

/-- Every occupied survivor of a member, including Finish, is a
member. The interval may end in the middle of a dwell. -/
theorem member_limit (fund : Gap15.funded j.s) (lt : a < b)
    (old : ∀ v ∈ Set.Ico a b, member j.A y v)
    (test : guard j.M j.A.h y b true)
    (live : (j.occupant y b).kind.live) : member j.A y b := by
  have g := j.ground.regular
  by_cases sw : switch j.A.h y b
  · obtain ⟨w,c,h,_⟩ := prior g.finite (zero_le.trans_lt lt) sw
    have before := max_lt lt h.1
    have o := old _ ⟨le_max_left a w,before⟩
    unfold member at o
    rw [throughout g.right h (le_max_right _ _) before] at o
    have v : (j.A.F (j.A.h y w)).kind.live := by rw [o]; trivial
    have act := permitted j.ground.tests g.right g.finite c h
      (j.ground.letters _ v).1 (arm_self _ test)
    rcases (j.table fund).switch _ _ ⟨prior_legal g.right h act,v,live⟩ with l|l
    · exact l.1.symm.trans o
    exact (finish_survives l live).2.2.2.2.elim id (fun eq => eq.symm.trans o)
  obtain ⟨w,c,h,eq,last⟩ := Thirteen.latest g.right g.finite y b
  have before := max_lt lt (lt_of_le_of_ne c (by rintro rfl; exact sw h))
  have o := old _ ⟨le_max_left a w,before⟩
  have e : j.A.h y (max a w) = j.A.h y w := by
    by_contra d
    obtain ⟨v,i,k,f⟩ := change_between g.right (le_max_right _ _) d
    exact i.not_ge (last _ (k.trans before.le) f)
  unfold member at *
  rwa [eq,←e]

/-- A physical member not at its boundary has another available
interior address on the queried side. -/
theorem inward_addr {c : Cell j.s}
    (pos : innerAddr j.s c.addr.val) (side : ¬endCell r c.toHead) :
    innerAddr j.s (c.addr.val+sign r) := by
  unfold endCell index at side
  rw [Int.emod_eq_of_lt pos.1 pos.2] at side
  cases r <;> simp [endAddr,sign] at side ⊢ <;> unfold innerAddr at * <;> omega

/-- A raw surviving column ending well inside the work period
is in fact a tested member column, still clear of the cut. -/
theorem inside_run (fund : Gap15.funded j.s)
    (warm : j.A.M.P.upper ≤ a) (span : t ≤ a+Gap15.splitDuration j.s)
    (ord : a ≤ t) (seen : ∀ v ∈ Set.Icc a t, Gap15.viewed j.A x v)
    (active : ∀ v ∈ Set.Icc a t, (j.occupant x v).kind.live)
    (mem : member j.A x t) (age : away (j.occupant x t) (Gap15.splitYears+1)) :
    MemberRun j.A x a t ∧ ∀ v ∈ Set.Icc a t, away (j.occupant x v) 1 := by
  have prev (v) (d : v ∈ Set.Icc a t) : member j.A x v ∧ away (j.occupant x v) 1 :=
    j.split_back fund (warm.trans d.1) (span.trans (add_le_add_left d.1 _)) d.2
      (fun _ k => seen _ ⟨d.1.trans k.1,k.2⟩) (fun _ k => active _ ⟨d.1.trans k.1,k.2⟩)
      mem (by rw [add_comm];exact age)
  have pos := j.A.M.P.pos.trans_le j.A.M.P.ordered
  exact ⟨⟨j.ground,ord,fun v d => (prev v d).1,
    fun v d => (seen v d v le_rfl (lt_add_of_pos_right _ pos)).2⟩,fun v d => (prev v d).2⟩

/-- Just before any break, the other endpoint was an actual
member away from the cut, at the predicted neighboring address.
This also applies to links shorter than two upper dwells. -/
theorem before_link (fund : Gap15.funded j.s)
    (warm : j.A.M.P.upper ≤ a) (span : t ≤ a+Gap15.splitDuration j.s)
    (h : a < b) (stop : b ≤ t)
    (seen : ∀ v ∈ Set.Icc a t, Gap15.viewed j.A x v)
    (old : ∀ v ∈ Set.Ico a b, siblings (j.occupant x v)
      (j.occupant (Gap15.near j.A x r) v) r)
    (free : ∀ v ∈ Set.Icc b t, freeFace j.A x r v)
    (age : away (j.occupant x t) (Gap15.splitYears+1)) :
    MemberRun j.A x a t ∧ ∀ v ∈ Set.Ico a b,
      member j.A (Gap15.near j.A x r) v ∧
      (j.occupant (Gap15.near j.A x r) v).addr.val = (j.occupant x v).addr.val + sign r ∧
      away (j.occupant (Gap15.near j.A x r) v) 0 := by
  have ongoing (v) (d : v ∈ Set.Icc a t) : (j.occupant x v).kind.live := by
    rcases lt_or_ge v b with l|l
    · exact (old _ ⟨d.1,l⟩).1
    have m : (j.occupant x v).kind = .member := (free _ ⟨l,d.2⟩).1
    rw [m]
    trivial
  obtain ⟨run,cost⟩ := j.inside_run fund warm span (h.le.trans stop) seen ongoing
    (free _ ⟨stop,le_rfl⟩).1 age
  have e := free _ ⟨le_rfl,stop⟩
  obtain ⟨_,end₀,_⟩ := e
  refine ⟨run,?_⟩
  · intro v d
    have l := d.2.le.trans stop
    have m := run.live _ ⟨d.1,l⟩
    have reserve := cost v ⟨d.1,l⟩
    have addr := (j.stored fund run d.1 l).trans (j.stored fund run h.le stop).symm
    have inner := (j.registered m).2
    have cut : ¬endCell r (j.markAt x v).toHead := by
      unfold endCell index
      rw [addr]
      exact end₀
    have ok := j.inward_addr (c:=(j.markAt x v).toCell) inner cut
    have legal : Twelve.legal (j.occupant (Gap15.near j.A x r) v).toHead :=
      (j.cell (j.A.h (Gap15.near j.A x r) v)).2.core.property
    exact next_member m reserve ok legal (old v d)

/-- In the third alternative of §15.17, if the lost sibling
was present throughout the last two upper periods, it actually
ceased living. Neither a coordinated clock change nor an uncharged
kind change on the far side can account for the new exposure. -/
theorem strong_loss (fund : Gap15.funded j.s)
    (warm : j.A.M.P.upper ≤ a) (span : t ≤ a+Gap15.splitDuration j.s)
    (full : a+2*j.A.M.P.upper ≤ b) (stop : b ≤ t)
    (seen : ∀ v ∈ Set.Icc a t, Gap15.viewed j.A x v)
    (other : ∀ v ∈ Set.Icc a b, guard j.M j.A.h (Gap15.near j.A x r) v true)
    (old : ∀ v ∈ Set.Ico a b, siblings (j.occupant x v)
      (j.occupant (Gap15.near j.A x r) v) r)
    (free : ∀ v ∈ Set.Icc b t, freeFace j.A x r v)
    (age : away (j.occupant x t) (Gap15.splitYears+1)) :
    ¬(j.occupant (Gap15.near j.A x r) b).kind.live := by
  have pos := j.A.M.P.pos.trans_le j.A.M.P.ordered
  have h : a < b := (lt_add_of_pos_right _ (by positivity : 0 < 2*j.A.M.P.upper)).trans_le full
  obtain ⟨run,info⟩ := j.before_link fund warm span h stop seen old free age
  have near (v) (d : v ∈ Set.Ico a b) := (info v d).1
  have open₀ := (free b ⟨le_rfl,stop⟩).2.2
  intro still
  have fin := j.member_limit fund h near (other b ⟨h.le,le_rfl⟩) still
  have peer : MemberRun j.A (Gap15.near j.A x r) a b := by
    refine ⟨j.ground,h.le,?_,other⟩
    intro v l
    rcases l.2.eq_or_lt with eq|lt
    · exact eq.symm ▸ fin
    exact near _ ⟨l.1,lt⟩
  exact open₀ (j.glue_at fund (run.until h.le stop) peer full old)

end Stage
end
end Gacs.Paper.Frontier
