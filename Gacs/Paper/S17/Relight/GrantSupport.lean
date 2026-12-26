module

public import Gacs.Paper.S17.Relight.GrantFlag
public import Gacs.Paper.S17.Lend

/-! §17.2. True sealed bonds in the rear of either exposed member
pay for 21 Watch reads. The charged seam itself never enters the
depth path. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.Chain
open Eleven Twelve Thirteen Fourteen Fifteen Nineteen Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored

variable {p : Design} {η : ℝ} {j : Stage p η} {x : ℤ} {k m : ℕ}
  {a u t : Time} {dir : Bool}

def supportIndex (k : ℕ) (dir : Bool) (m : ℕ) := if dir then k-m else k+1+m

namespace Band
variable (z : Band j x k a t)
include z

theorem supports (dir : Bool) (short : m ≤ delta+1) :
    0 < supportIndex k dir m ∧ supportIndex k dir m + 1 < j.s.Q := by
  have l := z.left
  have r := z.right
  change m ≤ 22 at short
  cases dir <;> simp [supportIndex] <;> omega

/-- The sealed bond behind each of the first 22 positions of either arm. -/
theorem tie (f : funded j.s) (dir : Bool)
    (d : u ∈ Set.Icc a t) (short : m ≤ delta) :
    let y := Nineteen.place j.s x (supportIndex k dir m)
    Gap15.near j.A y (!dir) = Nineteen.place j.s x (supportIndex k dir (m+1)) ∧
      Gap15.neighborsAt j.A y (!dir) u := by
  let y := Nineteen.place j.s x (supportIndex k dir m)
  have inner := z.supports dir (Nat.le_succ_of_le short)
  have loc : Gap15.near j.A y (!dir) =
      Nineteen.place j.s x (supportIndex k dir (m+1)) := by
    unfold y
    cases dir
    · exact (j.pitch_next x (k+1+m)).1
    have eq : supportIndex k true m = supportIndex k true (m+1)+1 := by
      simp only [supportIndex,ite_true] at *
      omega
    rw [eq]
    exact (j.pitch_next x _).2
  refine ⟨loc,?_⟩
  unfold Gap15.neighborsAt
  rw [loc]
  cases dir
  · exact z.others f d (m:=k+1+m) inner.2 (by omega)
  have eq : supportIndex k true m = supportIndex k true (m+1)+1 := by
    simp only [supportIndex,ite_true] at *
    omega
  rw [eq]
  have after := (z.supports true (Nat.succ_le_succ short)).2
  have before : supportIndex k true (m+1) ≠ k := by have := z.left; simp [supportIndex]; omega
  exact Thirteen.swap _ _ true (z.others f d after before)

/-- Every member behind either tip is tested and braced on both sides. -/
theorem firm (f : funded j.s) (dir : Bool) (d : u ∈ Set.Icc a t) (short : m < delta) :
    let c := Nineteen.place j.s x (supportIndex k dir (m+1))
    member j.A c u ∧ guard j.A.M j.A.h c u true ∧ braced (neighborsAt j.A c u) := by
  have here := Nat.lt_of_succ_lt (z.supports dir (Nat.le_succ_of_le short.le)).2
  have on := Nat.lt_of_succ_lt (z.supports dir (Nat.succ_le_succ short.le)).2
  have far := Nat.lt_of_succ_lt (z.supports dir (Nat.succ_le_succ (Nat.succ_le_of_lt short))).2
  obtain ⟨eq,link⟩ := z.tie f dir d short.le
  obtain ⟨eq₁,link₁⟩ := z.tie f dir d (Nat.succ_le_of_lt short)
  have back : Gap15.near j.A (Nineteen.place j.s x (supportIndex k dir (m+1))) (!(!dir)) =
      Nineteen.place j.s x (supportIndex k dir m) := by
    have h := Gap15.back_site j.A (Nineteen.place j.s x (supportIndex k dir m)) (!dir)
    rw [eq] at h
    exact h
  have test := (z.owns _ on).tests _ d
  refine ⟨(z.owns _ on).live u d,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !dir
  · rw [way]
    exact .inl ⟨link₁,by rw [eq₁]; exact (z.owns _ far).live u d⟩
  have way' : side = !(!dir) := by cases side <;> cases dir <;> simp_all
  rw [way']
  refine .inl ⟨?_,by rw [back]; exact (z.owns _ here).live u d⟩
  unfold Gap15.neighborsAt
  rw [back]
  unfold Gap15.neighborsAt at link
  rw [eq] at link
  exact Thirteen.swap _ _ _ link

theorem rear (f : funded j.s) (dir : Bool)
    (d : u ∈ Set.Icc a t) (short : m < delta) :
    let c := Nineteen.place j.s x (supportIndex k dir m)
    let e := Nineteen.place j.s x (supportIndex k dir (m+1))
    let input := localView j.portal j.h c u
    observesRear input (!dir) ∧ input.side (!dir) = j.portal.repair (j.h e u) ∧
      supportsAt (Control.cells (j.readControl c u)) (!dir) := by
  let y := Nineteen.place j.s x (supportIndex k dir m)
  have inner := z.supports dir (Nat.le_succ_of_le short.le)
  have on := Nat.lt_of_succ_lt inner.2
  have bound := Nat.lt_of_succ_lt (z.supports dir (Nat.succ_le_succ short.le)).2
  have pin : ¬endCell (!dir) (j.occupant y u).toHead := by
    change ¬index (plate j x u (supportIndex k dir m)).toHead = endAddr j.s (!dir)
    rw [index,z.pos f d on,Int.emod_eq_of_lt (by omega) (by exact_mod_cast on)]
    cases dir <;> simp only [endAddr,Bool.not_true,Bool.not_false,ite_true,
      Bool.false_eq_true,ite_false] <;> omega
  obtain ⟨loc,pair⟩ := z.tie f dir d short.le
  obtain ⟨v,p⟩ := Seventeen.actual_pair (portal:=j.portal) (fun _ => rfl)
    j.ground ((z.owns _ on).tests _ d) pair
  rw [loc] at p
  refine ⟨⟨v,pin⟩,p,⟨v.1,v.2⟩,fun _ => ?_⟩
  exact (congrArg (fun z : Repair j.s => z.kind) p).trans ((z.owns _ bound).live u d)

theorem wall (f : funded j.s) (dir : Bool) (late : a+44*j.s.high ≤ t) :
    let h := j.readControl (Nineteen.place j.s x (tipIndex k dir)) t
    supportsAt (Control.cells h) (!dir) ∧ delta < (h.center.2.depth (!dir)).val := by
  have same : supportIndex k dir 0 = tipIndex k dir := by cases dir <;> rfl
  have cover := (z.rear f dir ⟨le_self_add.trans late,le_rfl⟩ (by decide : 0 < delta)).2.2
  rw [same] at cover
  have ready : a+2*j.s.high+42*j.s.high ≤ t := by
    rw [add_assoc,← add_mul]
    norm_num
    exact late
  suffices r : Backing j.portal j.h (Nineteen.place j.s x (tipIndex k dir)) (!dir)
      (a+2*j.s.high) t from ⟨cover,r.deep j.writesFace ready le_rfl⟩
  refine ⟨(fun i => Nineteen.place j.s x (supportIndex k dir i)),by simp only [same],?_⟩
  intro i h
  refine ⟨((z.owns _ (Nat.lt_of_succ_lt (z.supports dir (Nat.le_succ_of_le h.le)).2)).during
    le_self_add (le_self_add.trans ready) le_rfl).run,?_⟩
  intro u l r
  have q := z.rear f dir ⟨le_self_add.trans l,r⟩ h
  have awake := awake_of_braced (actualLives j) j.ground
    (fun _ lo hi => z.firm f dir ⟨lo,hi.trans r⟩ h) l le_rfl
  exact ⟨lends_of_awake (A:=j.A) (fun _ => rfl) q.1 q.2.1 awake,q.2.1⟩

end Band
end
end Gacs.Paper.Frontier.Stage.Chain
