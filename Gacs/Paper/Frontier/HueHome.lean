module

public import Gacs.Paper.Frontier.HueBorn
public import Gacs.Paper.Frontier.HueArmHome
public import Gacs.Paper.Frontier.HueKin

/-! §§14.13–15, 21.12. The home of an arm or a member is the place where the body of its address starts. An arm keeps the home of the member
which sent it. Followed back in time, a solid cell comes from solid cells of one home, or from a cell which finished its period there. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge

section call
variable {s : Level} {w : Input (Control.S s)} {z : Control.D s}

/-- One call which writes an arm or a member. -/
theorem solidCall (act : Follows w z) (on : w.center.2.kind ≠ .vac) (new : Kind.solid z.kind) :
    (Kind.solid w.center.2.kind ∧ z.core.val.addr.val = w.center.2.core.val.addr.val ∧
      (z.kind = .member → w.center.2.kind = .member)) ∨
    (w.center.2.kind.live ∧ w.center.2.kind ≠ .member ∧ w.center.2.core.val.age.val = s.U-1 ∧ z.kind = .member ∧
      z.core.val.addr.val = Twelve.index w.center.2.core.val.toHead) ∨
    ∃ b, w.adjacent b = true ∧ Kind.solid (w.side b).2.kind ∧
      (w.side b).2.core.val.addr.val = z.core.val.addr.val+sign b ∧
      z.core.val.color = (w.side b).2.core.val.color ∧ (z.kind = .member → (w.side b).2.kind = .member) := by
  have law : Twelve.legal w.center.2.core.val.toHead := w.center.2.core.property
  by_cases mem : z.kind = .member
  · rcases memberCall act on mem with ⟨live,_,(⟨m,same⟩|⟨last,addr,_⟩)⟩|⟨b,ad,m,addr,ink⟩
    · refine .inl ⟨⟨live,by rw [m]; decide⟩,by rw [same],fun _ => m⟩
    · by_cases m : w.center.2.kind = .member
      · refine .inl ⟨⟨live,by rw [m]; decide⟩,addr.trans ?_,fun _ => m⟩
        have m' : w.center.2.core.val.toHead.kind = .member := m
        have inside : innerAddr s w.center.2.core.val.addr.val := by simpa [Twelve.legal,m'] using law
        exact Int.emod_eq_of_lt inside.1 inside.2
      exact .inr (.inl ⟨live,m,last,mem,addr⟩)
    exact .inr (.inr ⟨b,ad,by rw [m]; exact ⟨by simp [Kind.live],by decide⟩,addr,ink,fun _ => m⟩)
  have arm : ∃ D, z.kind = .growth D ∨ z.kind = .channel D := by
    obtain ⟨⟨a,b⟩,c⟩ := new
    cases k : z.kind with
    | vac => exact (a k).elim
    | latent => exact (b k).elim
    | germ => exact (c k).elim
    | member => exact (mem k).elim
    | growth D => exact ⟨D,.inl rfl⟩
    | channel D => exact ⟨D,.inr rfl⟩
  by_cases lat : w.center.2.kind = .latent
  · obtain ⟨D,k⟩ := arm
    obtain ⟨ad,live,ng,addr,ink⟩ := armBehind act lat k
    exact .inr (.inr ⟨!D,ad,⟨live,ng⟩,addr,ink,fun h => (mem h).elim⟩)
  have alive : w.center.2.kind.live := ⟨on,lat⟩
  have head := act.head new.1.1
  rcases (act.survivor alive new.1).2 with ⟨_,eq⟩|⟨_,_,eq⟩
  · have tag : z.kind = w.center.2.kind := by rw [act.kind,eq]; rfl
    rw [eq] at head
    exact .inl ⟨tag ▸ new,congrArg (fun h => h.addr.val) head,fun h => (mem h).elim⟩
  exact (mem (by rw [act.kind,eq]; rfl)).elim

end call

variable {p : Design} {δ : ℝ} (r : Stage p δ)

/-- An arm or a member at x whose body starts at o. -/
def Own (o x : ℤ) (q : Time) : Prop :=
  Kind.solid (r.data x q).kind ∧ x-(r.data x q).core.val.addr.val*r.s.B = o

/-- A cell of color d on the grid of o. -/
def Strand (d : Bool) (o x : ℤ) (q : Time) : Prop := Tinted r d x q ∧ (r.s.B:ℤ) ∣ x-o

/-- A cell of last age, not a member, on a place of the body of o. -/
def Ripe (o x : ℤ) (q : Time) : Prop :=
  (r.data x q).kind.live ∧ (r.data x q).kind ≠ .member ∧ (r.data x q).core.val.age.val = r.s.U-1 ∧
    Twelve.colony x (r.data x q).core.val.toHead = o

variable {r} {o x : ℤ} {a v : Time}

theorem Own.grid (h : Own r o x v) : (r.s.B:ℤ) ∣ x-o := by
  refine ⟨(r.data x v).core.val.addr.val,?_⟩
  rw [←h.2]
  ring

theorem Own.on (h : Own r o x v) : r.present x v := (p.present _ _).mpr h.1.1.1

/-- One step back in the life of a solid cell of home o. -/
theorem own_step (late : r.M.P.upper < a) (time : a+r.M.P.upper ≤ v)
    (guard : ∀ q ≤ v, Fourteen.guard r.M r.h x q true) (here : Own r o x v) :
    ∃ q, a < q+r.M.P.upper ∧ q+r.M.P.lower/4 ≤ v ∧ (∀ s ∈ Set.Icc q v, r.present x s) ∧
      ((Own r o x q ∧ ((r.data x v).kind = .member → (r.data x q).kind = .member)) ∨
        (Ripe r o x q ∧ ∃ m, q < m ∧ m ≤ v ∧ m < q+r.M.P.upper ∧ belonging r.A o x m) ∨
        ∃ y, (y = x+r.s.B ∨ y = x-r.s.B) ∧ Own r o y q ∧ r.hue (r.h y q) = r.hue (r.h x v) ∧
          ((r.data x v).kind = .member → (r.data y q).kind = .member)) := by
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  have on := here.on
  have old : ¬Control.firstRead (r.data x v) := fun h => here.1.1.2 h.1
  obtain ⟨u,au,uv,_,sw,eq⟩ := Traverse.stamp (j:=r) time (fun q h => guard q h.2) on
  obtain ⟨m,mv,msw,meq,high⟩ := Thirteen.latest reg.right reg.finite x v
  have um : u ≤ m := high u uv sw
  have still (s : Time) (ms : m ≤ s) (sv : s ≤ v) : r.h x s = r.h x v := by
    by_contra diff
    obtain ⟨w,sw',wv,ch⟩ := Thirteen.change_between reg.right sv (fun e => diff e.symm)
    exact (ms.trans_lt sw').not_ge (high w wv ch)
  have am := au.trans_le um
  obtain ⟨w,stamp0,seq,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt am) msw
  have start : r.present x w := by
    by_contra empty
    have born : Ten.birth r.M.L r.h x m :=
      ⟨(show r.M.L.present (r.h x m) from meq ▸ on),r.h x w,
         ⟨w,seq.1,fun _ b c => Fourteen.throughout reg.right seq b.le c⟩,empty⟩
    apply old
    unfold Stage.data
    rw [meq]
    exact Stage.initialized (Stage.late_valid (late.trans am) (guard m mv) born) born
  obtain ⟨q,wq,early,last,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite stamp0 seq start (guard m mv)
  have qm : q < m := (lt_add_of_pos_right _ (by have := r.M.P.pos; positivity : 0 < r.M.P.lower/4)).trans_le early
  have same : r.data x v = r.data x m := congrArg (fun s => (r.cell s).2) meq
  have step : Follows (r.inputAt x q) (r.data x v) := same ▸ r.physical _ _ _ act
  have there : r.present x q := by
    change r.M.L.present (r.h x q)
    rw [show r.h x q = r.h x w from seen]
    exact start
  refine ⟨q,am.trans last,early.trans mv,fun s hs => ?_,?_⟩
  · rcases lt_or_ge s m with l|l
    · change r.M.L.present (r.h x s)
      rw [Fourteen.throughout reg.right seq (wq.le.trans hs.1) l]
      exact start
    change r.M.L.present (r.h x s)
    rw [still s l hs.2]
    exact on
  rcases solidCall step ((p.present _ _).mp there) here.1 with ⟨k,addr,keep⟩|⟨live,no,last',mem,addr⟩|⟨b,ad,k,addr,ink,keep⟩
  · refine .inl ⟨⟨k,?_⟩,keep⟩
    rw [←here.2,addr]
    rfl
  · refine .inr (.inl ⟨⟨live,no,last',?_⟩,m,qm,mv,last,?_⟩)
    · rw [←here.2,addr]
      rfl
    have own : belonging r.A o x v := ⟨here.2,mem⟩
    unfold belonging Fifteen.baseAt at *
    have cell : atCell r.A ⟨x,m⟩ = atCell r.A ⟨x,v⟩ := congrArg (fun d => d.core.val) same.symm
    rw [cell]
    exact own
  obtain ⟨_,eq'⟩ := Stage.nearby ad
  rw [eq'] at k addr ink keep
  refine .inr (.inr ⟨Ten.shift x b r.M.B,?_,⟨k,?_⟩,ink.symm,keep⟩)
  · cases b
    · right; simp [Ten.shift,sub_eq_add_neg]; rfl
    left; simp [Ten.shift]; rfl
  rw [addr,←here.2]
  have w : (r.M.B:ℤ) = r.s.B := rfl
  cases b <;> simp [Ten.shift,sign,w] <;> ring

#print axioms solidCall
#print axioms own_step
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
