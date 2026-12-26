module

public import Cont.Causes
public import Gacs.Paper.Control.Survivor

/-! **The seam of a converting row, and one call of an arm cell at the cut.** Pure facts on cells and on one call.

A growth arm toward D fills the next colony: the cell at position k has the address k + sign D * Q. At the last age it
passes Finish and becomes the member with address k and age 0. A seam is a pair of a converted member (address k) and an
arm cell beside it on the side j (address k + sign j + sign D * Q).

`Seam.ages`: the two cells of a seam are siblings ONLY while the member has age exactly 0 and the arm cell has age exactly
U-1 (the split link of D13.6). `Seam.link` is the converse. So `Seam.early` and `Seam.late`: an arm cell which has not yet
reached the last age is no sibling of the converted member, and neither is a member which has marched on.

`lead_first`: a cell takes a
March step beside a nearer sibling only when that one is already one age ahead.

`arm_ending`: Finish of a growth cell asks for the last age, no member offer, and no freeze. It does not look at the
neighbours. `Follows.converts`: what a surviving Finish writes. `Follows.stays`: any other surviving call keeps kind and
address. `Follows.lives`: the output is live when the Die timer does not run out and the cell is not doomed at Finish.
`arm_quiet`: the complete list of what charges the Die timer of a growth cell. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open Ten (Input)
open scoped Classical ENNReal
noncomputable section

section cells
variable {s : Level} {x y : Cell s} {D j : Bool} {k : ℤ}

/-- The seam: the member with address k and the arm cell toward D beside it on the side j. -/
structure Seam (x y : Cell s) (D j : Bool) (k : ℤ) : Prop where
  member : x.kind = .member
  growth : y.kind = .growth D
  here : x.addr.val = k
  there : y.addr.val = k+sign j+sign D*s.Q
  low : 0 ≤ k
  high : k < s.Q
  low' : 0 ≤ k+sign j
  high' : k+sign j < s.Q

/-- The member is nearer to the center of its colony than the arm cell is by its raw address. -/
theorem Seam.ahead (S : Seam x y D j k) : ahead x y := by
  have l := S.low; have h := S.high; have l' := S.low'; have h' := S.high'; have t := S.there
  have p := le_abs_self (y.addr.val-(s.Q:ℤ)/2)
  have n := neg_le_abs (y.addr.val-(s.Q:ℤ)/2)
  unfold Thirteen.ahead centerDist center
  rw [S.here]
  refine abs_lt.mpr ?_
  cases D <;> cases j <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at l' h' t <;> constructor <;> omega

/-- **The link across the seam fixes both ages.** -/
theorem Seam.ages (S : Seam x y D j k) (h : siblings x y j) : x.age.val = 0 ∧ y.age.val = s.U-1 := by
  rcases h.2.2.1 with w|w
  · have e := w.2.1
    have l := S.low; have g := S.high
    rw [S.here,S.there] at e
    cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at e <;> omega
  · rcases w.crossing with ⟨_,c⟩|⟨a,_⟩
    · exact c
    · exact absurd a (not_lt.mpr S.ahead.le)

/-- The converse: with these two ages and one color the seam is a sibling pair. -/
theorem Seam.link (S : Seam x y D j k) (young : x.age.val = 0) (old : y.age.val = s.U-1) (color : x.color = y.color) :
    siblings x y j := by
  have lx : x.kind.live := by rw [S.member]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  have ly : y.kind.live := by rw [S.growth]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  refine ⟨lx,ly,.inr ⟨?_,.inl ⟨S.ahead,young,old⟩,fun c => ?_,fun c => ?_⟩,color,fun g => ?_⟩
  · unfold index
    rw [S.here,S.there,Int.add_mul_emod_self_right,Int.emod_eq_of_lt S.low S.high,Int.emod_eq_of_lt S.low' S.high']
  · exact Kind.noConfusion (S.member.symm.trans c.1)
  · exact Kind.noConfusion (S.growth.symm.trans c.1)
  · exact Kind.noConfusion (S.member.symm.trans g)

end cells

section call
variable {s : Level} {i : Input (Control.S s)} {d : Control.D s} {D : Bool}

theorem growth_live (g : i.center.2.kind = .growth D) : i.center.2.kind.live := by
  rw [g]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩

/-- **Finish of a growth cell** asks for the last age, no member offer and no freeze, and nothing of the neighbours. -/
theorem arm_ending (g : i.center.2.kind = .growth D) :
    ending i ↔ atCut i ∧ ¬pressure i ∧ (cells i).center.frozen.val = 0 := by
  have nm : i.center.2.kind ≠ .member := by rw [g]; exact fun h => Kind.noConfusion h
  refine ⟨fun e => ⟨e.1,e.2.1,e.2.2.2.1.resolve_right fun h => nm h.1⟩,fun e => ⟨e.1,e.2.1,?_,.inl e.2.2,fun m => (nm m).elim,fun m => (nm m).elim,
    fun m => (nm m).elim⟩⟩
  rintro ⟨b,c⟩
  exact Kind.noConfusion (g.symm.trans c)

/-- **A surviving Finish of a growth cell** writes the member with the index of the old address, at age 0, with the old
color, not doomed. The Die timer keeps its value of this call. -/
theorem _root_.Gacs.Paper.Control.Follows.converts (a : Follows i d) (g : i.center.2.kind = .growth D) (e : ending i) (lv : d.kind.live) :
    d.kind = .member ∧ d.repair.addr = asAddress (cells i).center ∧ d.repair.age.val = 0 ∧
      d.repair.color = (cells i).center.color ∧ d.repair.doomed = false ∧ timerOut i = some d.death := by
  obtain ⟨t,h⟩ := a.survivor (growth_live g) lv
  rcases h with ⟨ne,_⟩|⟨_,nt,eq⟩
  · exact (ne e).elim
  have head := a.head lv.1
  rw [eq] at head
  refine ⟨congrArg Head.kind head,congrArg Head.addr head,congrArg (fun h => h.age.val) head,(congrArg Head.color head :),?_,t⟩
  have dm : d.repair.doomed = (cells i).center.doomed := (congrArg Head.doomed head :)
  rw [dm]
  cases q : (cells i).center.doomed
  · rfl
  · exact (nt (.inl q)).elim

/-- **Any other surviving call of a growth cell** keeps its kind and its address, and is no Finish. -/
theorem _root_.Gacs.Paper.Control.Follows.stays (a : Follows i d) (g : i.center.2.kind = .growth D) (lv : d.kind.live) (out : d.kind ≠ .member) :
    ¬ending i ∧ d.kind = .growth D ∧ d.repair.addr = (cells i).center.addr := by
  obtain ⟨_,h⟩ := a.survivor (growth_live g) lv
  have head := a.head lv.1
  rcases h with ⟨ne,eq⟩|⟨_,_,eq⟩
  · rw [eq] at head
    exact ⟨ne,(congrArg Head.kind head).trans g,(congrArg Head.addr head :)⟩
  · rw [eq] at head
    exact (out (congrArg Head.kind head)).elim

/-- A surviving call of a member keeps the index of its address. -/
theorem _root_.Gacs.Paper.Control.Follows.keeps (a : Follows i d) (m : i.center.2.kind = .member) (lv : d.kind.live) :
    d.kind = .member ∧ index d.repair.toHead = index (cells i).center.toHead := by
  have l : i.center.2.kind.live := by rw [m]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
  obtain ⟨_,h⟩ := a.survivor l lv
  have head := a.head lv.1
  rcases h with ⟨_,eq⟩|⟨_,_,eq⟩
  · rw [eq] at head
    exact ⟨(congrArg Head.kind head).trans m,by rw [head]; rfl⟩
  · rw [eq] at head
    refine ⟨congrArg Head.kind head,?_⟩
    rw [head]
    change ((asAddress (cells i).center).val:ℤ)%(s.Q:ℤ) = _
    exact Int.emod_emod_of_dvd _ (dvd_refl _)

/-- An uncharged call resets the Die timer. -/
theorem timer_free (h : ¬charged i) : timerOut i = some (fresh p₁) := ite_eq_right h

/-- A cell which is not a member has a member offer beside it. This is `pressure` without the wait of an arm cell at the cut. -/
def beset (i : Ten.Input (Control.S s)) : Prop :=
  i.center.2.kind ≠ .member ∧ ∃ j, Seventeen.offer (Control.read i) j

theorem pressure_cases (h : pressure i) : beset i ∨ armWait i := h.2.imp (fun o => ⟨h.1,o⟩) id

/-- **What charges the Die timer of a growth cell**: a member offer, a side which is neither supported nor covered, a due
extension claim of a neighbour, or the residence limit. -/
theorem arm_quiet (g : i.center.2.kind = .growth D) (calm : ¬pressure i)
    (sides : ∀ j, supportsAt (cells i) j ∨ covered (cells i).center j) (alone : ¬extPressure i)
    (fresh : ¬i.center.2.expired) : ¬charged i := by
  rintro (h|h|h|h|h|h|h)
  · exact calm h
  · obtain ⟨j,c⟩ := h
    have m : i.center.2.core.val.kind = .germ := c.1.1
    exact Kind.noConfusion (g.symm.trans m)
  · obtain ⟨j,ns,nc,_⟩ := h
    exact (sides j).elim ns (nc.resolve_right fun q => Kind.noConfusion (g.symm.trans q.1))
  · obtain ⟨j,_,np,nc⟩ := h.2
    exact (sides j).elim (fun q => np q.1) nc
  · exact alone h
  · obtain ⟨⟨j,c⟩,_⟩ := h
    exact Kind.noConfusion (g.symm.trans c)
  · exact fresh h

end call
end
end Gacs.Paper.SteadyBirth
