module

public import Zero22.Rims
public import Zero22.ColdRim
public import Gacs.Paper.S17.Lend
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! Rear depth at an uncovered physical face on a surviving outer flank. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {r : Rims j.s} {i k m : ℕ} {v a b t : Time} {dir : Bool}
    (q : e.Urgent i v a b)
include q

/-- At a nonterminal port the physical sibling link gives both the visible
rear and support, even when the linked pair straddles the age cut. -/
theorem flank_link (f : funded j.s) (cover : e.nearClear r)
    (g : flank (j:=j) r k) (peerPos : flank (j:=j) r m)
    (valid : (k:ℤ) ≠ endAddr j.s dir)
    (eq : near j.A (Nineteen.place j.s e.y k) dir = Nineteen.place j.s e.y m)
    (date : t ∈ Set.Icc a e.v) (seen : e.heldFlanks r a t) :
    let y := Nineteen.place j.s e.y k
    let z := Nineteen.place j.s e.y m
    let u := localView j.portal j.h y t
    observesRear u dir ∧ u.side dir = j.portal.repair (j.h z t) ∧
      supportsAt (Control.cells (j.readControl y t)) dir := by
  let y := Nineteen.place j.s e.y k
  have main := q.flank_run cover g date seen
  have peer := q.flank_run cover peerPos date seen
  rw [← eq] at peer
  have ne : ¬endCell dir (j.occupant y t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = _
    rw [index,q.still_at f g.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; have := g.1; omega)]
    exact valid
  have link := q.bond f g.1 main peer ne
  have test := main.tests _ ⟨date.1,le_rfl⟩
  obtain ⟨pair,read⟩ := Seventeen.actual_pair (portal:=j.portal) (fun _ => rfl)
    j.ground test link
  rw [eq] at read
  refine ⟨⟨pair,ne⟩,read,⟨?_,?_⟩,fun _ => ?_⟩
  · exact pair.1
  · exact pair.2
  change ((localView j.portal j.h y t).side dir).kind = .member
  rw [show (localView j.portal j.h y t).side dir = _ from read]
  exact seen _ peerPos t ⟨date.1,le_rfl⟩

/-- The physical bond behind a member of the rear which is not the end of the colony. -/
theorem flank_bond (f : funded j.s) (cover : e.nearClear r)
    (edge : openLip (j:=j) r k dir) (short : m ≤ delta)
    (more : if dir then m < k else k+m+1 < j.s.Q)
    (date : t ∈ Set.Icc a e.v) (seen : e.heldFlanks r a t) :
    let y := Nineteen.place j.s e.y (behind k dir m)
    let z := Nineteen.place j.s e.y (behind k dir (m+1))
    Gap15.neighborsAt j.A y (!dir) t ∧ near j.A y (!dir) = z ∧
      member j.A y t ∧ member j.A z t ∧ guard j.A.M j.A.h y t true := by
  have g := edge.ext short
  obtain ⟨gz,eq⟩ := edge.far (e:=e) short more
  have main := q.flank_run cover g date seen
  have peer := q.flank_run cover gz date seen
  have there := peer.live _ ⟨date.1,le_rfl⟩
  rw [← eq] at peer
  have ne : ¬endCell (!dir) (j.occupant (Nineteen.place j.s e.y (behind k dir m)) t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y (behind k dir m)) t).toHead = _
    rw [index,q.still_at f g.1 main,Int.emod_eq_of_lt (by omega)
      (by change (behind k dir m:ℤ) < j.s.Q; have := g.1; omega)]
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at more
      show ¬(((k+m:ℕ):ℤ) = (j.s.Q:ℤ)-1)
      omega
    simp only [ite_true] at more
    show ¬(((k-m:ℕ):ℤ) = 0)
    omega
  exact ⟨q.bond f g.1 main peer ne,eq,main.live _ ⟨date.1,le_rfl⟩,there,
    main.tests _ ⟨date.1,le_rfl⟩⟩

/-- Every member behind the facing position is tested and braced on both sides; the
last one may be the end of the colony. -/
theorem flank_braced (f : funded j.s) (cover : e.nearClear r)
    (edge : openLip (j:=j) r k dir) (short : m < delta)
    (date : t ∈ Set.Icc a e.v) (seen : e.heldFlanks r a t) :
    let z := Nineteen.place j.s e.y (behind k dir (m+1))
    member j.A z t ∧ guard j.A.M j.A.h z t true ∧ braced (neighborsAt j.A z t) := by
  have size : delta = 21 := rfl
  have room₀ : if dir then m < k else k+m+1 < j.s.Q := by
    have cut := r.le
    cases dir
    · simp only [openLip,Bool.false_eq_true,ite_false] at edge ⊢
      omega
    simp only [openLip,ite_true] at edge ⊢
    omega
  obtain ⟨link,eq,here,there,_⟩ := q.flank_bond f cover edge short.le room₀ date seen
  have gz := edge.ext (show m+1 ≤ delta from Nat.succ_le_of_lt short)
  have main := q.flank_run cover gz date seen
  have test := main.tests _ ⟨date.1,le_rfl⟩
  have back : near j.A (Nineteen.place j.s e.y (behind k dir (m+1))) (!(!dir)) =
      Nineteen.place j.s e.y (behind k dir m) := by
    have h := Gap15.back_site j.A (Nineteen.place j.s e.y (behind k dir m)) (!dir)
    rw [eq] at h
    exact h
  refine ⟨there,test,braced_of_links j.ground test ?_⟩
  intro side
  by_cases way : side = !dir
  · rw [way]
    by_cases more : if dir then m+1 < k else k+(m+1)+1 < j.s.Q
    · obtain ⟨link₁,eq₁,_,far,_⟩ :=
        q.flank_bond f cover edge (Nat.succ_le_of_lt short) more date seen
      exact .inl ⟨link₁,by rw [eq₁]; exact far⟩
    · right
      change index (j.markAt (Nineteen.place j.s e.y (behind k dir (m+1))) t).toHead = _
      rw [index,q.still_at f gz.1 main,Int.emod_eq_of_lt (by omega)
        (by change (behind k dir (m+1):ℤ) < j.s.Q; have := gz.1; omega)]
      have cut := r.le
      cases dir
      · simp only [openLip,Bool.false_eq_true,ite_false] at edge more
        show ((k+(m+1):ℕ):ℤ) = (j.s.Q:ℤ)-1
        omega
      simp only [openLip,ite_true] at edge more
      show ((k-(m+1):ℕ):ℤ) = 0
      omega
  have way' : side = !(!dir) := by cases side <;> cases dir <;> simp_all
  rw [way']
  left
  refine ⟨?_,by rw [back]; exact here⟩
  unfold Gap15.neighborsAt
  rw [back]
  unfold Gap15.neighborsAt at link
  rw [eq] at link
  exact Thirteen.swap _ _ _ link

/-- Two upper periods after the flank was held, none of the rear's members announces
its own death. -/
theorem flank_awake (f : funded j.s) (cover : e.nearClear r)
    (edge : openLip (j:=j) r k dir) (short : m < delta)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ e.v) (seen : e.heldFlanks r a t) :
    (j.A.F (j.h (Nineteen.place j.s e.y (behind k dir (m+1))) t)).dying.self = false :=
  awake_of_braced (actualLives j) j.ground
    (fun _ lo hi => q.flank_braced f cover edge short ⟨lo,hi.trans stop⟩
      (fun n g z d => seen n g z ⟨d.1,d.2.trans hi⟩)) late le_rfl

/-- The rear requires the occupied pitches on its own side only. -/
theorem flank_back (f : funded j.s) (cover : e.nearClear r)
    (edge : openLip (j:=j) r k dir) (stop : t ≤ e.v) (seen : e.heldFlanks r a t) :
    Backing j.portal j.h (Nineteen.place j.s e.y k) (!dir) (a+2*j.s.high) t := by
  let line := fun n => Nineteen.place j.s e.y (behind k dir n)
  refine ⟨line,by simp [line,behind],?_⟩
  intro m short
  have h := edge.ext short.le
  have live (u) (l : a ≤ u) (w : u ≤ t) :
      (j.A.F (j.h (line m) u)).kind.live := by
    rw [show (j.A.F (j.h (line m) u)).kind = .member from seen _ h u ⟨l,w⟩]
    trivial
  refine ⟨⟨j.ground.tests,j.ground.regular.right,j.ground.regular.finite,
    fun u l w => (j.ground.letters _ (live u (le_self_add.trans l) w)).1,
    fun u l w => q.tested h.1 (cover _ h.1 h.2) (le_self_add.trans l) (w.trans stop)⟩,?_⟩
  intro u l w
  obtain ⟨valid,eq⟩ := edge.port (e:=e) short
  have past : e.heldFlanks r a u := fun n g z d => seen n g z ⟨d.1,d.2.trans w⟩
  have lock := q.flank_link f cover h (edge.ext (Nat.succ_le_of_lt short))
    valid eq ⟨le_self_add.trans l,w.trans stop⟩ past
  exact ⟨lends_of_awake (A:=j.A) (fun _ => rfl) lock.1 lock.2.1
    (q.flank_awake f cover edge short l (w.trans stop) past),lock.2.1⟩

/-- Any unsupported, uncovered side of the retained exterior faces the opening. -/
theorem faces_opening (f : funded j.s) (cover : e.nearClear r)
    (room : rearRoom (j:=j) r) (g : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (seen : e.heldFlanks r a t)
    (blocked : ¬supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) t)) dir)
    (exposed : ¬Control.covered (Control.cells (j.readControl (Nineteen.place j.s e.y k) t)).center dir) :
    openLip (j:=j) r k dir := by
  have main := q.flank_run cover g date seen
  have valid : (k:ℤ) ≠ endAddr j.s dir := by
    have ne : ¬endCell dir (j.occupant (Nineteen.place j.s e.y k) t).toHead :=
      fun h => exposed (.inl ⟨seen _ g t ⟨date.1,le_rfl⟩,h⟩)
    change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = _ at ne
    rw [index,q.still_at f g.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; have := g.1; omega)] at ne
    exact ne
  by_contra wrong
  obtain ⟨n,peer,eq⟩ : ∃ n, flank (j:=j) r n ∧
      near j.A (Nineteen.place j.s e.y k) dir = Nineteen.place j.s e.y n := by
    have cut := r.le
    unfold rearRoom at room
    unfold flank at g
    cases dir
    · change (k:ℤ) ≠ 0 at valid
      simp [openLip] at wrong
      cases k
      · omega
      rename_i k
      exact ⟨k,⟨by omega,by omega⟩,(j.pitch_next _ k).2⟩
    change (k:ℤ) ≠ (j.s.Q:ℤ)-1 at valid
    simp [openLip] at wrong
    exact ⟨k+1,⟨by omega,by omega⟩,(j.pitch_next _ k).1⟩
  exact blocked (q.flank_link f cover g peer valid eq date seen).2.2

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent
