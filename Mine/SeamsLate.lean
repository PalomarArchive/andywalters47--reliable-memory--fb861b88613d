module

public import Mine.SeamsShift
public import Mine.RefillCause
public import Gacs.Paper.S17.ScarAll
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

/-! UNCOMPILED. Copy of `EndSeamLate.lean` of the stopped helper, read through by hand on 22 Dec 2026 and unchanged
apart from this header and the first import. Do not import both.

Three histories after which the pair k,k+1 is joined. Each speaks only about which seats stood. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Chain
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k m n : ℕ}
  {v a b c s t u w z T : Time} {r r₀ : Rims j.s} {x y : ℤ}

theorem later_tests (test : FrontTests j.A x s T) (sc : s ≤ c) : FrontTests j.A x c T :=
  ⟨test.warm.trans sc,fun y hy w lo hi => test.test y hy w (sc.trans_lt lo) hi⟩

/-- A member x that was absent at c was refilled after c; if the refill came from the side dir and that
neighbour has stood since c, the two are joined. -/
theorem late_contact {side : Bool} (f : funded j.s) (test : FrontTests j.A x s T)
    (test' : FrontTests j.A (near j.A x side) s T)
    (age : Seventeen.young j.A x s T) (age' : Seventeen.young j.A (near j.A x side) s T)
    (sc : s+2*j.s.high ≤ c) (cT : c ≤ T) (gone : ¬member j.A x c) (now : member j.A x T)
    (only : ∀ u z dir, c < z → Restored j.A x dir u z T → dir = side)
    (mate : ∀ y ∈ Set.Icc c T, member j.A (near j.A x side) y) : j.contact x side T := by
  have s₀ : s ≤ c := le_self_add.trans sc
  obtain ⟨u,z,dir,cz,born⟩ := restoration j.ground (j.protocol f).table (later_tests test s₀)
    (fun w lo hi => age w (s₀.trans lo) hi) le_rfl now ⟨c,⟨le_rfl,cT⟩,gone⟩
  obtain rfl := only u z dir cz born
  have zT := born.ordered
  have sz : s < z := s₀.trans_lt cz
  have run : MemberRun j.A x z T := ⟨j.ground,zT,born.held,
    fun y h => test.check (.inl rfl) (sz.le.trans h.1) h.2⟩
  have fresh := fresh_run f test sz zT born
  have meet := (born.parent j.ground (j.protocol f) test sz zT).2
  obtain ⟨o,oz,start,peer⟩ := peer_start f (sc.trans cz.le) test' age' le_rfl zT
    (mate z ⟨cz.le,zT⟩) (fun w h => mate w ⟨cz.le.trans h.1,h.2⟩)
  exact grant_lock f run peer fresh start le_rfl oz zT meet

/-- Left of the centre strip: k was absent at some late date, and k+1 has stood since. -/
theorem Urgent.late_right (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (on : k+1 < j.s.Q) (low : (k:ℤ) ≤ center j.s-delta)
    (from₀ : v+51192*j.s.high ≤ c) (cT : c ≤ T) (last : T ≤ v+60000000*j.s.high)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) c) (now : member j.A (Seventeen.baseAt j.A e.y k) T)
    (seat : (plate j e.y T k).addr.val = (k:ℤ))
    (mate : ∀ y ∈ Set.Icc c T, member j.A (Seventeen.baseAt j.A e.y (k+1)) y) : joint j.A e.y T k := by
  have safe := end_watch q.hit q.room last
  have up : v+23*j.s.high ≤ v+51190*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have two : v+51190*j.s.high+2*j.s.high ≤ c := by
    rw [add_assoc,←add_mul]
    norm_num
    exact from₀
  have young {m} (hm : m < j.s.Q) : Seventeen.young j.A (Seventeen.baseAt j.A e.y m) (v+51190*j.s.high) T :=
    fun w lo hi other live => (Nat.le_add_right _ _).trans_lt
      (q.after_clearance f init big hm ⟨lo,hi.trans last⟩ other live)
  have eq := forward_site j.A e.y k
  have := late_contact (side:=true) f (later_tests (safe k (by omega)) up)
    (eq ▸ later_tests (safe (k+1) on) up) (young (by omega)) (eq ▸ young on) two cT gone now
    (fun u z dir cz born => by
      have zz : v+23*j.s.high ≤ z := up.trans (le_self_add.trans (two.trans cz.le))
      have side := exterior_order f born ⟨j.ground,born.ordered,born.held,
        fun y h => (safe k (by omega)).check (.inl rfl) (zz.trans h.1) h.2⟩ seat
      by_contra no
      have eq : dir = false := by simpa using no
      subst eq
      simp only [Bool.false_eq_true,ite_false] at side
      omega) (eq ▸ mate)
  unfold contact at this
  rw [eq] at this
  exact this

/-- The mirror statement right of the centre strip. -/
theorem Urgent.late_left (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (on : k+1 < j.s.Q) (high : center j.s+delta ≤ (k:ℤ)+1)
    (from₀ : v+51192*j.s.high ≤ c) (cT : c ≤ T) (last : T ≤ v+60000000*j.s.high)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y (k+1)) c)
    (now : member j.A (Seventeen.baseAt j.A e.y (k+1)) T)
    (seat : (plate j e.y T (k+1)).addr.val = ((k+1:ℕ):ℤ))
    (mate : ∀ y ∈ Set.Icc c T, member j.A (Seventeen.baseAt j.A e.y k) y) : joint j.A e.y T k := by
  have safe := end_watch q.hit q.room last
  have up : v+23*j.s.high ≤ v+51190*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have two : v+51190*j.s.high+2*j.s.high ≤ c := by
    rw [add_assoc,←add_mul]
    norm_num
    exact from₀
  have young {m} (hm : m < j.s.Q) : Seventeen.young j.A (Seventeen.baseAt j.A e.y m) (v+51190*j.s.high) T :=
    fun w lo hi other live => (Nat.le_add_right _ _).trans_lt
      (q.after_clearance f init big hm ⟨lo,hi.trans last⟩ other live)
  have eq := prior_site j.A e.y k
  have := late_contact (side:=false) f (later_tests (safe (k+1) on) up)
    (eq ▸ later_tests (safe k (by omega)) up) (young on) (eq ▸ young (by omega)) two cT gone now
    (fun u z dir cz born => by
      have zz : v+23*j.s.high ≤ z := up.trans (le_self_add.trans (two.trans cz.le))
      have side := exterior_order f born ⟨j.ground,born.ordered,born.held,
        fun y h => (safe (k+1) on).check (.inl rfl) (zz.trans h.1) h.2⟩ seat
      by_contra no
      have eq : dir = true := by simpa using no
      subst eq
      simp only [ite_true] at side
      push_cast at side
      omega) (eq ▸ mate)
  unfold contact at this
  rw [eq] at this
  exact Thirteen.swap _ _ _ this

/-- Two neighbours that were never struck and never lost are still joined. -/
theorem Urgent.old_pair (q : e.Urgent i v a b) (f : funded j.s) (on : k+1 < j.s.Q) (aT : a ≤ T)
    (last : T ≤ v+60000000*j.s.high) (ok : ¬e.scar k) (ok' : ¬e.scar (k+1))
    (left : ∀ y ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y k) y)
    (right : ∀ y ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y (k+1)) y) : joint j.A e.y T k := by
  have stop := last.trans q.room.le
  have main : MemberRun j.A (Nineteen.place j.s e.y k) a T := ⟨j.ground,aT,left,
    fun _ h => q.tested (by omega) ok h.1 (h.2.trans stop)⟩
  have peer : MemberRun j.A (Nineteen.place j.s e.y (k+1)) a T := ⟨j.ground,aT,right,
    fun _ h => q.tested on ok' h.1 (h.2.trans stop)⟩
  rw [← (j.pitch_next e.y k).1] at peer
  have ne : ¬endCell true (j.occupant (Nineteen.place j.s e.y k) T).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y k) T).toHead = (j.s.Q:ℤ)-1
    rw [index,q.still_at f (by omega) main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; omega)]
    omega
  have jnt := q.bond f (by omega) main peer ne
  unfold Gap15.neighborsAt at jnt
  rw [(j.pitch_next e.y k).1] at jnt
  exact jnt
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
