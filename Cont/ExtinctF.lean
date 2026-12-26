module

public import Cont.ExtinctE

/-! **The arms of one strip die out.** The strip is the row of pitches `spot j o D m`, m = 0..Q+1, going out from the
pitch o in direction D. An arm cell of the strip is a growth or channel cell of direction D at pitch m whose address is m
steps beyond the end of the root row. The record of the strip by dates is a `Climb`, so the ages climb and the arm
cells are gone after about 134·U+737·Q upper dwells. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x o : ℤ} {a N n m : ℕ} {t : Time} {D : Bool}

/-- The pitch k steps from o in direction D. -/
def spot (j : Stage p d) (o : ℤ) (D : Bool) (k : ℤ) : ℤ := pt j o (sign D*k)

theorem spot_out (m : ℕ) : Gap15.near j.A (spot j o D (m:ℤ)) D = spot j o D ((m+1:ℕ):ℤ) := by
  have s0 : sign false = -1 := rfl
  have s1 : sign true = 1 := rfl
  unfold spot
  cases D
  · rw [near_left,s0]; congr 1; omega
  · rw [near_right,s1]; congr 1

theorem spot_in (m1 : 1 ≤ m) : Gap15.near j.A (spot j o D (m:ℤ)) (!D) = spot j o D ((m-1:ℕ):ℤ) := by
  have s0 : sign false = -1 := rfl
  have s1 : sign true = 1 := rfl
  unfold spot
  cases D
  · rw [Bool.not_false,near_right,s0]; congr 1; omega
  · rw [Bool.not_true,near_left,s1]; congr 1; omega

theorem away_in (s : Level) (D : Bool) (r : ℤ) : away s D (r+sign (!D)) = away s D r-1 := by
  rw [away_step]
  cases D <;> simp <;> omega

theorem away_end (s : Level) (D : Bool) : away s D (endAddr s D) = 0 := by
  unfold away endAddr
  cases D <;> simp

theorem wing_far (g : wing j x D t) :
    1 ≤ away j.s D (j.data x t).repair.addr.val ∧ away j.s D (j.data x t).repair.addr.val ≤ j.s.Q :=
  wing_away (c := (j.data x t).repair.toCell) g (j.data x t).core.property

/-- What stands at a given distance from the end of the root row. -/
theorem kin_at (live : (j.data x t).kind.live) (ng : (j.data x t).kind ≠ .germ)
    (far : 0 ≤ away j.s D (j.data x t).repair.addr.val) :
    (1 ≤ away j.s D (j.data x t).repair.addr.val → wing j x D t) ∧
      (away j.s D (j.data x t).repair.addr.val = 0 →
        (j.data x t).kind = .member ∧ ((j.data x t).repair.addr.val:ℤ) = endAddr j.s D) :=
  have kk := kin_kind (y := (j.data x t).repair.toCell) (D := D) live ng (j.data x t).core.property far
  ⟨fun h => (kk.1 h).1,kk.2⟩

/-- A standing cell which is an arm cell at the next date was the same arm cell. -/
theorem Site.wing_back (S : Site j x a N) (nN : n+1 ≤ N) (new : wing j x D (date a (n+1)))
    (live : (j.data x (date a n)).kind.live) : wing j x D (date a n) := by
  by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
  · have e : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
    unfold wing
    rw [←e]
    exact new
  have on := wing_arm new
  obtain ⟨u,r,same⟩ := S.follows nN st on.1
  have f := j.physical (atTime j.A.h u) x _ r.called
  have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
  have k := (arm_motion f (by rw [←e]; exact live) on.1 on.2).2.1
  rw [←e] at k
  change (j.data x (date a n)).kind.extension D
  rw [k]
  exact new

/-- The arm cell of the strip at pitch m. -/
def onAt (j : Stage p d) (o : ℤ) (D : Bool) (a m n : ℕ) : Prop :=
  wing j (spot j o D (m:ℤ)) D (date a n) ∧ away j.s D (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val = (m:ℤ)

/-- The age at pitch m. -/
def ageAt (j : Stage p d) (o : ℤ) (D : Bool) (a m n : ℕ) : ℕ := ageOf j (spot j o D (m:ℤ)) (date a n)

/-- The calls which the cell at pitch m owes before its next age. -/
def oweAt (j : Stage p d) (o : ℤ) (D : Bool) (a m n : ℕ) : ℕ := owed (j.data (spot j o D (m:ℤ)) (date a n))

/-- The member at the end of the root row stands at pitch 0. -/
def rootAt (j : Stage p d) (o : ℤ) (D : Bool) (a n : ℕ) : Prop :=
  (j.data (spot j o D ((0:ℕ):ℤ)) (date a n)).kind = .member ∧
    ((j.data (spot j o D ((0:ℕ):ℤ)) (date a n)).repair.addr.val:ℤ) = endAddr j.s D

/-- A live cell which is not a member, at its last age, at a pitch of the strip. -/
def oldIn (j : Stage p d) (o : ℤ) (D : Bool) (a k n : ℕ) : Prop :=
  k ≤ j.s.Q+1 ∧ oldAt j (spot j o D (k:ℤ)) (date a n)

/-- No neighbour holds the cell at pitch m. -/
def looseIn (j : Stage p d) (o : ℤ) (D : Bool) (a m n : ℕ) : Prop :=
  goAt j (spot j o D (m:ℤ)) (date a n)

/-- A growth cell at pitch m. -/
def growIn (j : Stage p d) (o : ℤ) (D : Bool) (a m n : ℕ) : Prop := (j.data (spot j o D (m:ℤ)) (date a n)).kind = .growth D

/-- The growth cell at pitch m beside an inner growth cell of its color has the counter 2. -/
def setIn (j : Stage p d) (o : ℤ) (D : Bool) (a m n : ℕ) : Prop :=
  growIn j o D a m n → growIn j o D a (m-1) n →
    (j.data (spot j o D (m:ℤ)) (date a n)).repair.color = (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.color → (j.data (spot j o D (m:ℤ)) (date a n)).marchWait.val = 2

/-- What the cell at pitch m needs from the outer one. -/
def outIn (j : Stage p d) (o : ℤ) (D : Bool) (a m n : ℕ) : Prop :=
  onAt j o D a (m+1) n → j.s.U ≤ ageAt j o D a (m+1) n+1 ∨ (ageAt j o D a (m+1) n+2 = j.s.U ∧ setIn j o D a (m+1) n) ∨
    ageAt j o D a (m+1) n+3 < j.s.U

/-- The outer cell lets the last calls at U-2 pass. -/
theorem strip_ready (on : onAt j o D a m n) (out : outIn j o D a m n) : armReady (j.inputAt (spot j o D (m:ℤ)) (date a n)) := by
  intro E g adj k ad
  have g' : (j.data (spot j o D (m:ℤ)) (date a n)).kind = .growth E := g
  obtain rfl : E = D := by
    rcases on.1 with e|e
    · rw [e] at g'; exact Kind.noConfusion g'
    · rw [e] at g'; exact (Kind.growth.inj g').symm
  have nb := (Stage.nearby (j := j) (x := spot j o E (m:ℤ)) (t := date a n) (i := E) adj).2
  change ((j.inputAt (spot j o E (m:ℤ)) (date a n)).side E).2 = j.data (Gap15.near j.A (spot j o E (m:ℤ)) E) (date a n) at nb
  rw [spot_out] at nb
  have k' : (j.data (spot j o E ((m+1:ℕ):ℤ)) (date a n)).kind = .growth E := by rw [←nb]; exact k
  have ad' : ((j.data (spot j o E ((m+1:ℕ):ℤ)) (date a n)).repair.addr.val:ℤ) =
      (j.data (spot j o E (m:ℤ)) (date a n)).repair.addr.val+sign E := by rw [←nb]; exact ad
  have there : onAt j o E a (m+1) n := by
    refine ⟨.inr k',?_⟩
    rw [ad',away_step,ite_eq_left rfl,on.2]
    push_cast
    rfl
  have ages : ((cells (j.inputAt (spot j o E (m:ℤ)) (date a n))).side E).age.val = ageAt j o E a (m+1) n := by
    change ((j.inputAt (spot j o E (m:ℤ)) (date a n)).side E).2.repair.age.val = _
    rw [nb]; rfl
  have lim : ageAt j o E a (m+1) n < j.s.U := (j.data _ _).repair.age.isLt
  rw [ages,nb]
  have tone : (j.data (spot j o E ((m+1:ℕ):ℤ)) (date a n)).repair.color = (j.data (spot j o E (m:ℤ)) (date a n)).repair.color := by
    have q := adjacent_hue (wing_arm on.1).1 (by rw [spot_out]; exact (wing_arm there.1).1) adj
    rw [spot_out] at q
    exact q.symm
  rcases out there with h|⟨h,c⟩|h
  · exact .inl (.inl (show ageAt j o E a (m+1) n = j.s.U-1 by omega))
  · exact .inl (.inr ⟨show ageAt j o E a (m+1) n = j.s.U-2 by omega,c k' (by unfold growIn; rw [Nat.add_sub_cancel]; exact g') (by rw [Nat.add_sub_cancel]; exact tone)⟩)
  · exact .inr h
/-- **The turn at U-2.** A cell counts down when the outer one lets it pass and the inner one is at the last age or far. -/
theorem strip_turn (q1 : 1 ≤ j.s.Q) (big : 4 ≤ j.s.U) (m1 : 1 ≤ m) (on : onAt j o D a m n) (at2 : ageAt j o D a m n+2 = j.s.U)
    (out : outIn j o D a m n)
    (inn : onAt j o D a (m-1) n → j.s.U ≤ ageAt j o D a (m-1) n+1 ∨ ageAt j o D a (m-1) n+3 < j.s.U)
    (root : m = 1 → rootAt j o D a n → j.s.U ≤ ageAt j o D a 0 n+1 ∨ ageAt j o D a 0 n+3 < j.s.U) : looseIn j o D a m n := by
  have own : (j.data (spot j o D (m:ℤ)) (date a n)).repair.age.val+2 = j.s.U := at2
  refine ⟨?_,.inl fun dir => ?_⟩
  · rintro ⟨_,⟨_,h⟩|⟨_,h⟩⟩
    · exact h (strip_ready on out)
    · refine h fun E g adj k ad at2' => ?_
      have g' : (j.data (spot j o D (m:ℤ)) (date a n)).kind = .growth E := g
      obtain rfl : E = D := by
        rcases on.1 with e|e
        · rw [e] at g'; exact Kind.noConfusion g'
        · rw [e] at g'; exact (Kind.growth.inj g').symm
      have nb := (Stage.nearby (j := j) (x := spot j o E (m:ℤ)) (t := date a n) (i := !E) adj).2
      change ((j.inputAt (spot j o E (m:ℤ)) (date a n)).side (!E)).2 =
        j.data (Gap15.near j.A (spot j o E (m:ℤ)) (!E)) (date a n) at nb
      rw [spot_in m1] at nb
      have k' : (j.data (spot j o E ((m-1:ℕ):ℤ)) (date a n)).kind = .growth E := by rw [←nb]; exact k
      have ad' : ((j.data (spot j o E ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val:ℤ) =
          (j.data (spot j o E (m:ℤ)) (date a n)).repair.addr.val+sign (!E) := by rw [←nb]; exact ad
      have ages : ageAt j o E a (m-1) n = j.s.U-2 := by
        have h2 : ((j.inputAt (spot j o E (m:ℤ)) (date a n)).side (!E)).2.repair.age.val = j.s.U-2 := at2'
        rw [nb] at h2; exact h2
      have there : onAt j o E a (m-1) n := by
        refine ⟨.inr k',?_⟩
        rw [ad',away_in,on.2]
        omega
      have := inn there
      omega
  · have low : ageAt j o D a m n+1 < j.s.U := by omega
    have c0 : (j.data (spot j o D (m:ℤ)) (date a n)).repair.age.val ≠ 0 := by omega
    by_cases hd : dir = D
    · subst hd
      unfold looseAt
      rw [spot_out]
      intro sib
      have lay := ages_near sib (Nat.pos_of_ne_zero c0) low
      refine wing_loose q1 sib on.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun z => absurd z c0)
        (fun _ yw (aw : away j.s dir (j.data (spot j o dir ((m+1:ℕ):ℤ)) (date a n)).repair.addr.val = _) => ?_)
        (fun h => absurd h (by cases dir <;> simp))
      have l1 := lay.1
      change (j.data (spot j o dir (m:ℤ)) (date a n)).repair.age.val ≤
        (j.data (spot j o dir ((m+1:ℕ):ℤ)) (date a n)).repair.age.val+1 at l1
      have o1 := out ⟨yw,by have := on.2; rw [aw,this]; push_cast; rfl⟩
      unfold ageAt ageOf at o1
      change (j.data (spot j o dir (m:ℤ)) (date a n)).repair.age.val ≤
        (j.data (spot j o dir ((m+1:ℕ):ℤ)) (date a n)).repair.age.val
      omega
    · have hd' : dir = !D := by cases dir <;> cases D <;> simp at hd ⊢
      subst hd'
      unfold looseAt
      rw [spot_in m1]
      intro sib
      refine wing_loose q1 sib on.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun z => absurd z c0)
        (fun h => absurd h (by cases D <;> simp))
        (fun _ yk (aw : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val =
          away j.s D (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val-1) lay => ?_)
      change (j.data (spot j o D (m:ℤ)) (date a n)).repair.age.val ≤
        (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.age.val at lay
      rcases yk with yw|ym
      · have o1 := inn ⟨yw,by have := on.2; omega⟩
        unfold ageAt ageOf at o1
        omega
      · have z : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a n)).repair.addr.val = 0 := by
          rw [ym.2]; exact away_end j.s D
        have := on.2
        obtain rfl : m = 1 := by omega
        have o1 := root rfl ⟨ym.1,ym.2⟩
        unfold ageAt ageOf at o1
        change j.s.U ≤ (j.data (spot j o D ((1-1:ℕ):ℤ)) (date a n)).repair.age.val+1 ∨
          (j.data (spot j o D ((1-1:ℕ):ℤ)) (date a n)).repair.age.val+3 < j.s.U at o1
        omega

/-- The count of the calls of a cell at U-2 until its counter is 2. -/
def restWork (z : Control.D j.s) : ℕ :=
  if z.kind.live ∧ z.kind ≠ .member ∧ z.repair.age.val = j.s.U-2 then toTwo z.marchWait.val else 0

/-- **The rest at U-2.** Beside an inner growth cell which is at U-2 as well the counter comes to 2. -/
theorem strip_rest {b c : ℕ} (S : Site j (spot j o D (m:ℤ)) a N) (S' : Site j (spot j o D ((m-1:ℕ):ℤ)) a N) (m1 : 1 ≤ m)
    (bc : b+132*highN j.s ≤ c) (cN : c ≤ N)
    (all : ∀ i, b ≤ i → i ≤ c → (onAt j o D a m i ∧ ageAt j o D a m i+2 = j.s.U) ∧
      (onAt j o D a (m-1) i ∧ ageAt j o D a (m-1) i+2 = j.s.U) ∧ outIn j o D a m i) : setIn j o D a m c := by
  intro g g' tone
  have arms : ∀ i, b ≤ i → i ≤ c → arm j (spot j o D (m:ℤ)) (date a i) := fun i x y => wing_arm (all i x y).1.1.1
  have z := S.served restWork (K := 131) (fun z => ?_) (by omega) cN arms ?_
  · have e := all c (by omega) le_rfl
    have a2 : (j.data (spot j o D (m:ℤ)) (date a c)).repair.age.val+2 = j.s.U := e.1.2
    have yes : (j.data (spot j o D (m:ℤ)) (date a c)).kind.live ∧ (j.data (spot j o D (m:ℤ)) (date a c)).kind ≠ .member ∧
        (j.data (spot j o D (m:ℤ)) (date a c)).repair.age.val = j.s.U-2 :=
      ⟨(arms c (by omega) le_rfl).1,(arms c (by omega) le_rfl).2,by omega⟩
    unfold restWork at z
    rw [ite_eq_left yes] at z
    unfold toTwo at z
    split_ifs at z <;> omega
  · unfold restWork toTwo
    have := z.marchWait.isLt
    have p : p₁ = 132 := rfl
    split_ifs <;> omega
  · intro i bi ic t same z f
    have e := all i bi ic
    have a2 : (j.data (spot j o D (m:ℤ)) (date a i)).repair.age.val+2 = j.s.U := e.1.2
    have a3 : (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.age.val+2 = j.s.U := e.2.1.2
    rw [same_input (x := spot j o D (m:ℤ)) same] at f
    by_cases good : z.kind.live ∧ z.kind ≠ .member ∧ z.repair.age.val = j.s.U-2
    swap
    · exact .inl (ite_eq_right good)
    have k1 := S.kind_keep ic cN fun q x y => (all q (by omega) y).1.1.1
    have k2 := S'.kind_keep ic cN fun q x y => (all q (by omega) y).2.1.1.1
    have g1 : (j.data (spot j o D (m:ℤ)) (date a i)).kind = .growth D := k1.symm.trans g
    have g2 : (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).kind = .growth D := k2.symm.trans g'
    have li := arms i bi ic
    have l2 := wing_arm e.2.1.1.1
    have at2 : (j.data (spot j o D (m:ℤ)) (date a i)).repair.age.val = j.s.U-2 := by omega
    have adj : (j.inputAt (spot j o D (m:ℤ)) (date a i)).adjacent (!D) = true :=
      S.sees (by omega) li.1 (by rw [spot_in m1]; exact l2.1) (by
        rw [spot_in m1]
        exact ((S.hue_keep ic cN fun q x y => (all q (by omega) y).1.1.1).symm.trans tone).trans
          (S'.hue_keep ic cN fun q x y => (all q (by omega) y).2.1.1.1))
    have wait : ¬armFollow (j.inputAt (spot j o D (m:ℤ)) (date a i)) := by
      intro h
      have nb := (Stage.nearby (j := j) (x := spot j o D (m:ℤ)) (t := date a i) (i := !D) adj).2
      change ((j.inputAt (spot j o D (m:ℤ)) (date a i)).side (!D)).2 =
        j.data (Gap15.near j.A (spot j o D (m:ℤ)) (!D)) (date a i) at nb
      rw [spot_in m1] at nb
      refine h D g1 adj (by rw [nb]; exact g2) ?_ ?_
      · change (((j.inputAt (spot j o D (m:ℤ)) (date a i)).side (!D)).2.repair.addr.val:ℤ) =
          (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val+sign (!D)
        rw [nb]
        have h1 := e.1.1.2
        have h2 := e.2.1.1.2
        have s0 : sign false = -1 := rfl
        have s1 : sign true = 1 := rfl
        unfold away at h1 h2
        cases D
        · simp only [Bool.false_eq_true,ite_false,Bool.not_false] at h1 h2 ⊢
          rw [s1]; omega
        · simp only [ite_true,Bool.not_true] at h1 h2 ⊢
          rw [s0]; omega
      · change ((j.inputAt (spot j o D (m:ℤ)) (date a i)).side (!D)).2.repair.age.val = j.s.U-2
        rw [nb]; omega
    have key := gate_step f li.1 good.1 good.2.1 ⟨D,g1⟩ at2 good.2.2 (strip_ready e.1.1 e.2.2) wait
    have w1 : restWork (j := j) z = toTwo z.marchWait.val := ite_eq_left good
    have w2 : restWork (j := j) (j.data (spot j o D (m:ℤ)) (date a i)) =
        toTwo (j.data (spot j o D (m:ℤ)) (date a i)).marchWait.val := ite_eq_left ⟨li.1,li.2,at2⟩
    rw [w1,w2]
    exact key

/-- **The strip is a climb.** -/
theorem strip (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N) :
    Climb (highN j.s) j.s.Q j.s.U N (onAt j o D a) (ageAt j o D a) (oweAt j o D a) (rootAt j o D a) (oldIn j o D a)
      (looseIn j o D a) := by
  have site : ∀ m n, onAt j o D a m n → Site j (spot j o D (m:ℤ)) a N := fun m n h =>
    sites m (by have := (wing_far h.1).2; have := h.2; omega)
  have step : ∀ m n, n+1 ≤ N → ¬onAt j o D a m n → onAt j o D a m (n+1) → ¬wing j (spot j o D (m:ℤ)) D (date a n) := by
    intro m n nN off new w
    have k := ((site m _ new).keeps (m := n) (n := n+1) (by omega) nN (fun i x y => by
      rcases (by omega : i = n ∨ i = n+1) with rfl|rfl
      exacts [wing_arm w,wing_arm new.1])).1
    have k' : (j.data (spot j o D (m:ℤ)) (date a n)).repair.addr.val =
      (j.data (spot j o D (m:ℤ)) (date a (n+1))).repair.addr.val := k
    exact off ⟨w,by rw [k']; exact new.2⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n h
    have := (wing_far h.1).1
    have := h.2
    omega
  · intro n h
    have := (wing_far h.1).2
    have := h.2
    omega
  · intro m b c bc cN all
    exact ((site m b (all b le_rfl bc)).keeps bc cN fun i x y => wing_arm (all i x y).1).2
  · intro m n m1 Hn nN off new
    have S := site m _ new
    have offw := step m n nN off new
    refine ⟨(S.birth nN offw new.1).le,?_⟩
    obtain ⟨u,r,g⟩ := S.source nN offw new.1
    have split : date a (n+1) = date a (n+1-highN j.s)+((highN j.s:ℕ):Time) := by
      unfold date
      rw [←Nat.cast_add]
      congr 1
      omega
    have lo : date a (n+1-highN j.s) ≤ u := by
      have up : date a (n+1) ≤ u+((highN j.s:ℕ):Time) := r.short.le
      rw [split] at up
      exact le_of_add_le_add_right up
    obtain ⟨i,il,_,ib,s⟩ := grid_of (j := j) lo r.before.le
    have i_n : i ≤ n := by
      have := date_lt.mp (ib.trans_lt r.before)
      omega
    refine ⟨i,i_n,by omega,?_⟩
    rw [spot_in m1] at g
    have e : j.data (spot j o D ((m-1:ℕ):ℤ)) u = j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i) :=
      congrArg (fun z => (j.cell z).2) (s _)
    have l := g.live
    have b := g.body
    have ad := g.addr
    have ag := g.age
    rw [e] at l b ad ag
    have aw : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.addr.val = (m:ℤ)-1 := by
      rw [ad,away_in,new.2]
    have kk := kin_at (D := D) l b (by omega)
    refine ⟨?_,ag⟩
    rcases Nat.eq_or_lt_of_le m1 with rfl|m2
    · exact .inr ⟨rfl,kk.2 (by omega)⟩
    · exact .inl ⟨kk.1 (by omega),by omega⟩
  · intro m n late nN on
    exact (site m n on).fresh late nN on.1
  · intro m b c bc cN all same
    exact (site m b (all b le_rfl bc)).owed_keep bc cN (fun i x y => (all i x y).1) same
  · intro m b c hb cN all same low
    by_cases bc : b ≤ c
    · exact (site m b (all b le_rfl bc)).ticks hb cN (fun i x y => (all i x y).1) same low
    · exact ⟨fun i x y => by omega,fun i x y => by omega⟩
  · intro m b c off bc cN all same low
    have new := all (b+1) le_rfl bc
    exact (site m _ new).sparks (step m b (by omega) off new) cN (fun i x y => (all i x y).1) same low
  · intro m n
    exact owed_pos _
  · intro m i m1 mQ _ on low₂ olds outer inner rootc
    refine go_free low₂ fun dir => ?_
    have low : ageAt j o D a m i+1 < j.s.U := by omega
    have q1 : 1 ≤ j.s.Q := by have := two_le j; omega
    by_cases hd : dir = D
    · subst hd
      unfold looseAt
      rw [spot_out]
      intro sib
      refine wing_loose q1 sib on.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun c0 ynm eq => (olds c0).2 ⟨by omega,⟨sib.2.1,ynm⟩,eq⟩)
        (fun _ yw (aw : away j.s dir (j.data (spot j o dir ((m+1:ℕ):ℤ)) (date a i)).repair.addr.val = _) =>
          outer ⟨yw,by have := on.2; rw [aw,this]; push_cast; rfl⟩)
        (fun h => absurd h (by cases dir <;> simp))
    · have hd' : dir = !D := by cases dir <;> cases D <;> simp at hd ⊢
      subst hd'
      unfold looseAt
      rw [spot_in m1]
      intro sib
      refine wing_loose q1 sib on.1 (j.data _ _).core.property (j.data _ _).core.property low
        (fun c0 ynm eq => (olds c0).1 ⟨by omega,⟨sib.2.1,ynm⟩,eq⟩)
        (fun h => absurd h (by cases D <;> simp))
        (fun _ yk (aw : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.addr.val =
          away j.s D (j.data (spot j o D (m:ℤ)) (date a i)).repair.addr.val-1) _ => ?_)
      rcases yk with yw|ym
      · exact inner ⟨yw,by have := on.2; omega⟩
      · have z : away j.s D (j.data (spot j o D ((m-1:ℕ):ℤ)) (date a i)).repair.addr.val = 0 := by
          rw [ym.2]; exact away_end j.s D
        have := on.2
        obtain rfl : m = 1 := by omega
        exact rootc rfl ⟨ym.1,ym.2⟩
  · intro k b c ob far near cN oc
    exact (sites k ob.1).short ob.2 far near cN oc.2
  · intro m b c far cN all h
    have := burnt (site m b (all b le_rfl (by omega))) far cN (fun i x y => wing_arm (all i x y).1)
    unfold ageAt at h
    omega
  · intro m n _
    exact Nat.succ_le_of_lt (j.data _ _).repair.age.isLt
  · intro m n nN off new
    have S := site m _ new
    exact S.green nN (fun h => step m n nN off new (S.wing_back nN new.1 h.1)) (wing_arm new.1)
  · have q1 : 1 ≤ j.s.Q := by have := two_le j; omega
    refine ⟨setIn j o D a,fun m i m1 mQ _ iN on at2 out inn root => ?_,fun m b c m1 mQ _ bc cN al => ?_⟩
    · have cut : j.s.U = stopAt j.s+10200000000*j.s.Q := (Gap15.funded.fit (site m i on).fund).2.2 |> fun h => by
        simpa [shrinkAges] using h
      exact strip_turn q1 (by omega) m1 on at2 out inn root
    · exact strip_rest (sites m (by omega)) (sites (m-1) (by omega)) m1 bc cN al

end
end Gacs.Paper.SteadyBirth.Ext
