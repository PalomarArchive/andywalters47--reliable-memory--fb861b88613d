module

public import Cont.ExtinctD
public import Cont.ExtinctB
public import Cont.ExtinctC

/-! The lower speed limit of an arm cell at one clean site, by dates: each upper dwell has a commit of a standing cell, whose
counter of March goes down by it while it is above 65 and whenever no neighbour holds the cell. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a N n m c : ℕ} {t u v w : Time} {D : Bool}

/-- The neighbour in direction dir does not hold the cell at x. -/
def looseAt (j : Stage p d) (x : ℤ) (t : Time) (dir : Bool) : Prop :=
  siblings (j.data x t).repair.toCell (j.data (Gap15.near j.A x dir) t).repair.toCell dir →
    siblings (plus (j.data x t).repair.toCell) (j.data (Gap15.near j.A x dir) t).repair.toCell dir

theorem unheld_of (h : ∀ dir, looseAt j x t dir) : unheld (cells (j.inputAt x t)) := by
  intro dir adj sib
  have nb := (Stage.nearby (j := j) (x := x) (t := t) (i := dir) adj).2
  have e : (cells (j.inputAt x t)).side dir = (j.data (Gap15.near j.A x dir) t).repair.toCell := by
    change ((j.inputAt x t).side dir).2.repair.toCell = _
    rw [nb]
    rfl
  rw [e] at sib ⊢
  exact h dir sib

/-- Live cells which are adjacent in a read have one color. -/
theorem adjacent_hue {dir : Bool} (l : (j.data x t).kind.live) (y : (j.data (Gap15.near j.A x dir) t).kind.live)
    (q : (j.inputAt x t).adjacent dir = true) :
    (j.data x t).repair.color = (j.data (Gap15.near j.A x dir) t).repair.color := by
  let w := atTime j.h t
  let r := Ten.neighborhood j.M.L j.M.B w x
  change (Fourteen.ports j.M.L r).adjacent dir = true at q
  have g : j.M.L.present r.center ∧ seenLetter j.M.L (r.side dir) := by
    by_contra e
    simp [Fourteen.ports,e] at q
  have n : (Ten.port j.M.L j.M.B w x dir).2 = true :=
    (unchanged _ _ _ g.1 g.2).2.symm.trans q
  by_cases some : ∃ z, Ten.neighbor j.M.L j.M.B w x dir z
  · rw [Ten.port,dite_eq_left some] at n
    obtain ⟨at₀,fit⟩ := of_decide_eq_true n
    rw [at₀] at fit
    rcases (p.fits_iff j.n (j.ground.letters _ l).1 (j.ground.letters _ y).1).mp fit with ⟨_,h|h⟩|h
    · exact absurd (show (j.data x t).kind = .latent from h) (fun e => by rw [e] at l; simp [Kind.live] at l)
    · exact absurd (show (j.data (Gap15.near j.A x dir) t).kind = .latent from h) (fun e => by rw [e] at y; simp [Kind.live] at y)
    · exact h
  rw [Ten.port_of_absent _ some] at n
  contradiction

/-- The read at date t lets the call of the cell at x count: the rule for the turn at U-2 does not stop it, and no neighbour holds the
cell or the call is one of the turn. -/
def goAt (j : Stage p d) (x : ℤ) (t : Time) : Prop :=
  ¬stopped (j.inputAt x t) ∧ ((∀ dir, looseAt j x t dir) ∨ armTurn (j.inputAt x t))

theorem go_free (low : ageOf j x t+2 < j.s.U) (h : ∀ dir, looseAt j x t dir) : goAt j x t :=
  ⟨fun q => by
    have at2 : ageOf j x t = j.s.U-2 := q.1.2.1
    omega,.inl h⟩

/-- Equal rows are read in the same way. -/
theorem same_input {i : ℕ} {b : Time} (s : ∀ y, j.A.h y b = j.A.h y (date a i)) : j.inputAt x b = j.inputAt x (date a i) := by
  have e : atTime j.h b = atTime j.h (date a i) := funext s
  unfold Stage.inputAt
  exact congrArg (fun f => j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B f x))) e

theorem wing_ng (g : wing j x D t) : (j.data x t).kind ≠ .germ := by
  have g' : (j.data x t).kind.extension D := g
  rcases g' with e|e <;> rw [e] <;> exact fun h => Kind.noConfusion h

theorem owed_pos {s : Level} (z : Control.D s) : 1 ≤ owed z := by
  have := (march_range z.marchWait).1
  unfold owed
  split_ifs <;> omega

/-- The state which a call at b reads, when the row at b is the row of date i. -/
theorem seen {i : ℕ} {b : Time} (s : ∀ y, j.A.h y b = j.A.h y (date a i)) :
    (j.inputAt x b).center.2 = j.data x (date a i) := congrArg (fun z => (j.cell z).2) (s x)

theorem loose_same {i : ℕ} {b : Time} (s : ∀ y, j.A.h y b = j.A.h y (date a i)) (dir : Bool) :
    looseAt j x b dir ↔ looseAt j x (date a i) dir := by
  have e1 : j.data x b = j.data x (date a i) := congrArg (fun z => (j.cell z).2) (s x)
  have e2 : j.data (Gap15.near j.A x dir) b = j.data (Gap15.near j.A x dir) (date a i) :=
    congrArg (fun z => (j.cell z).2) (s _)
  unfold looseAt
  rw [e1,e2]

section counts
variable {s : Level}

/-- One for a cell which no call has touched since it stood with a spoiled counter. -/
def stale (z : Control.D s) : ℕ := if z.kind.live ∧ z.kind ≠ .member ∧ 132 < owed z then 1 else 0

theorem stale_le (z : Control.D s) : stale z ≤ 1 := by unfold stale; split_ifs <;> omega

end counts

/-- A cell of another kind at the last age. -/
def oldAt (j : Stage p d) (x : ℤ) (t : Time) : Prop := arm j x t ∧ ageOf j x t+1 = j.s.U

namespace Site
variable (S : Site j x a N)
include S

/-- One date of a standing arm cell. -/
theorem wing_step (nN : n+1 ≤ N) (old : wing j x D (date a n)) (new : wing j x D (date a (n+1))) :
    j.data x (date a (n+1)) = j.data x (date a n) ∨
      (owed (j.data x (date a (n+1))) ≤ 132 ∧
        ((ageOf j x (date a (n+1)) = ageOf j x (date a n) ∧
            owed (j.data x (date a (n+1))) ≤ max (owed (j.data x (date a n))-1) 65) ∨
          (ageOf j x (date a (n+1)) = ageOf j x (date a n)+1 ∧ owed (j.data x (date a (n+1))) = 132))) := by
  by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
  · exact .inl (congrArg (fun z => (j.cell z).2) st)
  right
  have on := wing_arm new
  obtain ⟨u,r,same⟩ := S.follows nN st on.1
  have f := j.physical (atTime j.A.h u) x _ r.called
  have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
  obtain ⟨_,le,ages,keep⟩ := owed_step f (by rw [←e]; exact (wing_arm old).1) on.1 on.2 (by rw [←e]; exact wing_ng old)
  rw [←e] at ages keep
  refine ⟨le,?_⟩
  unfold ageOf
  rcases ages with q|q
  · exact .inl ⟨q,(keep q).1⟩
  · exact .inr q

/-- The owed calls of a standing cell which keeps its age do not rise above 65 again. -/
theorem owed_keep (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i))
    (same : ageOf j x (date a n) = ageOf j x (date a m)) :
    owed (j.data x (date a n)) ≤ max (owed (j.data x (date a m))) 65 := by
  induction n, mn using Nat.le_induction with
  | base => omega
  | succ n mn ih =>
    have k1 := (S.keeps mn (by omega) fun i x y => wing_arm (all i x (by omega))).2
    have k2 := (S.keeps (m := n) (n := n+1) (by omega) nN fun i x y => wing_arm (all i (by omega) y)).2
    have i1 := ih (by omega) (fun i x y => all i x (by omega)) (by omega)
    rcases S.wing_step nN (all n mn (by omega)) (all (n+1) (by omega) le_rfl) with q|⟨_,⟨_,q⟩|⟨q,_⟩⟩
    · rw [q]; exact i1
    · omega
    · omega

/-- After its first change a cell owes at most a full counter. -/
theorem owed_cap (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i))
    (start : owed (j.data x (date a m)) ≤ 132) : owed (j.data x (date a n)) ≤ 132 := by
  induction n, mn using Nat.le_induction with
  | base => exact start
  | succ n mn ih =>
    have i1 := ih (by omega) (fun i x y => all i x (by omega))
    rcases S.wing_step nN (all n mn (by omega)) (all (n+1) (by omega) le_rfl) with q|⟨q,_⟩
    · rw [q]; exact i1
    · exact q

/-- The kind does not change. -/
theorem kind_keep (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i)) :
    (j.data x (date a n)).kind = (j.data x (date a m)).kind := by
  induction n, mn using Nat.le_induction with
  | base => rfl
  | succ n mn ih =>
    have i1 := ih (by omega) (fun i x y => all i x (by omega))
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · rw [←i1]; exact congrArg (fun z => (j.cell z).2.kind) st
    have on := wing_arm (all (n+1) (by omega) le_rfl)
    obtain ⟨u,r,same⟩ := S.follows nN st on.1
    have f := j.physical (atTime j.A.h u) x _ r.called
    have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have k := (arm_motion f (by rw [←e]; exact (wing_arm (all n mn (by omega))).1) on.1 on.2).2.1
    rw [←e] at k
    exact k.symm.trans i1

/-- **Each call in a run of dates does its work.** A count which every call of the standing cell lowers is zero after
one upper dwell for each unit, and one more. -/
theorem served {K : ℕ} (work : Control.D j.s → ℕ) (size : ∀ z, work z ≤ K) (mn : m+(K+1)*highN j.s ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i))
    (act : ∀ i, m ≤ i → i ≤ n → ∀ b : Time, (∀ y, j.A.h y b = j.A.h y (date a i)) → ∀ z : Control.D j.s,
      Control.Follows (j.inputAt x b) z → work z = 0 ∨ work z < work (j.data x (date a i))) :
    work (j.data x (date a n)) = 0 := by
  have run := S.checks nN all
  refine Fourteen.ready run (work := fun z => work (j.cell z).2) (fun _ => size _) ?_ ?_
  · intro b z l r action
    obtain ⟨i,mi,iN,_,s⟩ := grid_of (j := j) l r
    have k := act i mi iN b s _ (j.physical _ _ _ action)
    change work (j.cell z).2 = 0 ∨ work (j.cell z).2 < work (j.cell (j.A.h x b)).2
    rw [s x]
    exact k
  · change date a m+((K:Time)+1)*((highN j.s:ℕ):Time) ≤ date a n
    unfold date
    exact_mod_cast (by omega : a+m+(K+1)*highN j.s ≤ a+n)

/-- A new arm cell starts with its counter in the last half. -/
theorem birth (nN : n+1 ≤ N) (old : ¬wing j x D (date a n)) (new : wing j x D (date a (n+1))) :
    owed (j.data x (date a (n+1))) = 65 := by
  have on := wing_arm new
  have ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n) := fun e => old (by
    have e' : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) e
    unfold wing; rw [←e']; exact new)
  obtain ⟨u,r,same⟩ := S.follows nN ch on.1
  have call := j.physical (atTime j.A.h u) x _ r.called
  have dark : ¬(atCell j.A ⟨x,u⟩).kind.live := by
    intro l
    have k := (arm_motion call l on.1 on.2).2.1
    refine old ?_
    have e' : j.data x u = j.data x (date a n) := congrArg (fun z => (j.cell z).2) same
    unfold wing
    rw [←e']
    exact k ▸ new
  have prior := (j.table S.fund).latent r.called dark on.1
  have ph := first_phase call prior on.1 (wing_ng new) on.2
  have ph' : marchLeft (j.data x (date a (n+1))).marchWait = pause ∧
      (j.data x (date a (n+1))).repair.frozen.val = 0 := ph
  have e : owed (j.data x (date a (n+1))) = marchLeft (j.data x (date a (n+1))).marchWait := ite_eq_left ph'.2
  rw [e]
  exact ph'.1

/-- After two upper dwells in the window a standing cell owes at most a full counter. -/
theorem fresh (late : 2*highN j.s ≤ n) (nN : n ≤ N) (on : wing j x D (date a n)) : owed (j.data x (date a n)) ≤ 132 := by
  obtain ⟨f,fn,all,st⟩ := run_start (P := fun i => wing j x D (date a i)) on
  by_cases early : f+2*highN j.s ≤ n
  · have arms : ∀ i, n-2*highN j.s ≤ i → i ≤ n → arm j x (date a i) := fun i x y => wing_arm (all i (by omega) y)
    have z0 := S.served stale stale_le (by omega : n-2*highN j.s+(1+1)*highN j.s ≤ n) nN arms (by
      intro i mi iN b s z f'
      left
      refine ite_eq_right (fun h => ?_)
      have e := seen (x := x) s
      have := (owed_step f' (by rw [e]; exact (arms i mi iN).1) h.1 h.2.1
        (by rw [e]; exact wing_ng (all i (by omega) iN))).2.1
      omega)
    by_contra big
    have : stale (j.data x (date a n)) = 1 := ite_eq_left ⟨(wing_arm on).1,(wing_arm on).2,by omega⟩
    omega
  · have f1 : 1 ≤ f := by omega
    have off : ¬wing j x D (date a (f-1)) := st.resolve_left (by omega)
    have b := S.birth (n := f-1) (by omega) off (by rw [Nat.sub_add_cancel f1]; exact all f le_rfl fn)
    rw [Nat.sub_add_cancel f1] at b
    exact S.owed_cap fn nN all (by omega)

/-- **The last change of a standing cell** is less than an upper dwell back, and its read saw the cell of the date before. -/
theorem last_change (mn : m+highN j.s ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    ∃ w u, m ≤ w ∧ w+1 ≤ n ∧ n < w+1+highN j.s ∧ PhysicalRead j.A x u (date a (w+1)) ∧ j.A.h x u = j.A.h x (date a w) ∧
      ∀ i, w+1 ≤ i → i ≤ n → j.A.h x (date a i) = j.A.h x (date a (w+1)) := by
  have live := (all n (by omega) le_rfl).1
  have warm := S.warm
  have big : j.A.M.P.upper ≤ date a n := by
    change ((highN j.s:ℕ):Time) ≤ ((a+n:ℕ):Time)
    exact_mod_cast (by omega : highN j.s ≤ a+n)
  have view : viewed j.A x (date a n) := by
    intro v e f
    refine S.tests x (.inl rfl) v ((date_le.mpr (Nat.zero_le n)).trans (f.le.trans ?_)) (e.trans (date_le.mpr nN))
    exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 4)) _
  obtain ⟨b,bn,lim,sb⟩ := recent_live j.ground view live big
  obtain ⟨v,vn,sv,same,last⟩ := latest j.ground.regular.right j.ground.regular.finite x (date a n)
  have bv := last b bn sb
  obtain ⟨q,rfl⟩ := switches_integer j.gridline sv
  have q1 : q ≤ a+n := by unfold date at vn; exact_mod_cast vn
  have q2 : a+n < q+highN j.s := by
    have : ((a+n:ℕ):Time) < ((q+highN j.s:ℕ):Time) := by
      rw [Nat.cast_add q]
      exact lim.trans_le (add_le_add_left bv _)
    exact_mod_cast this
  obtain ⟨w,rfl⟩ : ∃ w, q = a+(w+1) := ⟨q-a-1,by omega⟩
  have stay (i : ℕ) (l : w+1 ≤ i) (h : i ≤ n) : j.A.h x (date a i) = j.A.h x (date a (w+1)) := by
    by_contra ne
    obtain ⟨y,y1,y2,sy⟩ := change_between j.ground.regular.right (date_le.mpr l) ne
    exact y1.not_ge (last y (y2.trans (date_le.mpr h)) sy)
  obtain ⟨u,r⟩ := S.read_at (n := w) (by omega) sv (by
    have := stay n (by omega) le_rfl
    change (j.A.F (j.A.h x (date a (w+1)))).kind.live
    rw [← this]; exact live)
  refine ⟨w,u,by omega,by omega,by omega,r,?_,stay⟩
  rcases le_total u (date a w) with q|q
  · exact (r.held _ q (date_lt.mpr (Nat.lt_succ_self w))).symm
  · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
    have : i = w := by
      have := date_lt.mp (b.trans_lt r.before)
      omega
    rw [s,this]

omit S in
/-- The date of the row which a read saw, less than an upper dwell before its commit. -/
theorem read_grid {w : ℕ} (late : highN j.s ≤ w+1) (r : PhysicalRead j.A x u (date a (w+1))) :
    ∃ g, g ≤ w ∧ w+1 ≤ g+highN j.s ∧ ∀ y, j.A.h y u = j.A.h y (date a g) := by
  have split : date a (w+1) = date a (w+1-highN j.s)+((highN j.s:ℕ):Time) := by
    unfold date
    rw [←Nat.cast_add]
    congr 1
    omega
  have lo : date a (w+1-highN j.s) ≤ u := by
    have up : date a (w+1) ≤ u+((highN j.s:ℕ):Time) := r.short.le
    rw [split] at up
    exact le_of_add_le_add_right up
  obtain ⟨g,gl,_,gb,s⟩ := grid_of (j := j) lo r.before.le
  have := date_lt.mp (gb.trans_lt r.before)
  exact ⟨g,by omega,by omega,s⟩

/-- **The counter of an arm cell by dates**, while it stands at one age below the last. -/
theorem ticks (early : highN j.s ≤ m) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i))
    (same : ageOf j x (date a n) = ageOf j x (date a m)) (low : ageOf j x (date a n)+1 < j.s.U) :
    Ticks (highN j.s) m n (fun i => owed (j.data x (date a i))) (fun i => goAt j x (date a i)) := by
  have arms : ∀ i, m ≤ i → i ≤ n → arm j x (date a i) := fun i x y => wing_arm (all i x y)
  have ages (i : ℕ) (mi : m ≤ i) (iN : i ≤ n) : ageOf j x (date a i) = ageOf j x (date a m) := by
    have k1 := (S.keeps mi (by omega) fun q x y => arms q x (by omega)).2
    have k2 := (S.keeps iN nN fun q x y => arms q (by omega) y).2
    omega
  refine ⟨fun i mi iN => ?_,fun b mb bn => S.owed_keep mb (by omega) (fun q x y => all q x (by omega)) (ages b mb bn)⟩
  obtain ⟨w,u,mw,wi,iw,r,hu,stay⟩ := S.last_change (m := m) (n := i) mi (by omega) (fun q x y => arms q x (by omega))
  obtain ⟨g,gw,wg,s⟩ := read_grid (by omega) r
  have f := j.physical (atTime j.A.h u) x _ r.called
  have e : j.data x (date a w) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) hu.symm
  have on := arms (w+1) (by omega) (by omega)
  obtain ⟨_,_,_,keep⟩ := owed_step f (by rw [←e]; exact (arms w mw (by omega)).1) on.1 on.2
    (by rw [←e]; exact wing_ng (all w mw (by omega)))
  have keep' : (j.data x (date a (w+1))).repair.age.val = (j.data x (date a w)).repair.age.val →
      owed (j.data x (date a (w+1))) ≤ max (owed (j.data x (date a w))-1) 65 ∧
        (unheld (cells (j.inputAt x u)) ∨ armTurn (j.inputAt x u) → ¬stopped (j.inputAt x u) →
          (j.data x (date a w)).repair.age.val < j.s.U-1 →
            owed (j.data x (date a (w+1))) < owed (j.data x (date a w))) := by
    rw [e]; exact keep
  have a1 := ages w mw (by omega)
  have a2 := ages (w+1) (by omega) (by omega)
  have an := ages n (by omega) le_rfl
  unfold ageOf at a1 a2 an low
  have low' : (j.data x (date a n)).repair.age.val+1 < j.s.U := low
  have k := keep' (by omega)
  have ei : j.data x (date a i) = j.data x (date a (w+1)) := congrArg (fun z => (j.cell z).2) (stay i wi le_rfl)
  refine ⟨g,w+1,by omega,by omega,wi,iw,wg,?_,fun fr => ?_⟩
  · rw [ei,Nat.add_sub_cancel]
    exact k.1
  · rw [ei,Nat.add_sub_cancel]
    have I := same_input (x := x) s
    exact k.2 (fr.2.imp (fun h => unheld_of fun dir => (loose_same s dir).mpr (h dir)) fun h => I ▸ h) (I ▸ fr.1) (by omega)

/-- **The counter of a new arm cell by dates**: it reads nothing older than itself. -/
theorem sparks (off : ¬wing j x D (date a m)) (nN : n ≤ N) (all : ∀ i, m+1 ≤ i → i ≤ n → wing j x D (date a i))
    (same : ageOf j x (date a n) = ageOf j x (date a (m+1))) (low : ageOf j x (date a n)+1 < j.s.U) :
    Sparks (highN j.s) (m+1) n (fun i => owed (j.data x (date a i))) (fun i => goAt j x (date a i)) := by
  have arms : ∀ i, m+1 ≤ i → i ≤ n → arm j x (date a i) := fun i x y => wing_arm (all i x y)
  have ages (i : ℕ) (mi : m+1 ≤ i) (iN : i ≤ n) : ageOf j x (date a i) = ageOf j x (date a (m+1)) := by
    have k1 := (S.keeps mi (by omega) fun q x y => arms q x (by omega)).2
    have k2 := (S.keeps iN nN fun q x y => arms q (by omega) y).2
    omega
  refine ⟨fun i mi iN => ?_,fun b mb bn => S.owed_keep mb (by omega) (fun q x y => all q x (by omega)) (ages b mb bn)⟩
  obtain ⟨w,u,mw,wi,iw,r,hu,stay⟩ := S.last_change (m := m+1) (n := i) mi (by omega) (fun q x y => arms q x (by omega))
  have born : date a (m+1) ≤ u := by
    by_contra lt
    rw [not_le] at lt
    have back : j.A.h x (date a m) = j.A.h x u := by
      rcases le_total u (date a m) with q|q
      · exact r.held _ q (date_lt.mpr (by omega))
      · obtain ⟨i',l,h,b,s⟩ := grid_of (j := j) q lt.le
        have : i' = m := by
          have := date_lt.mp (b.trans_lt lt)
          omega
        rw [s,this]
    refine off ?_
    have e' : j.data x (date a m) = j.data x (date a w) := congrArg (fun z => (j.cell z).2) (back.trans hu)
    unfold wing
    rw [e']
    exact all w mw (by omega)
  obtain ⟨g,gl,_,gb,s⟩ := grid_of (j := j) born r.before.le
  have gw := date_lt.mp (gb.trans_lt r.before)
  have f := j.physical (atTime j.A.h u) x _ r.called
  have e : j.data x (date a w) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) hu.symm
  have on := arms (w+1) (by omega) (by omega)
  obtain ⟨_,_,_,keep⟩ := owed_step f (by rw [←e]; exact (arms w mw (by omega)).1) on.1 on.2
    (by rw [←e]; exact wing_ng (all w mw (by omega)))
  have keep' : (j.data x (date a (w+1))).repair.age.val = (j.data x (date a w)).repair.age.val →
      owed (j.data x (date a (w+1))) ≤ max (owed (j.data x (date a w))-1) 65 ∧
        (unheld (cells (j.inputAt x u)) ∨ armTurn (j.inputAt x u) → ¬stopped (j.inputAt x u) →
          (j.data x (date a w)).repair.age.val < j.s.U-1 →
            owed (j.data x (date a (w+1))) < owed (j.data x (date a w))) := by
    rw [e]; exact keep
  have a1 := ages w mw (by omega)
  have a2 := ages (w+1) (by omega) (by omega)
  have an := ages n (by omega) le_rfl
  unfold ageOf at a1 a2 an low
  have low' : (j.data x (date a n)).repair.age.val+1 < j.s.U := low
  have k := keep' (by omega)
  have ei : j.data x (date a i) = j.data x (date a (w+1)) := congrArg (fun z => (j.cell z).2) (stay i wi le_rfl)
  refine ⟨g,w+1,gl,by omega,wi,iw,fun fr => ?_⟩
  rw [ei,Nat.add_sub_cancel]
  have I := same_input (x := x) s
  exact k.2 (fr.2.imp (fun h => unheld_of fun dir => (loose_same s dir).mpr (h dir)) fun h => I ▸ h) (I ▸ fr.1) (by omega)

/-- **A cell at the last age does not come back soon.** After 267 upper dwells it is gone, and a new one needs more than
a thousand dwells to get there. -/
theorem short {q1 q : ℕ} (o1 : oldAt j x (date a q1)) (far : q1+267*highN j.s ≤ q) (near : q ≤ q1+1000*highN j.s)
    (qN : q ≤ N) : ¬oldAt j x (date a q) := by
  intro o2
  obtain ⟨f,fq,all,st⟩ := run_start (P := fun i => arm j x (date a i)) o2.1
  by_cases early : f ≤ q1
  · have := burnt S far qN (fun i x y => all i (by omega) y)
    have := o1.2
    omega
  · have f1 : 1 ≤ f := by omega
    have off : ¬arm j x (date a (f-1)) := st.resolve_left (by omega)
    have y := S.young (n := f-1) (by omega) off (by rw [Nat.sub_add_cancel f1]; exact all f le_rfl fq)
    rw [Nat.sub_add_cancel f1] at y
    have go := S.speed fq qN all
    have top := tread_low (j.data x (date a q))
    have bot := tread_high (j.data x (date a f))
    have r := ratio j.s
    have lp := low_pos j.s
    have two := two_le j
    have cut : j.s.U = stopAt j.s+10200000000*j.s.Q := (Gap15.funded.fit S.fund).2.2 |> fun h => by
      simpa [shrinkAges] using h
    have o2' := o2.2
    unfold ageOf at y o2'
    have a1 := Nat.mul_le_mul_left (lowN j.s) (show 132*(j.s.U-1) ≤ tread (j.data x (date a q)) by omega)
    have a2 := Nat.mul_le_mul_left (lowN j.s) (show tread (j.data x (date a f))+1 ≤ 132*stopAt j.s+133 by omega)
    have a3 := Nat.mul_le_mul_left (lowN j.s) (show 132*stopAt j.s+133+1004 ≤ 132*(j.s.U-1) by omega)
    rw [Nat.mul_add] at a3
    omega

/-- A new cell of another kind is below the last age. -/
theorem green (nN : n+1 ≤ N) (old : ¬arm j x (date a n)) (new : arm j x (date a (n+1))) :
    ageOf j x (date a (n+1))+2 < j.s.U := by
  have y := S.young nN old new
  have two := two_le j
  have cut : j.s.U = stopAt j.s+10200000000*j.s.Q := (Gap15.funded.fit S.fund).2.2 |> fun h => by
    simpa [shrinkAges] using h
  omega

/-- The color of an arm cell does not change. -/
theorem hue_keep (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → wing j x D (date a i)) :
    (j.data x (date a n)).repair.color = (j.data x (date a m)).repair.color := by
  induction n, mn using Nat.le_induction with
  | base => rfl
  | succ n mn ih =>
    have i1 := ih (by omega) (fun i x y => all i x (by omega))
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · rw [←i1]; exact congrArg (fun z => (j.cell z).2.repair.color) st
    have on := wing_arm (all (n+1) (by omega) le_rfl)
    obtain ⟨u,r,same⟩ := S.follows nN st on.1
    have f : Follows (j.readControl x u) (j.cell (j.A.h x (date a (n+1)))).2 := j.physical (atTime j.A.h u) _ _ r.called
    have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have l : (j.readControl x u).center.2.kind.live := by rw [←e]; exact (wing_arm (all n mn (by omega))).1
    have head := f.head on.1.1
    have tint : (j.cell (j.A.h x (date a (n+1)))).2.repair.color = (cells (j.readControl x u)).center.color := by
      rcases (f.survivor l on.1).2 with ⟨_,eq⟩|⟨_,_,eq⟩
      · rw [eq] at head
        exact (congrArg Head.color head :)
      · rw [eq] at head
        exact (congrArg Head.color head :)
    refine Eq.trans ?_ i1
    rw [e]
    exact tint

/-- A live neighbour of the same color at the distance of one body is seen. -/
theorem sees (iN : n ≤ N) (l : (j.data x (date a n)).kind.live) {dir : Bool}
    (y : (j.data (Gap15.near j.A x dir) (date a n)).kind.live)
    (hue : (j.data x (date a n)).repair.color = (j.data (Gap15.near j.A x dir) (date a n)).repair.color) : (j.inputAt x (date a n)).adjacent dir = true := by
  have g := (S.tests x (.inl rfl) (date a n) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr iN)).2
  exact observesSide (j := dir) j.issuer (j.ground.regular.legal _) g (j.ground.letters _ l).1 (j.ground.letters _ y) (p.fits_ink j.n hue)

end Site
end
end Gacs.Paper.SteadyBirth.Ext
