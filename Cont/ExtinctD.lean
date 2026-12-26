module

public import Cont.Sides
public import Gacs.Paper.Frontier.DuetSafeIssuer
public import Cont.ExtinctA

/-! The facts on one clean site which the lifetime bound of the arms needs. They are those of `Dry`, `March`, `Arms`, `Arc`,
`Source` and `Fill`, repeated word for word in the namespace `Ext`, because those files import more of the library than the
memory limit of the check allows on a quiet machine. `Ext.Site` has the fields of `Site`, `Ext.arm` is `arm`, and so on. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ}

theorem two_le (j : Stage p d) : 2 ≤ j.s.Q := by have := (Twelve.stages j.s).1; omega

/-- A live cell which is not a member. -/
def arm (j : Stage p d) (x : ℤ) (t : Time) : Prop :=
  (j.A.F (j.A.h x t)).kind.live ∧ (j.A.F (j.A.h x t)).kind ≠ .member

/-- The raw address. -/
def rawAt (j : Stage p d) (x : ℤ) (t : Time) : ℤ := (atCell j.A ⟨x,t⟩).addr.val

/-- 132 for each age and one for each call already waited. -/
def tread {s : Level} (z : Control.D s) : ℕ := 132*z.repair.age.val+(133-marchLeft z.marchWait)

theorem tread_low {s : Level} (z : Control.D s) : 132*z.repair.age.val ≤ tread z := by unfold tread; omega
theorem tread_high {s : Level} (z : Control.D s) : tread z ≤ 132*z.repair.age.val+132 := by
  have := (march_range z.marchWait).1
  unfold tread; omega

section call
variable {s : Level} {w : Ten.Input (Control.S s)} {d : Control.D s}

/-- One call adds at most one. -/
theorem tread_step (call : Follows w d) (old : w.center.2.kind.live) (live : d.kind.live) (out : d.kind ≠ .member) :
    tread d ≤ tread w.center.2+1 := by
  have age := (arm_motion call old live out).2.2.2
  have count := arm_clock call old live out
  have spent : w.center.2.marchWait.val ≤ d.marchWait.val+1 := by rw [count]; exact march_spent w
  have r := march_range w.center.2.marchWait
  have r' := march_range d.marchWait
  have eq : w.center.2.repair.age = (cells w).center.age := rfl
  have p : p₁ = 132 := rfl
  by_cases same : (movement w).1.age = (cells w).center.age
  · have : d.repair.age.val = w.center.2.repair.age.val := by rw [←age,same,eq]
    unfold tread
    rw [this]
    have : marchLeft w.center.2.marchWait ≤ marchLeft d.marchWait+1 := by
      by_cases z : w.center.2.marchWait.val = 0
      · have full : marchClock w = loaded p₁ ∨ marchClock w = w.center.2.marchWait := by
          unfold marchClock movement marchStep waitStep
          simp only [z]
          split_ifs <;> simp_all
        rw [←count] at full
        rcases full with h|h
        · rw [h]; unfold marchLeft loaded; simp [z,p]
        · rw [h]; omega
      · unfold marchLeft at *
        rw [ite_eq_right z] at *
        split <;> omega
    omega
  · have fire : (waitStep true w.center.2.marchWait).1 = true ∧ mayMarch (cells w) := by
      by_contra q
      apply same
      unfold movement marchStep
      dsimp only
      rw [ite_eq_right q]
    have one : w.center.2.marchWait.val = 1 := by
      have := fire.1
      simp only [waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq] at this
      split_ifs at this
      assumption
    have full := march_fires w one fire.2
    rw [←count] at full
    have up : d.repair.age.val ≤ w.center.2.repair.age.val+1 := by
      rw [←age]
      have := fire.2
      unfold movement marchStep
      dsimp only
      rw [ite_eq_left fire]
      exact (plus_age this.2.1).1.le
    unfold tread
    rw [full]
    have a : marchLeft (loaded p₁) = 132 := by decide
    have b : marchLeft w.center.2.marchWait = 1 := by unfold marchLeft; rw [one]; rfl
    rw [a,b]
    omega

end call

variable {j : Stage p d} {x : ℤ} {a N n m c : ℕ} {t u v w : Time} {D : Bool}

/-- An arm keeps its address, and its age does not fall. -/
theorem arm_keeps {w : Ten.Input (Control.S j.s)} {z : Control.D j.s} (call : Control.Follows w z)
    (old : w.center.2.kind.live) (live : z.kind.live) (out : z.kind ≠ .member) :
    w.center.2.repair.addr = z.repair.addr ∧ w.center.2.repair.age.val ≤ z.repair.age.val := by
  obtain ⟨_,_,addr,age⟩ := arm_motion call old live out
  refine ⟨addr,?_⟩
  rw [←age]
  unfold Control.movement Control.marchStep
  dsimp only
  split
  · rename_i h
    have := (plus_age h.2.2.1).1
    change (Control.cells w).center.age.val ≤ _
    omega
  · exact le_rfl

/-- A clean site with clean neighbours. -/
structure Site (j : Stage p d) (x : ℤ) (a N : ℕ) : Prop where
  fund : funded j.s
  warm : 6*highN j.s ≤ a
  tests : ∀ y, (y = x ∨ ∃ i, y = Gap15.near j.A x i) → ∀ v : Time, date a 0 ≤ v+4*j.s.high → v ≤ date a N →
    tested j.A ⟨y,v⟩ ∧ guard j.A.M j.A.h y v true

def ageOf (j : Stage p d) (x : ℤ) (t : Time) : ℕ := (j.data x t).repair.age.val

theorem step_switch (h : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n)) : switch j.A.h x (date a (n+1)) := by
  have := next_date (j := j) (z := x) (k := 0) (a := a) (n := n) (by simpa [pt] using h)
  simpa [pt] using this

namespace Site
variable (S : Site j x a N)
include S

theorem read_at (nN : n+1 ≤ N) (sw : switch j.A.h x (date a (n+1)))
    (live : (j.A.F (j.A.h x (date a (n+1)))).kind.live) :
    ∃ u : Time, PhysicalRead j.A x u (date a (n+1)) := by
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨w,start,next,_⟩ := prior g.regular.finite pos sw
  have test := S.tests x (.inl rfl) (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have old : j.A.M.L.present (j.A.h x w) := by
    rcases Fifteen.prior_live j.A g test.1 live with ⟨q,_⟩|⟨r,hr,r₀⟩
    · exact (pos.ne' q).elim
    have pred₀ : leftValue j.A.h x (date a (n+1)) (j.A.h x w) :=
      ⟨w,next.1,fun _ l₀ d₀ => throughout g.regular.right next l₀.le d₀⟩
    rwa [left_unique pred₀ hr]
  obtain ⟨u,wu,lag,short,eq,call⟩ := observation g.tests g.regular.right g.regular.finite start next old test.2
  have ub := (lt_add_of_pos_right u (div_pos j.A.M.P.pos (by norm_num) : 0 < j.A.M.P.lower/4)).trans_le lag
  exact ⟨u,⟨ub,short,call,fun _ d z => (throughout g.regular.right next (wu.le.trans d) z).trans eq.symm,
    fun _ p z q => z.not_ge (next.2.2 _ (wu.trans p) q)⟩⟩

/-- Two changes of a live cell are a lower dwell apart. -/
theorem spaced (nN : n+1 ≤ N) (cn : c ≤ n) (first : switch j.A.h x (date a c)) (sw : switch j.A.h x (date a (n+1)))
    (live : (j.A.F (j.A.h x (date a n))).kind.live) : c+lowN j.s ≤ n+1 := by
  have g := j.ground
  have pos : (0:Time) < date a (n+1) := by unfold date; exact_mod_cast Nat.succ_pos _
  obtain ⟨v,start,next,last⟩ := prior g.regular.finite pos sw
  have test := S.tests x (.inl rfl) (date a (n+1)) ((date_le.mpr (Nat.zero_le _)).trans le_self_add) (date_le.mpr nN)
  have wv := last _ (date_lt.mpr (by omega)) first
  have vn : v ≤ date a n := by
    obtain ⟨m,rfl⟩ := switches_integer j.gridline start
    have := next.1
    unfold date at this ⊢
    rw [Nat.cast_lt] at this
    rw [Nat.cast_le]
    omega
  have old : j.A.M.L.present (j.A.h x v) := by
    have l := live
    rw [throughout g.regular.right next vn (date_lt.mpr (Nat.lt_succ_self n))] at l
    exact (g.letters _ l).1
  have low := lower g.tests start next old (own_guard _ test.2)
  have : date a c+((lowN j.s:ℕ):Time) ≤ date a (n+1) := (add_le_add_left wv _).trans low
  unfold date at this
  have : a+c+lowN j.s ≤ a+(n+1) := by exact_mod_cast this
  omega

/-- The read before a change saw the cell of the date before. -/
theorem follows (nN : n+1 ≤ N) (ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n))
    (live : (j.A.F (j.A.h x (date a (n+1)))).kind.live) :
    ∃ u, PhysicalRead j.A x u (date a (n+1)) ∧ j.A.h x u = j.A.h x (date a n) := by
  obtain ⟨u,r⟩ := S.read_at nN (step_switch ch) live
  refine ⟨u,r,?_⟩
  rcases le_total u (date a n) with q|q
  · exact (r.held _ q (date_lt.mpr (Nat.lt_succ_self n))).symm
  · obtain ⟨i,l,_,b,s⟩ := grid_of (j := j) q r.before.le
    have : i = n := by
      have := date_lt.mp (b.trans_lt r.before)
      omega
    rw [s,this]

/-- The speed limit in dates. -/
theorem speed (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    lowN j.s*tread (j.data x (date a n)) ≤ lowN j.s*(tread (j.data x (date a m))+1)+(n-m) := by
  suffices h : ∃ c, m ≤ c ∧ c ≤ n ∧ ((c = m ∧ tread (j.data x (date a n)) = tread (j.data x (date a m))) ∨
      (switch j.A.h x (date a c) ∧
        lowN j.s*tread (j.data x (date a n)) ≤ lowN j.s*(tread (j.data x (date a m))+1)+(c-m))) by
    obtain ⟨c,mc,cn,⟨_,e⟩|⟨_,e⟩⟩ := h
    · rw [e,mul_add]; omega
    · omega
  induction n, mn using Nat.le_induction with
  | base => exact ⟨m,le_rfl,le_rfl,.inl ⟨rfl,rfl⟩⟩
  | succ n mn ih =>
    obtain ⟨c,mc,cn,h⟩ := ih (by omega) fun i l e => all i l (by omega)
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · have e : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
      exact ⟨c,mc,by omega,by rwa [e]⟩
    have old := all n mn (by omega)
    have new := all (n+1) (by omega) le_rfl
    obtain ⟨u,r,same⟩ := S.follows nN st new.1
    have f := j.physical (atTime j.A.h u) x _ r.called
    have e : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have up : tread (j.data x (date a (n+1))) ≤ tread (j.data x (date a n))+1 := by
      rw [e]
      refine tread_step f ?_ new.1 new.2
      rw [←e]; exact old.1
    refine ⟨n+1,by omega,le_rfl,.inr ⟨step_switch st,?_⟩⟩
    have mul := Nat.mul_le_mul_left (lowN j.s) up
    rcases h with ⟨rfl,h⟩|⟨sw,h⟩
    · rw [h] at mul; omega
    · have := S.spaced nN cn sw (step_switch st) old.1
      rw [mul_add,mul_one] at mul
      omega

/-- A new cell of another kind is not older than the end of the growth window. -/
theorem young (nN : n+1 ≤ N) (old : ¬arm j x (date a n)) (new : arm j x (date a (n+1))) :
    ageOf j x (date a (n+1)) ≤ stopAt j.s := by
  have ch : j.A.h x (date a (n+1)) ≠ j.A.h x (date a n) := fun e => old (by unfold arm; rw [←e]; exact new)
  obtain ⟨u,r,same⟩ := S.follows nN ch new.1
  have f := j.table S.fund
  have dark : ¬(atCell j.A ⟨x,u⟩).kind.live := by
    intro l
    have call := j.physical (atTime j.A.h u) x _ r.called
    have k := (arm_motion call l new.1 new.2).2.1
    refine old ⟨?_,?_⟩ <;> rw [←same]
    · exact l
    · intro q
      exact new.2 (k.symm.trans q)
  have held : Gap15.holdsUntil j.A x u (date a (n+1)) := fun _ h => r.held _ h.1 h.2
  have live : (atCell j.A ⟨x,date a (n+1)⟩).kind.live := new.1
  change (ageAt j.A ⟨x,date a (n+1)⟩).val ≤ _
  by_cases germ : (atCell j.A ⟨x,date a (n+1)⟩).kind = .germ
  · rcases f.inward r.called held dark live (.inl germ) with ⟨_,zero⟩|⟨dir,v₀⟩
    · omega
    have gift := v₀.germWish germ
    have back : date a 0 ≤ u+j.s.high := (date_le.mpr (Nat.zero_le _)).trans r.short.le
    have warm : j.A.M.P.upper ≤ u := by
      have w := S.warm
      have : date a 0 = ((a:ℕ):Time) := by unfold date; simp
      rw [this] at back
      have six : (6:Time)*j.s.high ≤ ((a:ℕ):Time) := by
        change (6:Time)*((highN j.s:ℕ):Time) ≤ _
        exact_mod_cast w
      have : j.s.high+j.s.high ≤ u+j.s.high := by
        refine le_trans ?_ (six.trans back)
        rw [←two_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
      exact le_of_add_le_add_right this
    have obs : viewed j.A (Gap15.near j.A x dir) u := by
      intro v e g
      refine S.tests _ (.inr ⟨dir,rfl⟩) v (back.trans ?_) (e.trans (r.before.le.trans (date_le.mpr nN)))
      refine (add_le_add_left (le_of_lt g) _).trans ?_
      change v+j.s.high+j.s.high ≤ _
      rw [add_assoc,←two_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    obtain ⟨_,_,_,written⟩ := recent_input j.ground obs (by rw [gift.1]; trivial) warm
    rw [←(v₀.copy f rfl).2.2.2]
    exact j.orders.cap f written gift.1 gift.2
  · exact f.early r.called dark live ((cases_live live germ).resolve_left new.2)

theorem keeps (mn : m ≤ n) (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    rawAt j x (date a m) = rawAt j x (date a n) ∧ ageOf j x (date a m) ≤ ageOf j x (date a n) := by
  induction n, mn using Nat.le_induction with
  | base => exact ⟨rfl,le_rfl⟩
  | succ n mn ih =>
    obtain ⟨e,l⟩ := ih (by omega) fun i x y => all i x (by omega)
    by_cases st : j.A.h x (date a (n+1)) = j.A.h x (date a n)
    · have e' : j.data x (date a (n+1)) = j.data x (date a n) := congrArg (fun z => (j.cell z).2) st
      unfold rawAt atCell at *
      unfold ageOf at *
      rw [st,e']
      exact ⟨e,l⟩
    have old := all n mn (by omega)
    have new := all (n+1) (by omega) le_rfl
    obtain ⟨u,r,same⟩ := S.follows nN st new.1
    have f := j.physical (atTime j.A.h u) x _ r.called
    have back : j.data x (date a n) = (j.readControl x u).center.2 := congrArg (fun z => (j.cell z).2) same.symm
    have k := arm_keeps f (by rw [←back]; exact old.1) new.1 new.2
    have k1 : (j.data x (date a n)).repair.addr = (j.data x (date a (n+1))).repair.addr := by rw [back]; exact k.1
    have k2 : ageOf j x (date a n) ≤ ageOf j x (date a (n+1)) := by unfold ageOf; rw [back]; exact k.2
    refine ⟨e.trans ?_,l.trans k2⟩
    change ((j.data x (date a n)).repair.addr:ℤ) = ((j.data x (date a (n+1))).repair.addr:ℤ)
    rw [k1]

/-- The checked run of an arm. -/
theorem checks (nN : n ≤ N) (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) :
    Fourteen.IntervalChecks j.A.M j.A.h x (date a m) (date a n) := by
  have g := j.ground
  refine ⟨g.tests,g.regular.right,g.regular.finite,fun b l h => ?_,fun b l h => ?_⟩
  · obtain ⟨i,q,e,_,s⟩ := grid_of (j := j) l h
    rw [s]
    exact (g.letters _ (all i q e).1).1
  · exact (S.tests x (.inl rfl) b ((date_le.mpr (Nat.zero_le _)).trans (l.trans le_self_add))
      (h.trans (date_le.mpr nN))).2

end Site

/-- A growth or channel cell in direction D. -/
def wing (j : Stage p d) (x : ℤ) (D : Bool) (t : Time) : Prop := (j.data x t).kind.extension D

/-- The state of the writer y at the read u of a new arm cell with state z. -/
structure Gives (j : Stage p d) (y : ℤ) (D : Bool) (z : Control.D j.s) (u : Time) : Prop where
  live : (j.data y u).kind.live
  body : (j.data y u).kind ≠ .germ
  addr : (j.data y u).repair.addr.val = z.repair.addr.val+sign (!D)
  age : (j.data y u).repair.age.val = z.repair.age.val
  wish : (j.data y u).wish D = z.kind
  grow : z.kind = .growth D → (j.data y u).core.val.growing D = true ∧ growAt j.s < (j.data y u).repair.age.val

section call
variable {s : Level} {i : Ten.Input (Control.S s)} {z : Control.D s}

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem arm_giver (act : Control.Follows i z) (prior : i.center.2.kind = .latent) (new : z.kind.extension D) :
    let y := (i.side (!D)).2
    i.adjacent (!D) = true ∧ y.kind.live ∧ y.kind ≠ .germ ∧ y.repair.addr.val = z.repair.addr.val+sign (!D) ∧
      y.repair.age.val = z.repair.age.val ∧ y.wish D = z.kind ∧
      (z.kind = .growth D → y.core.val.growing D = true ∧ growAt s < y.repair.age.val) := by
  have live : z.kind.live := by rcases new with e|e <;> simp [e,Kind.live]
  have ng : z.kind ≠ .germ := by rcases new with e|e <;> simp [e]
  have nm : z.kind ≠ .member := by rcases new with e|e <;> simp [e]
  obtain ⟨b,c,k,rule,_,read,pos,ok,eq⟩ := act.nongerm prior live ng
  have zz : z.kind = c := congrArg (fun y : Cell s => y.kind) eq
  subst c
  obtain ⟨m,tag,take⟩ := rule.2.2.resolve_left fun h => nm h.1
  have same : b = !D := by
    rcases new with e|e <;> rw [e] at tag <;> cases m <;> simp [Fourteen.ext] at tag <;> rw [tag,Bool.not_not]
  subst b
  have request := rule.2.1
  have addr : z.repair.addr = k := congrArg (fun v : Cell s => v.addr) eq
  have age : z.repair.age.val = (i.side (!D)).2.repair.age.val := by
    have h := congrArg (fun v : Cell s => v.age.val) eq
    exact h
  let y := (i.side (!D)).2
  have raw : y.wish D = z.kind := by
    simp only [Bool.not_not] at request
    rcases new with e|e <;> rw [e] at request ⊢
    all_goals
      first
      | exact (y.other_bid D _ (by simp) (by simp)).mp request
      | (change (if y.wish D = .member ∧ y.core.val.creating D = false then Kind.latent else y.wish D) = _ at request
         rwa [ite_eq_right (by intro h; rw [ite_eq_left h] at request; exact Kind.noConfusion request)] at request)
  refine ⟨((animate_iff _ _).mp read).2.2,ok.2.1,fun h => ng (ok.2.2.1.mpr h),?_,age.symm,raw,fun g => ?_⟩
  · rw [addr]; exact pos
  · have mt : m = true := by
      rw [g] at tag
      cases m
      · simp [Fourteen.ext] at tag
      · rfl
    subst mt
    have chosen := take.2
    simp only [Bool.not_not,ite_true] at chosen
    exact ⟨chosen.2,chosen.1.1⟩
end call

theorem wing_arm (g : wing j x D t) : arm j x t := by
  have g' : (j.A.F (j.A.h x t)).kind.extension D := g
  unfold arm
  rcases g' with e|e <;> rw [e] <;>
    exact ⟨⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩,fun h => Kind.noConfusion h⟩

theorem Site.source (S : Site j x a N) (nN : n+1 ≤ N) (old : ¬wing j x D (date a n)) (new : wing j x D (date a (n+1))) :
    ∃ u, PhysicalRead j.A x u (date a (n+1)) ∧ Gives j (Gap15.near j.A x (!D)) D (j.data x (date a (n+1))) u := by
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
  obtain ⟨see,live,ng,place,age,wish,grow⟩ := arm_giver call prior new
  obtain ⟨_,eq⟩ := Stage.nearby (j := j) (x := x) (t := u) (i := !D) see
  have eq' : ((j.readControl x u).side (!D)).2 = j.data (Gap15.near j.A x (!D)) u := eq
  refine ⟨u,r,?_,?_,?_,?_,?_,?_⟩ <;> rw [←eq']
  exacts [live,ng,place,age,wish,grow]

theorem burnt {x : ℤ} (S : Site j x a N) (mn : m+267*highN j.s ≤ n) (nN : n ≤ N)
    (all : ∀ i, m ≤ i → i ≤ n → arm j x (date a i)) : ageOf j x (date a m) ≠ j.s.U-1 := by
  intro last
  have := j.burn_time (S.checks nN all) (fun t h => by
    obtain ⟨i,l,e,_,s⟩ := grid_of (j := j) h.1 h.2
    change (j.A.F (j.A.h x t)).kind.live
    rw [s]; exact (all i l e).1) last (all n (by omega) le_rfl).2
  change date a n < date a m+267*((highN j.s:ℕ):Time) at this
  unfold date at this
  have : a+n < a+m+267*highN j.s := by exact_mod_cast this
  omega

end
end Gacs.Paper.SteadyBirth.Ext
