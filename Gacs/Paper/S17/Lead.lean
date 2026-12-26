module

public import Gacs.Paper.S17.FreshLoad

/-! 14.22 → Returns.step for 17.2. Record the physical
contact on one active arm and derive the fast mark on its
parent at the very date of the child's loss. This includes
arbitrary last partial dwells of either site. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock Ingress near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ}
    {u v t a b : Time} {f : Gap15.Fields A} {q : ℕ} {j : Bool}

def readAt (f : Gap15.Fields A) (x : ℤ) (u : Time) :=
  f.input (Gap15.Fields.nearby (A:=A) x u)

/-- Continue a tested member column only through a specified
intermediate endpoint. -/
theorem MemberRun.until (h : MemberRun A x u t) (l : u ≤ v) (e : v ≤ t) :
    MemberRun A x u v :=
  ⟨h.ground,l,fun _ k => h.live _ ⟨k.1,k.2.trans e⟩,
    fun _ k => h.tests _ ⟨k.1,k.2.trans e⟩⟩

/-- Exactly the last sampled local input of a tested member.
It strictly precedes the display even on a held interval. -/
theorem MemberRun.latest (h : MemberRun A x u t) (l : u+2*A.M.P.upper ≤ t) :
    ∃ i, u ≤ i ∧ i < t ∧ t < i+2*A.M.P.upper ∧
      Gap15.producedAt A x i t := by
  have z : u+A.M.P.upper ≤ t := by rw [two_mul,←add_assoc] at l; exact le_self_add.trans l
  have y : up A.M A.h x t := fun _ i r =>
    h.run.occupied _ (le_of_add_le_add_right (z.trans r)) i
  have g : observed A.M A.h x t := fun _ i r =>
    h.run.checks _ (le_of_add_le_add_right (z.trans r.le)) i
  obtain ⟨i,m,d,w⟩ := last_read h.run.passed h.run.regular h.run.finite y g (le_add_self.trans z)
  have e : 0 < A.M.P.lower/4 := div_pos A.M.P.pos (by norm_num)
  exact ⟨i,le_of_add_le_add_right (l.trans d.le),(lt_add_of_pos_right _ e).trans_le m,d,w⟩

/-- The index of a member stays fixed through all its switches, even across Finish. -/
theorem MemberRun.fixed_of_switch (r : MemberRun A x u t) (p : Fifteen.switchTable A) :
    index (A.F (A.h x t)).toHead = index (A.F (A.h x u)).toHead := by
  by_contra h
  obtain ⟨c,l,k,w,e,y⟩ := firstExit r.ground.regular.right r.ground.regular.finite
    (x:=x) (a:=u) (t:=t)
    (P:=fun v => index (A.F v).toHead = index (A.F (A.h x u)).toHead) r.first rfl h
  obtain ⟨i,o,m,_⟩ := prior r.ground.regular.finite (zero_le.trans_lt l) w
  have before := max_lt l m.1
  have z := throughout r.ground.regular.right m (le_max_right u i) before
  have old := y _ (le_max_left u i) before
  have live := r.active ⟨le_max_left u i,before.le.trans k⟩
  rw [z] at old live
  have call := permitted r.run.passed r.run.regular r.run.finite o m
    (r.ground.letters _ live).1 (arm_self A.M (r.tests c ⟨l.le,k⟩))
  have new := r.active ⟨l.le,k⟩
  apply e
  refine Eq.trans ?_ old
  rcases p _ _ ⟨prior_legal r.run.regular m call,live,new⟩ with same|finish
  · unfold index
    rw [←same.2]
  have h₀ := (Fifteen.finish_survives finish new).2.2.1
  change (A.F (A.h x c)).addr.val % (s.Q:ℤ) = _
  rw [h₀]
  exact Int.emod_emod _ _

/-- The index of a member stays fixed through all its switches, even across Finish. -/
theorem MemberRun.fixed (r : MemberRun A x u t) (p : Gap15.Table A) :
    index (A.F (A.h x t)).toHead = index (A.F (A.h x u)).toHead :=
  r.fixed_of_switch p.switch

/-- Within one lower period a tested member switches at most once, so a register
that spends at most one unit per live write loses at most one. -/
theorem MemberRun.slip (r : MemberRun A x u t) {left : S → ℕ}
    (spend : ∀ v w, Gap15.permittedWrite A v w → (A.F v).kind.live → (A.F w).kind.live →
      left v ≤ left w+1) (short : t ≤ u+A.M.P.lower) :
    left (A.h x u) ≤ left (A.h x t)+1 := by
  by_cases same : A.h x t = A.h x u
  · rw [same]; omega
  obtain ⟨c,l,k,w,e,y⟩ := firstExit r.ground.regular.right r.ground.regular.finite
    (x:=x) (a:=u) (t:=t) (P:=fun v => v = A.h x u) r.first rfl same
  obtain ⟨i,o,m,_⟩ := prior r.ground.regular.finite (zero_le.trans_lt l) w
  have before := max_lt l m.1
  have z := throughout r.ground.regular.right m (le_max_right u i) before
  have old := y _ (le_max_left u i) before
  have live := r.active ⟨le_max_left u i,before.le.trans k⟩
  rw [z] at old live
  have call := permitted r.run.passed r.run.regular r.run.finite o m
    (r.ground.letters _ live).1 (arm_self A.M (r.tests c ⟨l.le,k⟩))
  have pay := spend _ _ (prior_legal r.run.regular m call) live (r.active ⟨l.le,k⟩)
  rw [old] at pay
  have stay : A.h x t = A.h x c := by
    by_contra ne
    obtain ⟨c₂,l₂,k₂,w₂,_,_⟩ := firstExit r.ground.regular.right r.ground.regular.finite
      (x:=x) (a:=c) (t:=t) (P:=fun v => v = A.h x c) k rfl ne
    obtain ⟨i₂,o₂,m₂,last⟩ := prior r.ground.regular.finite (zero_le.trans_lt l₂) w₂
    have ci := last _ l₂ w
    have ui := l.le.trans ci
    have it := m₂.1.le.trans k₂
    have gap := lower r.ground.tests o₂ m₂ (r.run.occupied _ ui it)
      (arm_direct _ (arm_self A.M (r.tests c₂ ⟨l.le.trans l₂.le,k₂⟩)))
    exact ((add_lt_add_left l _).trans_le ((add_le_add_left ci _).trans gap)).not_ge
      (k₂.trans short)
  rw [stay]
  exact pay

/-- The same count over several lower periods. -/
theorem MemberRun.slips {left : S → ℕ}
    (spend : ∀ v w, Gap15.permittedWrite A v w → (A.F v).kind.live → (A.F w).kind.live →
      left v ≤ left w+1) (k : ℕ) :
    ∀ {t}, MemberRun A x u t → t ≤ u+(k:Time)*A.M.P.lower →
      left (A.h x u) ≤ left (A.h x t)+k := by
  induction k with
  | zero =>
    intro t r short
    have eq : t = u := le_antisymm (by simpa using short) r.first
    rw [eq]; omega
  | succ k ih =>
    intro t r short
    rcases le_total t (u+(k:Time)*A.M.P.lower) with h|h
    · have := ih r h
      omega
    have um : u ≤ u+(k:Time)*A.M.P.lower := le_self_add
    have one := ih (r.until um h) le_rfl
    have tail : MemberRun A x (u+(k:Time)*A.M.P.lower) t :=
      ⟨r.ground,h,fun _ d => r.live _ ⟨um.trans d.1,d.2⟩,fun _ d => r.tests _ ⟨um.trans d.1,d.2⟩⟩
    have two := tail.slip spend (short.trans_eq (by push_cast; ring))
    omega

/-- A grant, its donor and the sibling relationship up to a
loss. In particular the donor is not exposed on its rear.
The contact requires no read of the Healing fields. -/
structure JoinedArm (f : Gap15.Fields A) (x : ℤ) (j : Bool) (u v t : Time) : Prop where
  grant : Ingress A x u v j
  started : switch A.h x v
  ordered : u ≤ v
  main : MemberRun A (near A x j) u t
  fresh : ∀ b, v ≤ b → b < t → MemberRun A x v b
  front : ∀ b, v ≤ b → b < t →
    paired (repairCells (readAt f (near A x j) b)) (!j)
  back : ∀ b, v ≤ b → b < t →
    ¬exposed (repairCells (readAt f (near A x j) b)) j
  /-- A fresh child has not announced its death during its first two dwells. -/
  calm : ∀ b, v ≤ b → b < t → b < v+2*A.M.P.upper → (A.F (A.h x b)).dying.self = false

/-- A restricted shortcut for a parent that keeps a positive load during
the first two dwells of a joined arm. No such condition is imposed by the
physical rule or used in the live census. -/
def positiveArms (f : Gap15.Fields A) : Prop :=
  ∀ {x j u v t}, JoinedArm f x j u v t →
    ∀ b, v ≤ b → b < t → b < v+2*A.M.P.upper → 0 < loadAt f ⟨near A x j,b⟩

namespace JoinedArm
variable (r : JoinedArm f x j u v t)
include r

/-- Every observation of the joined arm sees the child with
strictly higher load and neither side of the parent exposed.
This uses the load written at the actual grant. -/
theorem read (p : Protocol f) (c : ClearClock f q)
    (h : v ≤ b) (e : b < t) (z : t ≤ v+(q:Time)*A.M.P.lower) :
    ¬anyExposed (readAt f (near A x j) b) ∧ Fourteen.higher (readAt f (near A x j) b) ∧
    (b < v+2*A.M.P.upper → Gap15.higherLive (readAt f (near A x j) b)) := by
  have stop := r.front _ h e
  have dye := (r.fresh _ h e).grant c p r.started r.grant (e.trans_le z)
  have donor := (r.main.until (r.ordered.trans h) e.le).falls c
  have see := Gap15.contactSite (A:=A) (j:=!j) (x:=near A x j) (t:=b) stop.1
  rw [show near A (near A x j) (!j) = x by cases j <;> simp [Gap15.near,Ten.shift]] at see
  have kid : (atCell A ⟨x,v⟩).kind = .member := (r.fresh _ h e).live _ ⟨le_rfl,h⟩
  have issued := (r.grant.issued kid p.heal).2.2.1
  have inside : ¬endCell (!j) (A.F (A.h (near A x j) u)).toHead := by
    rw [←f.actor]; exact fun w => issued.2.1 (Or.inl ⟨issued.1,w⟩)
  have still := (r.main.until (r.ordered.trans h) e.le).fixed p.table
  have port : ¬endPort (readAt f (near A x j) b).center (!j) := by
    intro bad
    have w : endCell (!j) (f.repair (A.h (near A x j) b)).toActor.toHead := bad.2
    rw [f.actor] at w
    change index (A.F (A.h (near A x j) b)).toHead = _ at w
    rw [still] at w
    exact inside w
  have more : (readAt f (near A x j) b).center.healing.val <
      ((readAt f (near A x j) b).side (!j)).healing.val := by
    change loadAt f ⟨near A x j,b⟩ <
      (f.repair ((Gap15.Fields.nearby (A:=A) (near A x j) b).side (!j))).healing.val
    rw [see]
    exact donor.trans_lt ((Nat.lt_succ_self _).trans_eq dye.symm)
  refine ⟨?_,⟨!j,port,more⟩,fun soon => ⟨!j,port,more,?_⟩⟩
  · rintro ⟨k,p₀⟩
    by_cases m : k = j
    · exact r.back _ h e (m ▸ p₀)
    have k₀ : k = !j := by cases k <;> cases j <;> simp_all
    exact p₀.2.1 (k₀.symm ▸ stop)
  change (f.repair ((Gap15.Fields.nearby (A:=A) (near A x j) b).side (!j))).toActor.dying.self = false
  rw [see,f.actor]
  exact r.calm b h e soon

/-- A write whose read already saw the joined arm keeps or sets the mark. -/
theorem writes (positive : positiveArms f) (p : Protocol f) (c : ClearClock f q) (z : t ≤ v+(q:Time)*A.M.P.lower)
    (h : v ≤ b) (e : b < t) {w : Time} (main : MemberRun A (near A x j) u w) (bw : b ≤ w)
    (y : Gap15.producedAt A (near A x j) b w)
    (old : v+2*A.M.P.upper ≤ b → (f.repair (A.h (near A x j) b)).decaying = true) :
    (f.repair (A.h (near A x j) w)).decaying = true := by
  obtain ⟨no,high,soon⟩ := r.read p c h e z
  have call := c.active _ _ y ⟨atTime A.h b,near A x j,rfl⟩ (by
    change (f.repair (A.h (near A x j) b)).kind.live
    rw [f.actor]; exact main.active ⟨r.ordered.trans h,bw⟩)
    (by rw [f.actor]; exact main.active ⟨main.first,le_rfl⟩) (Or.inr high)
  change Gap15.repairControl (readAt f (near A x j) b) (f.delay (A.h (near A x j) b)) = _ at call
  have out := congrArg (fun k => k.2.1) call
  refine out.symm.trans ?_
  rcases lt_or_ge b (v+2*A.M.P.upper) with s|s
  · rw [Gap15.fast_mark _ _ no ⟨soon s,.inl (positive r b h e s)⟩]
  exact Gap15.keep_mark _ _ (.inr high) (old s)

/-- A parent which was still supported through the two
preceding upper dwells has Decaying set exactly at the
child's exit. No simultaneous switch condition is needed. -/
theorem flagged (positive : positiveArms f) (p : Protocol f) (c : ClearClock f q)
    (age : v+2*A.M.P.upper ≤ t) (z : t ≤ v+(q:Time)*A.M.P.lower) :
    (f.repair (A.h (near A x j) t)).decaying = true := by
  have uv := (add_le_add_left r.ordered (2*A.M.P.upper))
  have first : (f.repair (A.h (near A x j) (v+2*A.M.P.upper))).decaying = true := by
    have run := r.main.until (le_self_add.trans uv) age
    obtain ⟨b,h,e,o,y⟩ := run.latest uv
    exact r.writes positive p c z (le_of_add_le_add_right o.le) (e.trans_le age) run e.le y
      (fun k => (e.not_ge k).elim)
  by_contra bad
  have tail : MemberRun A (near A x j) (v+2*A.M.P.upper) t :=
    ⟨r.main.ground,age,fun _ k => r.main.live _ ⟨(le_self_add.trans uv).trans k.1,k.2⟩,
      fun _ k => r.main.tests _ ⟨(le_self_add.trans uv).trans k.1,k.2⟩⟩
  obtain ⟨w,l,k,_,off,prior₀⟩ := firstExit r.main.ground.regular.right r.main.ground.regular.finite
    (x:=near A x j) (P:=fun s => (f.repair s).decaying = true) tail.first first bad
  have run := r.main.until ((le_self_add.trans uv).trans l.le) k
  obtain ⟨b,h,e,o,y⟩ := run.latest (uv.trans l.le)
  have vb : v ≤ b := le_of_add_le_add_right (l.le.trans o.le)
  exact off (r.writes positive p c z vb (e.trans_le k) run e.le y (fun s => prior₀ b s e))

end JoinedArm

end
end Gacs.Paper.Seventeen
