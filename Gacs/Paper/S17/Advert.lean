module

public import Gacs.Paper.S17.Transfer

/-! Lemma 17.2(4–5) → 20.2. A reconstructed endpoint
advertises the member offer using its own actual neighbourhood
reads. Recover the actual depth before
announcing the grant. A simultaneous 14.3 exposure bars it. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S}
    {x y : ℤ} {a b t : Time} {j : Bool} {p : Portal s M}

def observesRear (u : Input (Repair s)) (i : Bool) :=
  paired (repairCells u) i ∧ ¬endCell i u.center.toHead

/-- Support is passed on only by a neighbour which is not dying. A cell that is joined
too late to survive therefore never lends its depth. -/
def lendsDepth (u : Input (Repair s)) (i : Bool) :=
  observesRear u i ∧ (u.side i).dying.self = false

def closeRim (s : Level) (x : ℤ) := x ≤ 22 ∨ (s.Q:ℤ) ≤ x+23

/-- Local lower-write requirement only. All values before this window are arbitrary. -/
def paidWrite (p : Portal s M) (C : S → ℕ) :=
  ∀ (z : Config ℤ S) x out j, M.L.present (z x) →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B z x) out →
    let r := ports M.L (Ten.neighborhood M.L M.B z x)
    let R : Ten.Input (Repair s) := ⟨p.repair (z x),fun k => p.repair (r.side k),r.adjacent⟩
    R.center.kind = .member → (p.repair out).kind = .member →
    paired (repairCells R) j → (p.repair (z (Ten.shift x j M.B))).kind = .member →
    (if j then R.center.addr.val < center s else center s ≤ R.center.addr.val) →
    min 38 (min (C (z x)+1) (max 17 (C (z (Ten.shift x j M.B)))+1)) ≤ C out

def paidMember (p : Portal s M) (C : S → ℕ) :=
  ∀ (y : Config ℤ S) x v i, M.L.present (y x) →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B y x) v →
    let u := ports M.L (Ten.neighborhood M.L M.B y x)
    let r : Ten.Input (Repair s) := ⟨p.repair (y x),fun k => p.repair (u.side k),u.adjacent⟩
    memberWish r i → delta < (r.center.depth (!i)).val →
    (closeRim s r.center.addr.val → 38 ≤ C (y x)) →
    canGive (p.repair v) (!i) → (p.repair v).wish i = .member


/-- A held rear line has earned its bid credit by the last read. -/
def ReadyCredit (p : Portal s M) (h : History ℤ S) (x : ℤ) (a t : Time) : Prop :=
  ∀ C, paidWrite p C → ∀ b, a+76*M.P.upper ≤ b → b ≤ t →
    closeRim s (p.repair (h x b)).addr.val → 38 ≤ C (h x b)

/-- Projections of Watch-depth and the output member wish.
The depth guard uses the adjacent within-colony link and the
field on the corresponding neighbour. -/
structure WritesFace (p : Portal s M) : Prop where
  watch : ∀ y x v i, M.L.present (y x) →
    Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B y x) v →
    let u := ports M.L (Ten.neighborhood M.L M.B y x)
    let r : Input (Repair s) := ⟨p.repair (y x),fun k => p.repair (u.side k),u.adjacent⟩
    lendsDepth r i → (p.repair v).depth i =
      Thirteen.watch (lendsDepth r i) ((r.side i).depth i)
  credit : ∃ C, paidWrite p C ∧ paidMember p C

/-- Physical donor guards independent of the observed depth
and the subsequently emitted wish. -/
def capable (v : Repair s) (j : Bool) :=
  v.kind = .member ∧ ¬legitimate v.toCell (!j) ∧ directionOK j v.toCell ∧
  v.healing.val < healSpan ∧ v.decaying = false ∧
  ¬(v.doomed = true ∧ s.U - 2*s.Q < v.age.val) ∧ v.dying.self = false ∧
  v.dying.side j = false

/-- A dated input within two dwells exists for each desired
stored field. The observed centre is occupied. -/
theorem face_read (r : IntervalChecks M h x a t) (l : a+2*M.P.upper ≤ b)
    (k : b ≤ t) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ b < u+2*M.P.upper ∧
      Ten.produced M.L M.Tr (Ten.neighborhood M.L M.B (atTime h u) x) (h x b) := by
  have z : a+M.P.upper ≤ b := by rw [two_mul,←add_assoc] at l; exact le_self_add.trans l
  have y : up M h x b := fun _ i f =>
    r.occupied _ (le_of_add_le_add_right (z.trans f)) (i.trans k)
  have g : observed M h x b := fun _ i f =>
    r.checks _ (le_of_add_le_add_right (z.trans f.le)) (i.trans k)
  obtain ⟨u,bv,d,w⟩ := last_read r.passed r.regular r.finite y g (le_add_self.trans z)
  exact ⟨u,le_of_add_le_add_right (l.trans d.le),le_self_add.trans bv,d,w⟩

/-- Priority of 14.3 on the same exposure. When the depth
is too small the Member wish is withheld. On the other
inputs the original eligibility and direction tests stand. -/
def requestMember (u : Input (Repair s)) (i : Bool) :=
  memberWish u i ∧ ¬purgeGuard (repairCells u) u.center.depth i

/-- For a valid Member wish, the remaining Purge
disqualifier is exactly the stored depth test. -/
theorem priority (u : Input (Repair s)) (i : Bool) :
    requestMember u i ↔ memberWish u i ∧ delta < (u.center.depth (!i)).val := by
  constructor
  · rintro ⟨q,g⟩
    exact ⟨q,lt_of_not_ge (fun h => g ⟨q.1,Or.inl h⟩)⟩
  rintro ⟨q,d⟩
  exact ⟨q,fun k => k.2.elim (not_le.mpr d)
    (fun v => v.elim (fun f => f q.2.1) q.2.2.2.2.2.2.1)⟩

/-- A rear segment has physical occupied columns and true
sibling observations. Its Depth values can initially be arbitrary. -/
structure Backing (p : Portal s M) (h : History ℤ S) (x : ℤ) (j : Bool)
    (a t : Time) : Prop where
  support : ∃ line : ℕ → ℤ, line 0 = x ∧ ∀ i, i < delta →
    IntervalChecks M h (line i) a t ∧ ∀ u, a ≤ u → u ≤ t →
      lendsDepth (localView p h (line i) u) j ∧
      (localView p h (line i) u).side j = p.repair (h (line (i+1)) u)

/-- Watch-depth conveys at least 22 cells of support in 42
upper periods. In particular the front escapes the 14.3
disqualifier without assuming its stored depth is honest. -/
theorem Backing.deep (c : Backing p h x j a t) (w : WritesFace p)
    (l : a+42*M.P.upper ≤ b) (k : b ≤ t) :
    delta < ((p.repair (h x b)).depth j).val := by
  obtain ⟨y,m,r⟩ := c.support
  have each : ∀ n i, i+n ≤ delta → ∀ v, a+(n:Time)*(2*M.P.upper) ≤ v → v ≤ t →
      n < ((p.repair (h (y i) v)).depth j).val := by
    intro n
    induction n with
    | zero => intro i _ v _ _; exact ((p.repair (h (y i) v)).depth j).property.1
    | succ n ih =>
      intro i lim v lo hi
      have bound : i < delta := by omega
      obtain ⟨z,d⟩ := r i bound
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at lo
      obtain ⟨u,i₀,u₀,e,c₀⟩ := face_read z (le_trans
        (add_le_add_left le_self_add _) lo) hi
      obtain ⟨o,q⟩ := d _ i₀ (u₀.trans hi)
      have h₀ := w.watch (atTime h u) (y i) _ j (z.occupied _ i₀ (u₀.trans hi)) c₀ o
      change (p.repair (h (y i) v)).depth j =
        Thirteen.watch (lendsDepth (localView p h (y i) u) j)
          (((localView p h (y i) u).side j).depth j) at h₀
      rw [h₀,q]
      have cap : delta < healSpan := by decide
      exact (watch_iff _ _ (by omega : n+1 < healSpan)).mpr
        ⟨o,ih (i+1) (by omega) u (le_of_add_le_add_right (lo.trans e.le)) (u₀.trans hi)⟩
  rw [←m]
  exact each delta 0 (by simp) b (by
    rw [show (delta:Time)*(2*M.P.upper) = 42*M.P.upper by norm_num [delta]; ring]
    exact l) k

structure Shoulder (p : Portal s M) (h : History ℤ S) (x : ℤ) (j : Bool) (a t : Time) : Prop where
  credit : ReadyCredit p h x a t
  run : IntervalChecks M h x a t
  deep : ∀ b, a+42*M.P.upper ≤ b → b ≤ t → delta < ((p.repair (h x b)).depth j).val
  rear : ∀ b, a ≤ b → b ≤ t → observesRear (localView p h x b) j
  free : ∀ b, a ≤ b → b ≤ t → ¬paired (repairCells (localView p h x b)) (!j)
  tip : ∀ b, a+42*M.P.upper ≤ b → b ≤ t → capable (p.repair (h x b)) j

namespace Shoulder
variable (r : Shoulder p h x j a t) (w : WritesFace p)
include r

/-- The advertised offer consumes the grant condition only after the
depth wave has crossed the whole required shoulder. -/
theorem grants (l : a+42*M.P.upper ≤ b) (k : b ≤ t) :
    canGive (p.repair (h x b)) j := by
  obtain ⟨m,f,g,y,c,v,d,p₀⟩ := r.tip b l k
  exact ⟨m,f,g,y,c,v,d,lt_trans (by decide : 1 < delta) (r.deep b l k),p₀⟩

include w

/-- From 78 dwells onward the requested member is definitely
announced on the eligible direction, in the same state in which
the grantor is still eligible. -/
theorem offers (l : a+78*M.P.upper ≤ b) (k : b ≤ t)
    (live : ∀ v, (p.repair v).kind = .member → seenLetter M.L v) :
    complete p (h x b) j := by
  rw [show a+78*M.P.upper = a+76*M.P.upper+2*M.P.upper by ring] at l
  have l₀ := le_self_add.trans l
  have lag : a+2*M.P.upper ≤ a+76*M.P.upper :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨u,i,q,y,z⟩ := face_read r.run (lag.trans l₀) k
  have ready := le_of_add_le_add_right (l.trans y.le)
  have deep : a+42*M.P.upper ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ready
  have t₀ := r.grants deep (q.trans k)
  have n := r.grants (deep.trans q) k
  obtain ⟨C,write,give⟩ := w.credit
  refine ⟨live _ n.1,n,give (atTime h u) x _ (!j) (r.run.occupied _ i (q.trans k)) z ?_ ?_
    (r.credit C write u ready (q.trans k)) (by rw [Bool.not_not]; exact n)⟩
  · have d := r.free _ i (q.trans k)
    exact ⟨⟨by change (p.repair (h x u)).kind.live; simp [t₀.1,Kind.live],d,t₀.2.1⟩,
      by rw [Bool.not_not]; exact t₀⟩
  rw [Bool.not_not]
  exact r.deep _ deep (q.trans k)
end Shoulder

end
end Gacs.Paper.Seventeen


