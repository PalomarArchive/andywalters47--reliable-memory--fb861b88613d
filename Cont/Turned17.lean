module

public import Cont.Turned16

/-! **`Hush.plain` on a clean strip**: no cell at a position of the row carries the retire bit, at any date.

* `dead_bit`: a call which ends a live cell leaves its retire bit as it was.
* `Row.plain_any`: one date of a position, whether the cell survives or not.
* `process_far`: on a funded level Q + 16 * 10^9 < process, so no member of the row reaches the decision.
* `Calm`: the part `calm` of `Hush`, as a hypothesis of its own.
* `Clean.row_plain`: `Row`, `Low` and `Hush` at every horizon, by one induction over the dates, from the candidate rule
  `Order`, `Cold`, `Calm`, one color at one date, and all retire bits false on the first stretch (dates 0..s+5H). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

/-- A call which ends a live cell leaves its retire bit as it was. -/
theorem dead_bit {s : Level} {i : Ten.Input (Control.S s)} {d : Control.D s} (f : Follows i d)
    (l : i.center.2.kind.live) (m : ¬d.kind.live) : d.repair.doomed = (cells i).center.doomed := by
  have key : (change i).kind.live ∨
      ((change i).kind = .latent ∧ (change i).core.val.doomed = (cells i).center.doomed) := by
    rw [change,ite_eq_right l.1,ite_eq_right l.2,living]
    cases b : timerOut i with
    | none => exact .inr ⟨rfl,rfl⟩
    | some q =>
      dsimp only
      by_cases u : ending i
      · rw [ite_eq_left u,Control.finish]
        by_cases t : terminal i
        · rw [ite_eq_left t]
          exact .inr ⟨rfl,rfl⟩
        · rw [ite_eq_right t]
          exact .inl ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      · rw [ite_eq_right u]
        exact .inl l
  rcases key with lv|⟨lat,dm⟩
  · exact (m (f.kind ▸ lv)).elim
  · have nv : d.kind ≠ .vac := by
      rw [f.kind,lat]
      exact fun h => Kind.noConfusion h
    have hd : d.repair.doomed = (change i).core.val.doomed := (congrArg Head.doomed (f.head nv) :)
    exact hd.trans dm

/-- On a funded level no age up to Q + 16 * 10^9 is the age of the decision. -/
theorem process_far {s : Level} (f : funded s) : s.Q+16000000000 < s.process := by
  have c0 : 0 < s.compute := (stages s).2.1
  have Q0 := (stages s).1
  unfold Level.compute at c0
  have hK : 1 ≤ s.plan.K := by
    by_contra h
    have e : s.plan.K = 0 := by omega
    rw [e] at c0
    simp at c0
  have h1 : 26400000000 ≤ s.plan.R*s.next.P := by
    have e : 2*(shrinkAges+expandAges) = 26400000000 := by norm_num [shrinkAges,expandAges]
    exact e ▸ f
  have h2 : 26400000000 ≤ s.plan.K*s.plan.R*s.next.P := by
    rw [Nat.mul_assoc]
    exact h1.trans (Nat.le_mul_of_pos_left _ hK)
  have h3 := Nat.mul_le_mul_right s.Q h2
  unfold Level.process Level.compute
  omega

variable {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a N M n i e : ℕ} {D : Bool}

/-- **One date keeps the retire bit of a position false**, whether its cell survives or not. -/
theorem Row.plain_any (R : Row j z a N D) (S : Site j (pt j z (spot j D i)) a N) (late : highN j.s ≤ n) (nN : n+1 ≤ N)
    (lx : tArm j z a N D i n ∨ tMem j z a N D i n) (young : tMem j z a N D i n → tAge j z a D i n < j.s.process)
    (old : ∀ k q, k < j.s.Q → q ≤ n → n < q+highN j.s → (cellAt j z a D k q).doomed = false) :
    (cellAt j z a D i (n+1)).doomed = false := by
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have iQ : i < j.s.Q := lx.elim (fun x => x.1) (fun x => x.1)
  have l0 : liveAt j z (spot j D i) (date a n) := lx.elim (fun x => x.2.2.live) (fun x => x.2.2.live)
  by_cases ly : liveAt j z (spot j D i) (date a (n+1))
  · exact R.plain_step late nN lx ly young old
  obtain ⟨u,r,same⟩ := S.last_read nN l0 ly
  have f : Follows (j.readControl (pt j z (spot j D i)) u) (j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2 :=
    j.physical (atTime j.A.h u) _ _ r.called
  have hn : (cells (j.readControl (pt j z (spot j D i)) u)).center = cellAt j z a D i n := by
    change atCell j.A ⟨pt j z (spot j D i),u⟩ = atCell j.A ⟨pt j z (spot j D i),date a n⟩
    unfold atCell
    rw [same]
  have lu : liveAt j z (spot j D i) u := by
    unfold liveAt
    rw [same]
    exact l0
  have l : (j.readControl (pt j z (spot j D i)) u).center.2.kind.live := lu
  have m : ¬(j.cell (j.A.h (pt j z (spot j D i)) (date a (n+1)))).2.kind.live := ly
  have db := dead_bit f l m
  rw [hn] at db
  exact db.trans (old i n iQ le_rfl (by omega))

/-- The part `calm` of `Hush`. -/
def Calm (j : Stage p d) (z : ℤ) (a N : ℕ) (D : Bool) : Prop :=
  ∀ i n, i < j.s.Q → n ≤ N → liveAt j z (spot j D i) (date a n) →
    ¬beset (j.readControl (pt j z (spot j D i)) (date a n)) ∧ ¬rival (j.readControl (pt j z (spot j D i)) (date a n)) ∧
      ¬extPressure (j.readControl (pt j z (spot j D i)) (date a n)) ∧
      ¬(j.readControl (pt j z (spot j D i)) (date a n)).center.2.expired

/-- **`Row`, `Low` and `Hush` on a clean strip**, with the retire bits false on the first stretch. -/
theorem Clean.row_plain (C : Clean j z a N) (O : Order j z a N D) (Cd : Cold j z a N D) (Cm : Calm j z a N D)
    (Wv : Wave j z a N D)
    {s : ℕ} (sH : 7*highN j.s ≤ s)
    (fill : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a N D i m)
    (link : ∀ i, i+1 < j.s.Q → ∀ m, s ≤ m → m ≤ s+15*highN j.s →
      tAge j z a D (i+1) m ≤ tAge j z a D i m ∧ tAge j z a D i m ≤ tAge j z a D (i+1) m+1)
    (eS : e ≤ s+15*highN j.s)
    (hue : ∀ i, i+1 < j.s.Q → tone (cellAt j z a D i e) = tone (cellAt j z a D (i+1) e))
    (bits : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → (cellAt j z a D i m).doomed = false)
    (wide : 160000000000000000 ≤ j.s.Q)
    (span : ∀ q, q ≤ N → (∀ i, i < j.s.Q → tMem j z a N D i q) → N ≤ q+2000000000000*highN j.s) :
    ∀ M, M ≤ N → Row j z a M D ∧ Low j z a M D ∧ Hush j z a M D := by
  have Q2 := two_le j
  have H1 : 1 ≤ highN j.s := (low_pos j.s).trans_le (low_high j.s)
  have U4 : j.s.U = j.s.stop+4*j.s.Q := rfl
  have far := process_far C.fund
  have sN : s+15*highN j.s ≤ N := (fill 0 (by omega) _ le_rfl).2.1
  have const : ∀ i, i < j.s.Q → ∀ n, n ≤ s+15*highN j.s → tone (cellAt j z a D i n) = tone (cellAt j z a D i 0) := by
    intro i iQ n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
      exact (C.watched.tone_step k0 kQ (by omega) (fill i iQ n (by omega)).2.2.live (fill i iQ (n+1) h).2.2).trans
        (ih (by omega))
  have early : ∀ i n, i+1 < j.s.Q → n ≤ s+15*highN j.s →
      tone (cellAt j z a D i n) = tone (cellAt j z a D (i+1) n) := fun i n iQ h =>
    (const i (by omega) n h).trans ((const i (by omega) e eS).symm.trans ((hue i iQ).trans
      ((const (i+1) iQ e eS).trans (const (i+1) iQ n h).symm)))
  have none : ∀ M, M ≤ s+15*highN j.s → Low j z a M D := fun M h i n x =>
    (Row.one (fill i x.1 n (by have := x.2.1; omega)) ⟨x.1,by have := x.2.1; omega,x.2.2⟩).elim
  have calm : ∀ M, M ≤ N → ∀ i n, i < j.s.Q → n ≤ M → liveAt j z (spot j D i) (date a n) → _ :=
    fun M MN i n iQ nM lv => Cm i n iQ (nM.trans MN) lv
  intro M
  induction M with
  | zero =>
    intro MN
    exact ⟨⟨(C.first MN).watched,fun i n iQ nM _ _ => .of_tone (early i n iQ (by omega)),fun i n iQ nM => O i n iQ (nM.trans MN)⟩,
      none 0 (by omega),calm 0 MN,fun i n iQ nM => bits i iQ n (by omega),Wv.first MN⟩
  | succ M ih =>
    intro MN
    have MN' : M ≤ N := by omega
    obtain ⟨R,L,Qt⟩ := ih MN'
    rcases Nat.lt_or_ge M (s+15*highN j.s) with b|b
    · exact ⟨⟨(C.first MN).watched,fun i n iQ nM _ _ => .of_tone (early i n iQ (by omega)),
        fun i n iQ nM => O i n iQ (nM.trans MN)⟩,none (M+1) (by omega),calm (M+1) MN,
        fun i n iQ nM => bits i iQ n (by omega),Wv.first MN⟩
    have fillM : ∀ i, i < j.s.Q → ∀ m, m ≤ s+15*highN j.s → tArm j z a M D i m := fun i iQ m h =>
      ⟨iQ,by omega,(fill i iQ m h).2.2⟩
    have F := ((C.first MN').layered R (Cd.first MN') Qt L sH fillM link M le_rfl).1
    have lv : ∀ i, i < j.s.Q → liveAt j z (spot j D i) (date a M) := fun i iQ =>
      (F i iQ).elim (fun x => x.2.2.live) (fun x => x.2.2.live)
    have bound : ∀ i, tMem j z a M D i M → tAge j z a D i M ≤ j.s.Q+16000000000 := fun i w =>
      (C.first MN').aged R (Cd.first MN') Qt L sH fillM link
        (fun q qM all => by
          have := span q (by omega) fun i iQ => ⟨iQ,by omega,(all i iQ).2.2⟩
          omega) le_rfl w
    have R1 : Row j z a (M+1) D := by
      refine ⟨(C.first MN).watched,fun i n iQ nM lx ly => ?_,fun i n iQ nM => O i n iQ (nM.trans MN)⟩
      rcases Nat.lt_or_ge n (M+1) with h|h
      · exact R.hue i n iQ (by omega) lx ly
      obtain rfl : n = M+1 := by omega
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) (show i < j.s.Q by omega)
      obtain ⟨l0,lQ⟩ := spot_in (j := j) (D := D) iQ
      exact (R.hue i M iQ le_rfl (lv i (by omega)) (lv (i+1) iQ)).step (C.watched.hold_step k0 kQ MN (lv i (by omega)) lx)
        (C.watched.hold_step l0 lQ MN (lv (i+1) iQ) ly)
    refine ⟨R1,fun i n x => ?_,calm (M+1) MN,fun i n iQ nM => ?_,Wv.first MN⟩
    · rcases Nat.lt_or_ge n (M+1) with h|h
      · exact L i n ⟨x.1,by omega,x.2.2⟩
      have nM := x.2.1
      obtain rfl : n = M+1 := by omega
      rcases F i x.1 with w|w
      · have z0 : tAge j z a D i (M+1) = 0 := (R1.wait (by omega) le_rfl ⟨w.1,by omega,w.2.2⟩ x).2.1
        show _ ≤ j.s.U
        rw [z0,U4]
        omega
      · have bd := bound i w
        have lowM : tAge j z a D i M+3 ≤ j.s.U := by
          rw [U4]
          omega
        have w1 : tAge j z a D i (M+1) ≤ tAge j z a D i M+1 := by
          have := R1.walk ((C.first MN).sight (Cd.first MN)) (by omega) le_rfl ⟨w.1,by omega,w.2.2⟩ x lowM
          omega
        show _ ≤ j.s.U
        rw [U4]
        omega
    · rcases Nat.lt_or_ge n (M+1) with h|h
      · exact Qt.plain i n iQ (by omega)
      obtain rfl : n = M+1 := by omega
      obtain ⟨k0,kQ⟩ := spot_in (j := j) (D := D) iQ
      refine R1.plain_any ((C.first MN).rowsites _ k0 kQ) (by omega) le_rfl
        ((F i iQ).elim (fun x => .inl ⟨x.1,by omega,x.2.2⟩) (fun x => .inr ⟨x.1,by omega,x.2.2⟩)) (fun x => ?_)
        fun k q kQ qM _ => Qt.plain k q kQ qM
      have := bound i ⟨x.1,le_rfl,x.2.2⟩
      omega

end
end Gacs.Paper.SteadyBirth
