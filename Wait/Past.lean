module

public import Wait.Side
public import Wait.Rest

/-! CLAUDE_1, 22 December 2026. §17.5. Away from the strike a warm member can be followed back
through it, at its own place, to the last full row before it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
open Cradle.Glass.Onset (fullHeat bulk grid heated)
open Cradle.Glass.Onset (bulk)
variable {oY : ℤ} {oA oV : Time}
variable {g : Goal} {j : MachineStage g} {o x y X : ℤ} {a b c t u v w d l s z E T o' p q r : Time}
    {i k n m N M K : ℕ}

/-- A patch far from the strike is clean all along, whatever happens at the strike. -/
theorem side_of_hit {dir : Bool} (band : j.protectedBand oY oA o' oV)
    (hit : j.strike oY o' oV X c) (first : o'+5*j.s.high ≤ a) (last : t ≤ oV)
    (left : 1000 ≤ i) (right : i+1000 ≤ j.s.Q/2)
    (far : 460*(j.s.B:ℤ) ≤ |X-Phase.Flank.P j oY dir i|)
    (row : cohort j.r j.h oY t)
    (fresh : ∀ k < j.s.Q, 30*(j.s.B:ℤ) ≤ |X-pitch j oY k| → ∀ z ∈ Set.Icc a t,
      Twelve.colony (pitch j oY k) (atCell j.A ⟨pitch j oY k,z⟩).toHead = oY →
      ¬Mature (atCell j.A ⟨pitch j oY k,z⟩) (15000000*j.s.Q)) :
    Phase.Flank.Side j oY dir i a t := by
  have pos := Damage.positive j.s
  obtain ⟨l,la⟩ := exists_add_of_le (show 3*j.s.high ≤ a by
    rify at first pos ⊢; linarith only [first,pos,NNReal.coe_nonneg o'])
  rw [add_comm] at la
  have base : o'+2*j.s.high ≤ l := by rify at first la ⊢; linarith only [first,la]
  have floor : 2*j.s.high ≤ l := le_add_self.trans base
  have lpast : l+j.s.high ≤ a := by rify at la pos ⊢; linarith only [la,pos]
  have la' : l ≤ a := le_self_add.trans lpast
  have near (k : ℕ) (loc : Stage.around i 420 k) :
      Spine.edge j.s dir k < j.s.Q ∧ 30*(j.s.B:ℤ) ≤ |X-Phase.Flank.P j oY dir k| := by
    unfold Stage.around at loc
    have on : k < j.s.Q := by omega
    refine ⟨edgeInside j.s on dir,?_⟩
    have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
    have shift : |Phase.Flank.P j oY dir i-Phase.Flank.P j oY dir k| ≤ 420*(j.s.B:ℤ) := by
      have eq : Phase.Flank.P j oY dir i-Phase.Flank.P j oY dir k =
          ((Spine.edge j.s dir i:ℤ)-(Spine.edge j.s dir k:ℤ))*j.s.B := by
        simp only [Phase.Flank.P,pitch,Nineteen.place]; ring
      rw [eq,abs_mul,abs_of_pos B]
      refine mul_le_mul_of_nonneg_right ?_ B.le
      rw [abs_le]
      have hi : i < j.s.Q := by omega
      cases dir <;> simp only [Spine.edge,Bool.false_eq_true,↓reduceIte] <;> omega
    have tri := abs_sub_le X (Phase.Flank.P j oY dir k) (Phase.Flank.P j oY dir i)
    rw [abs_sub_comm (Phase.Flank.P j oY dir k)] at tri
    omega
  have quiet (k : ℕ) (loc : Stage.around i 420 k) :
      Quiet j.s j.L j.h (Phase.Flank.P j oY dir k) l oV :=
    hit_columns band hit base le_rfl _ (near k loc).1 (near k loc).2
  have geom (k : ℕ) (loc : Stage.around i 300 k) :
      sector j.s oY (Phase.Flank.P j oY dir k) dir := by
    unfold Stage.around at loc
    refine (sectorIndex (by omega)).mpr ?_
    cases dir <;> simp [Twelve.center] <;> omega
  have place (k m : ℕ) (loc : Stage.around i 300 k) (cap : m ≤ 120) :
      (Locus.ray j.s (Phase.Flank.P j oY dir k) dir).place m = Phase.Flank.P j oY dir (k+m) ∧
        Stage.around i 420 (k+m) := by
    unfold Stage.around at loc ⊢
    exact ⟨Phase.Flank.step j oY dir k m (by omega),by omega⟩
  refine ⟨left,right,?_,?_,?_,?_,?_⟩
  · rify at first pos ⊢
    have : (0:ℝ) ≤ o' := NNReal.coe_nonneg o'
    linarith only [first,pos,this]
  · intro k loc p q ap pq qt span
    have lp : l ≤ p := la'.trans ap
    have cols (m) (cap : m ≤ 120) := (quiet _ (place k m loc cap).2).inside lp (qt.trans last)
    refine ⟨geom k loc,pq,span,?_,?_,?_⟩
    · intro m cap
      rw [(place k m loc cap).1]
      exact j.quiet_column (cols m cap) (floor.trans lp)
    · intro m cap z date
      rw [(place k m loc cap).1]
      exact j.quiet_see (cols m cap) (floor.trans lp) date.1 date.2
    intro m cap z date
    dsimp only
    rw [(place k m loc cap).1]
    have ok := near _ (place k m loc cap).2
    exact fresh _ ok.1 ok.2 z ⟨ap.trans (le_self_add.trans date.1),date.2.trans qt⟩
  · intro k loc p q ap pq qt
    have loc' : Stage.around i 420 k := by unfold Stage.around at loc ⊢; omega
    refine ⟨?_,?_⟩
    · change 3*j.s.high ≤ p
      exact (le_add_self.trans la.ge).trans ap
    intro y side z lo hi
    refine j.quiet_test (quiet k loc') floor ?_ ?_ (hi.trans (qt.trans last))
    · rcases side with rfl|⟨r,rfl⟩
      · simp
      change |Ten.shift _ r j.s.B-_| ≤ _
      cases r <;> simp [Ten.shift,sub_eq_add_neg]
    change p < z+3*j.s.high at lo
    rify at la ap lo pos ⊢; linarith only [la,ap,lo,pos]
  · intro k loc
    exact Sprout.stamped row (near k (by unfold Stage.around at loc ⊢; omega)).1
  intro k loc z date
  have loc' : Stage.around i 420 k := by unfold Stage.around at loc ⊢; omega
  refine (j.quiet_test (quiet k loc') floor (by simp) ?_ (date.2.trans last)).2
  exact lpast.trans_lt (lt_of_le_of_lt date.1 (lt_add_of_pos_right _ pos)) |>.trans_le' (by
    exact le_self_add)

/-- A warm member was at the same place n blocks earlier, and at most n million ages younger. -/
theorem side_back {dir : Bool} (ed : Phase.Flank.Side j o dir i a t) (n : ℕ) : ∀ {s},
    a+20000000000*j.s.high ≤ T → T ≤ s → s ≤ t → s ≤ T+(n:Time)*Pace.block j →
    belonging j.A o (Phase.Flank.P j o dir i) s →
    j.s.Q+8*(n*1000000) ≤ 8*posAge j (Phase.Flank.P j o dir i) s →
    j.s.Q ≤ 8*(j.s.U-posAge j (Phase.Flank.P j o dir i) s) →
    belonging j.A o (Phase.Flank.P j o dir i) T ∧
      posAge j (Phase.Flank.P j o dir i) T ≤ posAge j (Phase.Flank.P j o dir i) s ∧
      posAge j (Phase.Flank.P j o dir i) s ≤ posAge j (Phase.Flank.P j o dir i) T+n*1000000 := by
  induction n with
  | zero =>
    intro s floor Ts st near here _ _
    rw [Nat.cast_zero,zero_mul,add_zero] at near
    obtain rfl := le_antisymm Ts near
    exact ⟨here,le_rfl,by omega⟩
  | succ n ih =>
    intro s floor Ts st near here low high
    have rate := ed.localRate (floor.trans Ts) st here (by
      change _ ≤ 8*min (posAge j (Phase.Flank.P j o dir i) s)
        (j.s.U-posAge j (Phase.Flank.P j o dir i) s)
      omega)
    rcases le_total s (T+Pace.block j) with short|long
    · have one := rate T s Ts st short le_self_add short
      exact ⟨one.1,one.2.2.1,one.2.2.2.trans (Nat.add_le_add_left
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) _)⟩
    obtain ⟨r,eq⟩ := exists_add_of_le (le_add_self.trans long)
    rw [add_comm] at eq
    have Tr : T ≤ r := by rw [eq] at long; exact le_of_add_le_add_right long
    have rs : r ≤ s := by rw [eq]; exact le_self_add
    have one := rate r s rs st eq.le le_self_add eq.le
    have cap : posAge j (Phase.Flank.P j o dir i) s < j.s.U := Fin.isLt _
    have arith {Q U A B n : ℕ} (l : Q+8*((n+1)*1000000) ≤ 8*A) (h : Q ≤ 8*(U-A))
        (u : B ≤ A) (d : A ≤ B+1000000) : Q+8*(n*1000000) ≤ 8*B ∧ Q ≤ 8*(U-B) := by omega
    have both := arith low high one.2.2.1 one.2.2.2
    have short : r ≤ T+(n:Time)*Pace.block j := by
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at near
      exact le_of_add_le_add_right (eq.symm.le.trans near)
    have two := ih floor Tr (rs.trans st) short one.1 both.1 both.2
    exact ⟨two.1,two.2.1.trans one.2.2.1,by omega⟩

/-- Beside every inner pitch there is an inner pitch away from X. -/
theorem away (inside : Dusk.Bulk j.s i) (o X : ℤ) : ∃ k, Dusk.Bulk j.s k ∧ i ≤ k+3000 ∧ k ≤ i+3000 ∧
    460*(j.s.B:ℤ) ≤ |X-pitch j o k| := by
  have wide := Debit.broadWidth j
  have B : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  by_cases ok : 460*(j.s.B:ℤ) ≤ |X-pitch j o i|
  · exact ⟨i,inside,by omega,by omega,ok⟩
  push Not at ok
  have move (k : ℕ) (gap : i = k+3000 ∨ k = i+3000) : 460*(j.s.B:ℤ) ≤ |X-pitch j o k| := by
    have eq : pitch j o i-pitch j o k = ((i:ℤ)-k)*j.s.B := by
      simp only [pitch,Nineteen.place]; ring
    have dist : |pitch j o i-pitch j o k| = 3000*(j.s.B:ℤ) := by
      rw [eq,abs_mul,abs_of_pos B]
      congr 1
      rcases gap with rfl|rfl
      · push_cast; rw [abs_of_nonneg] <;> omega
      push_cast; rw [abs_of_nonpos] <;> omega
    have tri := abs_sub_le (pitch j o i) X (pitch j o k)
    rw [abs_sub_comm (pitch j o i) X] at tri
    omega
  unfold Dusk.Bulk at inside
  by_cases up : i < j.s.Q/4 ∨ (j.s.Q/2 ≤ i ∧ i < 3*(j.s.Q/4))
  · exact ⟨i+3000,by unfold Dusk.Bulk; omega,by omega,by omega,move _ (.inr rfl)⟩
  exact ⟨i-3000,by unfold Dusk.Bulk; omega,by omega,by omega,move _ (.inl (by omega))⟩

/-- Phases along a full row change by at most one per pitch. -/
theorem cohort_phase (row : cohort j.r j.h o b) (n : ℕ) : ∀ i, i+n < j.s.Q →
    Phase.phase j (pitch j o (i+n)) b ≤ Phase.phase j (pitch j o i) b+n ∧
    Phase.phase j (pitch j o i) b ≤ Phase.phase j (pitch j o (i+n)) b+n := by
  induction n with
  | zero => intro i _; exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    intro i on
    have old := ih i (by omega)
    have bond := row.1.1.2 (i+n) (by omega)
    have one := age_step (m:=(stateRow j.r j.h o b (i+n)).age)
      (n:=(stateRow j.r j.h o b (i+n+1)).age) (sibling_offset bond)
    have up := Phase.charge (sibling_offset bond)
    have dn := Phase.charge one.1
    change min (posAge j (pitch j o (i+n+1)) b) (j.s.U-posAge j (pitch j o (i+n+1)) b) ≤
      min (posAge j (pitch j o (i+n)) b) (j.s.U-posAge j (pitch j o (i+n)) b)+1 at up
    change min (posAge j (pitch j o (i+n)) b) (j.s.U-posAge j (pitch j o (i+n)) b) ≤
      min (posAge j (pitch j o (i+n+1)) b) (j.s.U-posAge j (pitch j o (i+n+1)) b)+1 at dn
    change Phase.phase j (pitch j o (i+n+1)) b ≤ Phase.phase j (pitch j o (i+n)) b+1 at up
    change Phase.phase j (pitch j o (i+n)) b ≤ Phase.phase j (pitch j o (i+n+1)) b+1 at dn
    rw [← add_assoc]
    omega

theorem cohort_near (row : cohort j.r j.h o b) (hi : i < j.s.Q) (hk : k < j.s.Q)
    (left : i ≤ k+n) (right : k ≤ i+n) :
    Phase.phase j (pitch j o k) b ≤ Phase.phase j (pitch j o i) b+n := by
  rcases le_total i k with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    have := (cohort_phase row m i hk).1
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have := (cohort_phase row m k hi).2
  omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust

#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.side_of_hit
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.side_back
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.away
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.cohort_near
