module

public import Anchor22.Ledge

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.NearTurn
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Chain
variable {p : Design} {d : ℝ} {j : Stage p d} {x y : ℤ} {c r : Bool} {R k m n : ℕ} {a b t u w T : Time}

namespace Ledge105
variable (q : Ledge105 j x c R a b)
include q

/-- The interior calculation is the same as Shelf.round. At pitch zero
the actual visible neighbor either has equal age, grants a safe cut
or permits the prospective step at this end. -/
theorem round (still : Gacs.Paper.Frontier.Shift.back = 0) (aT : a ≤ T)
    (cold : ∀ u ∈ Set.Icc T b, ∀ k ≤ R, (lip j x c u k).frozen.val = 0)
    (ok : ∀ u ∈ Set.Icc T b, ∀ k ≤ R, paidUp j.s R n k (lip j x c u k).age.on)
    (lo : T+0*j.s.high+tau 266 j.M.P.upper ≤ t) (hi : t ≤ b) (hk : k ≤ R) :
    paidUp j.s R (n+1) k (lip j x c t k).age.on := by
  have big := q.room
  have wide : 4*j.s.Q ≤ j.s.U := le_add_self
  have more : 4*j.s.Q < j.s.U := by
    have := (stages j.s).2
    have : j.s.U = j.s.stop+4*j.s.Q := rfl
    omega
  have narrow := q.narrow
  have Wt : T+0*j.s.high ≤ t := le_self_add.trans lo
  have Tt : T ≤ t := le_self_add.trans Wt
  by_cases edge : k = R
  · subst edge
    have := (q.rim t ⟨aT.trans Tt,hi⟩).1
    exact .inl (by omega)
  have kR : k < R := by omega
  have life := (q.life k (by omega)).during (aT.trans le_self_add) Wt hi
  let good (v : j.L.S) : Prop := paidUp j.s R (n+1) k (j.cell v).2.repair.age.on
  let work (v : j.L.S) : ℕ :=
    if (j.cell v).2.kind = .member ∧ ¬good v then
      cost (j.cell v).2.marchWait+fee (j.cell v).2.repair.doomed else 0
  have done : work (j.h (seatAt j x c k) t) = 0 := by
    refine Fourteen.ready life.run (work:=work) (N:=266)
      (fun _ => by
        unfold work
        split
        · exact le_trans (Nat.add_le_add (cost_le _) (fee_le _)) (by norm_num)
        · exact Nat.zero_le _) ?_ lo
    intro u z Tu ut call
    have Tu' : T ≤ u := le_self_add.trans Tu
    have du : u ∈ Set.Icc T b := ⟨Tu',ut.trans hi⟩
    have da : u ∈ Set.Icc a b := ⟨aT.trans Tu',ut.trans hi⟩
    by_cases fine : (j.cell z).2.kind = .member ∧ ¬good z
    swap
    · left; unfold work; rw [ite_eq_right fine]
    obtain ⟨now,bad⟩ := fine
    have step := j.physical (atTime j.h u) (seatAt j x c k) _ call
    have here : (j.inputAt (seatAt j x c k) u).center.2.kind = .member := life.live u ⟨Tu,ut⟩
    have bare : (Control.cells (j.inputAt (seatAt j x c k) u)).center.frozen.val = 0 := cold u du k hk
    have center₀ : (Control.cells (j.inputAt (seatAt j x c k) u)).center = lip j x c u k := rfl
    have test := (q.life k (by omega)).tests u da
    have paid := ok u du k hk
    have age := q.pair (n:=k) (by omega) da
    have next := ok u du (k+1) (by omega)
    have low := on_lt (lip j x c u k).age
    have low' := on_lt (lip j x c u (k+1)).age
    have rise : (j.cell z).2.repair.age.on = (lip j x c u k).age.on ∨
        (j.cell z).2.repair.age.on = (lip j x c u k).age.on+1 ∨
        ((lip j x c u k).age.on = j.s.U-1 ∧ (j.cell z).2.repair.age.on = 0) := keeps_on still step here now bare
    have place := q.start da (R-k) (by omega)
    rw [show R-(R-k) = k by omega] at place
    have worse : ¬paidUp j.s R (n+1) k (lip j x c u k).age.on :=
      paid_back105 big more (by omega) rise bad
    right
    have mem : (j.cell (j.h (seatAt j x c k) u)).2.kind = .member := here
    have is : work z = cost (j.cell z).2.marchWait+fee (j.cell z).2.repair.doomed := by
      unfold work; exact ite_eq_left (And.intro now bad)
    have was : work (j.h (seatAt j x c k) u) = cost (j.cell (j.h (seatAt j x c k) u)).2.marchWait+
        fee (j.cell (j.h (seatAt j x c k) u)).2.repair.doomed := by
      unfold work; exact ite_eq_left (And.intro mem worse)
    change work z < work (j.h (seatAt j x c k) u)
    rw [is,was]
    have view (r : Bool) (y : ℤ) (place : Gap15.near j.A (seatAt j x c k) r = y)
        (peer : member j.A y u)
        (hue : (j.A.F (j.A.h (seatAt j x c k) u)).color = (j.A.F (j.A.h y u)).color) :
        (j.inputAt (seatAt j x c k) u).adjacent r = true ∧
          (Control.cells (j.inputAt (seatAt j x c k) u)).side r = atCell j.A ⟨y,u⟩ := by
      obtain ⟨adj,side⟩ := j.contact_on (r:=r) (by rw [place];exact hue) here (by rw [place]; exact peer) test
      rw [place] at side
      exact ⟨adj,congrArg (fun q => q.2.repair.toCell) side⟩
    have vin := view c _ (seat_next (by omega)) ((q.life (k+1) (by omega)).live u da) (q.link u da k (by omega)).2.2.2.1
    have inn := vin.2
    have lead := q.leads (n:=k) (by omega) da
    have latek : j.s.U ≤ (lip j x c u k).age.on+105 := paid_late105 narrow paid worse
    have mk : (lip j x c u k).kind = .member := here
    have mk' : (lip j x c u (k+1)).kind = .member := (q.life (k+1) (by omega)).live u da
    have pk := q.pos u da k (by omega)
    have pk' := q.pos u da (k+1) (by omega)
    have sk : seat j c k < j.s.Q := seat_lt (by omega)
    have sk' : seat j c (k+1) < j.s.Q := seat_lt (by omega)
    have matched : Matched (lip j x c u k) (lip j x c u (k+1)) c :=
      ⟨⟨mk,le_of_le_of_eq (Int.natCast_nonneg _) pk.symm,
          lt_of_eq_of_lt pk (by exact_mod_cast sk : ((seat j c k : ℕ) : ℤ) < (j.s.Q : ℤ))⟩,
        ⟨mk',le_of_le_of_eq (Int.natCast_nonneg _) pk'.symm,
          lt_of_eq_of_lt pk' (by exact_mod_cast sk' : ((seat j c (k+1) : ℕ) : ℤ) < (j.s.Q : ℤ))⟩,
        lead.2,(link_facts _ _ _ (q.link u da k (by omega))).2.1⟩
    have result : ((j.cell z).2.repair.age.on = (lip j x c u k).age.on ∧
          cost (j.cell z).2.marchWait+fee (j.cell z).2.repair.doomed <
            cost (j.cell (j.h (seatAt j x c k) u)).2.marchWait+
              fee (j.cell (j.h (seatAt j x c k) u)).2.repair.doomed) ∨
        (j.cell z).2.repair.age.on = (lip j x c u k).age.on+1 ∨
        ((lip j x c u k).age.on = j.s.U-1 ∧ (j.cell z).2.repair.age.on = 0) :=
      climb_permit_on still (c:=c) step here now bare
      (show j.s.U-3*j.s.Q < (lip j x c u k).age.on by clear_value good work; omega)
      vin.1
      (by rw [inn,center₀]; exact matched)
      (by
        rw [inn,center₀]
        refine ⟨(q.life (k+1) (by omega)).live u da,lead.2,lead.1,?_⟩
        exact paid_inner low low' next worse age)
      (by
        intro adj link
        rw [center₀] at link ⊢
        cases k with
        | zero =>
          have eq := siteAt (j:=j) (x:=seatAt j x c 0) (u:=u) (r:=!c) adj
          have eq' : (Control.cells (j.inputAt (seatAt j x c 0) u)).side (!c) =
              atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),u⟩ :=
            congrArg (fun q => q.2.repair.toCell) eq
          rw [eq'] at link ⊢
          have ly : Twelve.legal
              (atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),u⟩).toHead := Control.legal_actor _
          have pos := q.pos u da 0 (by omega)
          rw [seat_zero] at pos
          rcases choices105 still ly mk link pos (q.end_cell da) latek with same|other
          swap
          · exact .inr other
          have next := (same_work link (congrArg Fin.val same)).2.1
          refine .inl ⟨?_,congrArg Fin.on same⟩
          have spot := q.pos u da 0 (by omega)
          change |(lip j x c u 0).addr.val-(j.s.Q:ℤ)/2| <
            |(atCell j.A ⟨Gap15.near j.A (seatAt j x c 0) (!c),u⟩).addr.val-(j.s.Q:ℤ)/2|
          rw [next,spot,seat_zero]
          cases c
          · simp only [Bool.false_eq_true,ite_false,Bool.not_false,sign,ite_true]
            rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
            omega
          simp only [ite_true,Bool.not_true,sign,Bool.false_eq_true,ite_false]
          rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
          omega
        | succ k =>
          have out := (view (!c) _ (seat_back (by omega)) ((q.life k (by omega)).live u da)
            (Eq.symm (q.link u da k (by omega)).2.2.2.1)).2
          have lead₀ := q.leads (n:=k) (by omega) da
          have two := q.pair (n:=k) (by omega) da
          have prev := ok u du k (by omega)
          rw [out]
          refine .inl ⟨lead₀.1,?_⟩
          exact paid_outer105 big more narrow low paid prev worse two)
    rcases result with h|h|h
    · exact h.2
    · exact (bad (paid_step more low paid worse (.inl h))).elim
    exact (bad (paid_step more low paid worse (.inr h))).elim
  by_contra no
  have mem : (j.cell (j.h (seatAt j x c k) t)).2.kind = .member := life.live t ⟨Wt,le_rfl⟩
  have old : ¬good (j.h (seatAt j x c k) t) := no
  unfold work at done
  rw [ite_eq_left (And.intro mem old)] at done
  exact absurd done (Nat.ne_of_gt (Nat.lt_of_lt_of_le (cost_pos _) (Nat.le_add_right _ _)))


theorem rounds_paid (still : Gacs.Paper.Frontier.Shift.back = 0) (n : ℕ) : ∀ t, j.pinTime a Twelve.reach+(n:Time)*(0*j.s.high+tau 266 j.M.P.upper) ≤ t → t ≤ b →
    ∀ k ≤ R, paidUp j.s R n k (lip j x c t k).age.on := by
  have narrow := q.narrow
  have base : a ≤ j.pinTime a Twelve.reach := le_self_add
  induction n with
  | zero => exact fun t lo hi k hk => q.first ⟨base.trans (le_self_add.trans lo),hi⟩ hk
  | succ n ih =>
    intro t lo hi k hk
    refine q.round still (T:=j.pinTime a Twelve.reach+(n:Time)*(0*j.s.high+tau 266 j.M.P.upper)) (base.trans le_self_add)
      (fun u hu m hm => q.bald (by omega) (le_self_add.trans hu.1) hu.2)
      (fun u hu m hm => ih u hu.1 hu.2 m hm) (le_trans (le_of_eq ?_) lo) hi hk
    push_cast; ring

/-- After 2814 dwells for the marks and 534 for every pitch of the block, no pitch of it is in the last ticks. -/
theorem turned (lo : a+2814*j.s.high+(R:Time)*(534*j.s.high) ≤ t) (hi : t ≤ b) (hk : k ≤ R) :
    (lip j x c t k).age.on+2*j.s.Q < j.s.U := by
  have day : t ∈ Set.Icc a b := ⟨le_self_add.trans (le_self_add.trans lo),hi⟩
  have narrow := q.narrow
  obtain ⟨rim,still|deep⟩ := q.rim t day
  swap
  · have := all_deep (f:=fun n => (lip j x c t n).age.on) (Q:=j.s.Q) (U:=j.s.U)
      (fun n hn => q.pair (n:=n) (by omega) day) rim (lt_of_lt_of_le (by omega) deep) hk
    omega
  have e := q.rounds_paid still (2*R) t (le_trans (le_of_eq ?_) lo) hi k hk
  · have low : (lip j x c t k).age.on < j.s.U := on_lt _
    unfold paidUp at e
    omega
  have m : min Twelve.reach delta = 21 := rfl
  have l : Twelve.reach-delta = 42 := rfl
  unfold pinTime tau
  rw [m,l,show coolTime = 128 by rfl]
  rw [show j.M.P.upper = j.s.high from rfl]
  push_cast; ring
end Ledge105
end
end Gacs.Paper.Frontier.Stage.NearTurn
