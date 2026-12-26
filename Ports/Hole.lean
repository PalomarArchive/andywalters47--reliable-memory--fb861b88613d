module

public import Ports.Trace
public import Debit22.Stock
public import Wait.Fresh

/-! CLAUDE_1, 24 December 2026. §§17.2, 19.5. A date at which the colony has a hole: its birth, or a leftover nonmember
cell of a former owner. Shortly afterwards some inner site away from the strike is not warm. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Stage.RecoveryWindow Stage.Doom Spread Impact

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b c d q r s t u v w E : Time} {y z : ℤ} {i k n : ℕ}


theorem excludes_far (r : MachineStage g)
    (cover : PaidRow (g:=g) r o a t)
    (base : Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o)
    (stock : Mature (atCell r.A ⟨x,t⟩) (15000000*r.s.Q))
    (past : a+r.s.high < u)
    (mem : belonging r.A o y u)
    (short : u+2132000000*r.s.high ≤ t) (close : |y-x| ≤ 4000000*(r.s.B:ℤ)) : False := by
  obtain ⟨k,dest,rfl⟩ := Cradle.Splice.spot mem
  let m := 15000000*r.s.Q
  have loss : m ≤ 15000000*r.s.Q := le_rfl
  let f := Locus.residue r.A x t
  have here : innerAddr r.s f := (located x _).1
  obtain ⟨i,j,e⟩ := signed_reach f k
  have path : Locus.Approach r.A o x (Nineteen.place r.s o k) t j i := by
    refine ⟨base,?_,?_⟩
    · have init : x-f*r.s.B = o := base
      unfold Nineteen.place
      rw [← e,←init]
      ring
    change innerAddr r.s (f+(i:ℤ)*sign j)
    rw [e]
    unfold innerAddr
    omega
  have size : i ≤ r.s.Q := by
    unfold innerAddr at here
    cases j <;> simp [sign] at e <;> omega
  have inspected : Sight r.A (Nineteen.place r.s o k) j i a t := by
    intro n low
    have inside : innerAddr r.s ((k:ℤ)-(n:ℤ)*sign j) := by
      unfold innerAddr at here ⊢
      cases j <;> simp [sign] at e ⊢ <;> omega
    have z := cover.site inside
    rw [sub_mul,←add_sub_assoc] at z
    exact z
  have room : m+1203*i+15000000*r.s.Q ≤ lossJ r.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  have date : u+oldLag r.s i ≤ t := by
    have dist : i ≤ 4000000 := by
      have pos : (0:ℤ) < r.s.B := by exact_mod_cast (limits r.s).2.1
      change |Nineteen.place r.s o k - x| ≤ _ at close
      rw [show Nineteen.place r.s o k = x + (i:ℤ)*sign j*r.s.B from path.reach,add_sub_cancel_left] at close
      have mul := le_of_mul_le_mul_right (by rwa [abs_mul,abs_of_pos pos] at close :
        |(i:ℤ)*sign j| *(r.s.B:ℤ) ≤ 4000000*(r.s.B:ℤ)) pos
      cases j <;> simp [sign] at mul <;> omega
    have charge : oldLag r.s i ≤ 2132000000*r.s.high := by
      unfold oldLag
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i*533 ≤ 2132000000 by omega)) zero_le
    exact (add_le_add_right charge _).trans short
  have bank := Cradle.Splice.bank (Cradle.Splice.fixed r) (r.table (Sprout.funds r))
    r.orders (realClock r) (actualPurge r) inspected cover.span path stock room past date le_rfl
  exact (bank.1 u past le_rfl).1.former mem.2

/-- The last leftover stock of an interval. -/
theorem last_stock (o : ℤ) : Spent (g:=g) j o (s+1) E ∨ ∃ (q : Time) (n : ℕ), n < j.s.Q ∧ s ≤ q ∧ q ≤ E ∧
    Twelve.colony (pitch j o n) (atCell j.A ⟨pitch j o n,q⟩).toHead = o ∧
    Mature (atCell j.A ⟨pitch j o n,q⟩) (15000000*j.s.Q) ∧ Spent (g:=g) j o (q+1) E := by
  let P (k : ℕ) := s ≤ (k:Time) ∧ ∃ y, Twelve.colony y (atCell j.A ⟨y,(k:Time)⟩).toHead = o ∧
    Mature (atCell j.A ⟨y,(k:Time)⟩) (15000000*j.s.Q)
  have last (q : Time) (first : s ≤ q)
      (max : ∀ k : ℕ, (k:Time) ≤ E → P k → (k:Time) ≤ q) : Spent (g:=g) j o (q+1) E := by
    intro v range y base old
    have eq : atCell j.A ⟨y,v⟩ = atCell j.A ⟨y,(⌊v⌋₊:Time)⟩ :=
      congrArg (fun c => (j.cell c).2.core.val) (j.gridline y v)
    have later := lt_of_add_lt_add_right (range.1.trans_lt (Nat.lt_floor_add_one v))
    rw [eq] at base old
    exact later.not_ge (max _ ((Nat.floor_le zero_le).trans range.2) ⟨first.trans later.le,y,base,old⟩)
  by_cases some : ∃ k : ℕ, (k:Time) ≤ E ∧ P k
  · obtain ⟨k,kt,p⟩ := some
    let h := Nat.findGreatest P ⌊E⌋₊
    have found : P h := Nat.findGreatest_spec (P:=P) (Nat.le_floor kt) p
    obtain ⟨start,y,home,old⟩ := found
    obtain ⟨n,site,eq⟩ := Cradle.Splice.writer home
    have ht : (h:Time) ≤ E :=
      (Nat.cast_le.mpr (Nat.findGreatest_le (P:=P) _)).trans (Nat.floor_le zero_le)
    change y = pitch j o n at eq
    subst eq
    exact .inr ⟨h,n,site,start,ht,home,old,last _ start
      fun _ le hit => Nat.cast_le.mpr (Nat.le_findGreatest (Nat.le_floor le) hit)⟩
  exact .inl (last _ le_rfl fun k early hit => (some ⟨k,early,hit⟩).elim)

/-- Nobody near a leftover stock three billion dwells before it. -/
theorem empty_before (dry : j.clearBand o d E) (qE : q ≤ E) (start : d+20*j.s.high ≤ u)
    (date : u+3000000000*j.s.high = q) (base : Twelve.colony x (atCell j.A ⟨x,q⟩).toHead = o)
    (old : Mature (atCell j.A ⟨x,q⟩) (15000000*j.s.Q)) (near : |y-x| ≤ 4000000*(j.s.B:ℤ))
    (when : t ∈ Set.Icc u (u+4*j.s.high)) : ¬belonging j.A o y t := by
  intro mem
  have pos := Damage.positive j.s
  obtain ⟨c,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ u by
    rify at start pos ⊢; linarith only [start,pos,NNReal.coe_nonneg d])
  rw [add_comm] at eq
  have dc : d+10*j.s.high ≤ c := by rify at start eq pos ⊢; linarith only [start,eq,pos]
  have row := (Damage.checked_from dry).paid dc qE
    ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans (le_add_self.trans dc))
    (show q ≤ c+reachSpan j.s by
      refine le_trans ?_ (add_le_add_right (Debit.shortReach j) _)
      rify at date eq pos ⊢; linarith only [date,eq,pos])
  refine excludes_far j row base old ?_ mem ?_ near
  · have lo := when.1; rify at lo eq pos ⊢; linarith only [lo,eq,pos]
  have hi := when.2
  rify at hi date pos ⊢; linarith only [hi,date,pos]

/-- All strikes of a band lie near one place. -/
theorem one_place (band : j.protectedBand o r a E) :
    ∃ z, ∀ y t, j.strike o a E y t → |y-z| ≤ 15*(j.s.B:ℤ) := by
  by_cases some : ∃ z t, j.strike o a E z t
  · obtain ⟨z,t,hit⟩ := some
    refine ⟨z,fun y s h => ?_⟩
    have near := (j.near_hit band h hit).1
    unfold Restore.near at near
    rw [abs_le]; omega
  exact ⟨0,fun y s h => (some ⟨y,s,h⟩).elim⟩

/-- Columns well away from that place are quiet throughout. -/
theorem quiet_off (off : ∀ y t, j.strike o a E y t → |y-z| ≤ 15*(j.s.B:ℤ)) (on : i < j.s.Q)
    (near : |x-pitch j o i| ≤ 1000000*(j.s.B:ℤ)) (far : 25*(j.s.B:ℤ) ≤ |x-z|) (start : a+2*j.s.high ≤ c) (cT : t ≤ E) :
    Frontier.Quiet j.s j.L j.h x c t := by
  intro y close s lo hi bad
  have wide := Debit.broadWidth j
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have big : (100000000:ℤ)*j.s.B ≤ j.s.next.B := by
    rw [(limits j.s).1,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 100000000 ≤ j.s.Q)) pos.le
  have body : ((i:ℤ)+1)*j.s.B ≤ j.s.next.B := by
    rw [(limits j.s).1,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast on) pos.le
  have low : 0 ≤ (i:ℤ)*j.s.B := by positivity
  have place : pitch j o i = o+(i:ℤ)*j.s.B := rfl
  have hit : j.strike o a E y s := by
    refine ⟨?_,?_,hi.trans (add_le_add_left cT _),bad⟩
    · unfold Stage.reach
      rw [place,abs_le] at near
      rw [abs_le] at close
      rw [add_mul,one_mul] at body
      omega
    have h := start.trans_lt lo
    rify at h ⊢; linarith only [h]
  have one := off y s hit
  rw [abs_le] at one close
  rcases le_total 0 (x-z) with h|h
  · rw [abs_of_nonneg h] at far; omega
  rw [abs_of_nonpos h] at far; omega

/-- An inner site near n and away from the strike. -/
theorem pick_site (j : MachineStage g) (o z : ℤ) (on : n < j.s.Q) :
    ∃ i, Dusk.Bulk j.s i ∧ |pitch j o i-pitch j o n| ≤ 2300000*(j.s.B:ℤ) ∧ 1000100*(j.s.B:ℤ) ≤ |pitch j o i-z| := by
  have wide := Debit.broadWidth j
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have place (k : ℕ) : pitch j o k = o+(k:ℤ)*j.s.B := rfl
  have grow (k l m : ℕ) (h : k ≤ l+m) : (k:ℤ)*j.s.B ≤ l*j.s.B+m*j.s.B := by
    rw [←add_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) pos.le
  obtain ⟨i,ink,l,r⟩ := Dusk.near j on
  by_cases first : 1000100*(j.s.B:ℤ) ≤ |pitch j o i-z|
  · refine ⟨i,ink,?_,first⟩
    have h1 := grow _ _ _ l
    have h2 := grow _ _ _ r
    rw [place,place,abs_le]
    push_cast at h1 h2
    omega
  push Not at first
  by_cases side : n ≤ j.s.Q/2
  · obtain ⟨k,ink',l',r'⟩ := Dusk.near j (show n+2100000 < j.s.Q by omega)
    have h1 := grow (n+2100000) _ _ r'
    have h2 := grow k (n+2100000) _ l'
    have h3 := grow _ _ _ l
    have h4 := grow _ _ _ r
    push_cast at h1 h2 h3 h4
    rw [place,abs_lt] at first
    refine ⟨k,ink',?_,?_⟩
    · rw [place,place,abs_le]; rw [add_mul] at h1 h2; omega
    rw [place]
    rw [add_mul] at h1 h2
    refine le_trans ?_ (le_abs_self _)
    omega
  obtain ⟨k,ink',l',r'⟩ := Dusk.near j (show n-2100000 < j.s.Q by omega)
  have back : n-2100000+2100000 = n := by omega
  have h1 := grow (n-2100000) _ _ r'
  have h2 := grow k (n-2100000) _ l'
  have h3 := grow _ _ _ l
  have h4 := grow _ _ _ r
  have h5 : (n:ℤ)*j.s.B = ((n-2100000:ℕ):ℤ)*j.s.B+2100000*j.s.B := by
    have e : (n:ℤ) = ((n-2100000:ℕ):ℤ)+2100000 := by omega
    rw [←add_mul,←e]
  push_cast at h1 h2 h3 h4
  rw [place,abs_lt] at first
  refine ⟨k,ink',?_,?_⟩
  · rw [place,place,abs_le]; omega
  rw [place]
  refine le_trans ?_ (neg_le_abs _)
  omega

/-- Nobody around at u: only low phases for the next hundred trillion dwells. -/
theorem low_after (init : j.startBirth) (off : ∀ y t, j.strike o a E y t → |y-z| ≤ 15*(j.s.B:ℤ)) (on : i < j.s.Q)
    (far : 1000100*(j.s.B:ℤ) ≤ |pitch j o i-z|) (start : a+2*j.s.high ≤ u) (uv : u ≤ v) (stop : v ≤ E)
    (span : v ≤ u+100000000000000*j.s.high)
    (none : ∀ y, |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ) → ∀ t ∈ Set.Icc u (u+4*j.s.high), ¬belonging j.A o y t)
    (here : belonging j.A o (pitch j o i) v) : Phase.phase j (pitch j o i) v ≤ 10000000000000000000000 := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have calm (y : ℤ) (near : |y-pitch j o i| ≤ 1000000*(j.s.B:ℤ)) : Frontier.Quiet j.s j.L j.h y u v := by
    refine quiet_off off on near ?_ start stop
    have := abs_sub_le (pitch j o i) y z
    rw [abs_sub_comm (pitch j o i) y] at this
    omega
  have ready : 2*j.s.high ≤ u := le_add_self.trans start
  have read : Debit.Wide.Slice j o (pitch j o i) u v :=
    ⟨init,span,fun y _ near t date => j.quiet_see (calm y near) ready date.1 date.2⟩
  by_contra! large
  obtain ⟨y,near,s,date,mem,_⟩ := Debit.Wide.back i read
    (fun y h => j.quiet_column (calm y h.2) ready) here uv large
  exact none y near s date mem

end
end Gacs.Paper.Frontier.Cradle.Glass
#print axioms Gacs.Paper.Frontier.Cradle.Glass.low_after
#print axioms Gacs.Paper.Frontier.Cradle.Glass.empty_before
#print axioms Gacs.Paper.Frontier.Cradle.Glass.pick_site
#print axioms Gacs.Paper.Frontier.Cradle.Glass.last_stock
