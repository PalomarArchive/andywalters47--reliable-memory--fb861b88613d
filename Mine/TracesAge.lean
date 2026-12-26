module

public import Mine.TracesTrail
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

/-! The ages of the members of a bay after `dawn`: each descends, by a trail less than 5633 dwells long,
from a member of one of the two lips, and along a trail the age moves by less than 200 steps a dwell. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k l m n A B C U : ℕ} {a b c g o s t u v w z lo hi : Time}

theorem round.trans (hA : A < U) (hB : B < U) (hC : C < U) (h : round U n A B) (h' : round U m B C) :
    round U (n+m) A C := by
  unfold round at *; omega

theorem round.symm (h : round U n A B) : round U n B A := by unfold round at *; omega

theorem round.mono (h : round U n A B) (nm : n ≤ m) : round U m A B := by unfold round at *; omega

theorem run_round {x : ℤ} (run : MemberRun j.A x s t) (short : t ≤ s+(n:Time)*j.s.high) :
    round j.s.U (2*n+2) (spot j x s).age.on (spot j x t).age.on := by
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x x run.first
  have ticks : g.n ≤ 2*n+2 := j.grid_span run g short
  have all : ∀ c ≤ g.n, round j.s.U c (spot j x s).age.on (spot j x (g.date c)).age.on := by
    intro c
    induction c with
    | zero => intro _; rw [g.first]; exact .inl ⟨by omega,by omega⟩
    | succ c ih =>
      intro hc
      refine (ih (by omega)).trans (on_lt (spot j x s).age) (on_lt (spot j x (g.date c)).age)
        (on_lt (spot j x (g.date (c+1))).age) ?_
      have near₀ := near_on (j.pin_step run g (i:=c) (by omega))
      change (spot j x (g.date (c+1))).age.on = (spot j x (g.date c)).age.on ∨
        (spot j x (g.date (c+1))).age.on = (spot j x (g.date c)).age.on+1 ∨
        (spot j x (g.date c)).age.on = (spot j x (g.date (c+1))).age.on+1 ∨
        ((spot j x (g.date c)).age.on+1 = j.s.U ∧ (spot j x (g.date (c+1))).age.on = 0) ∨
        ((spot j x (g.date c)).age.on = 0 ∧ (spot j x (g.date (c+1))).age.on+1 = j.s.U) at near₀
      unfold round; omega
  have := all g.n le_rfl
  rw [g.last] at this
  exact this.mono ticks

/-- The state of a trail at pitch k and time t: a base age `base`, c dwells-long slabs done since `a`, the
present slab entered at pitch K at time T with age A, and an entry age for each pitch met in it. -/
structure Slab (X : ℕ → ℤ) (j : Stage p d) (P : ℕ → Prop) (a : Time) (L k : ℕ) (t : Time) : Prop where
  held : Held j (X k) t
  data : ∃ (base c K A : ℕ) (T : Time), P base ∧ base < j.s.U ∧ A < j.s.U ∧ a+(c:Time)*j.s.high ≤ T ∧ T ≤ t ∧
    t ≤ T+j.s.high ∧ round j.s.U (200*c+1) base A ∧ L ≤ K ∧ K ≤ L+20 ∧
    ∀ m, (K ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ K) → ∃ s, T < s+j.s.high ∧ s ≤ t ∧
      member j.A (X m) s ∧ round j.s.U (9*((K-m)+(m-K))) A (spot j (X m) s).age.on

/-- Two members of a column at dates two dwells apart. -/
def Steady (j : Stage p d) (x : ℤ) (lo hi : Time) : Prop :=
  ∀ s ∈ Set.Icc lo hi, ∀ t ∈ Set.Icc lo hi, s ≤ t → t ≤ s+2*j.s.high → member j.A x s → member j.A x t →
    round j.s.U 6 (spot j x s).age.on (spot j x t).age.on

theorem Steady.both {x : ℤ} (S : Steady j x lo hi) (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi)
    (st : s ≤ t+2*j.s.high) (ts : t ≤ s+2*j.s.high) (ms : member j.A x s) (mt : member j.A x t) :
    round j.s.U 6 (spot j x s).age.on (spot j x t).age.on := by
  rcases le_total s t with h|h
  · exact S s hs t ht h ts ms mt
  exact (S t ht s hs h st mt ms).symm

variable {X : ℕ → ℤ} {P : ℕ → Prop}

/-- The age at a seat of the present vertex. -/
theorem Slab.seat (S : Steady j (X k) lo hi) (la : lo+j.s.high < a) (th : t ≤ hi) (st : Seat j (X k) t s)
    {A : ℕ} {T : Time} (aT : a ≤ T) (Tt : T ≤ t) (tT : t ≤ T+j.s.high) (hA : A < j.s.U)
    (stock : ∃ s, T < s+j.s.high ∧ s ≤ t ∧
      member j.A (X k) s ∧ round j.s.U n A (spot j (X k) s).age.on) :
    round j.s.U (n+6) A (spot j (X k) s).age.on := by
  obtain ⟨z,z₀,z₁,mz,rz⟩ := stock
  have two : (2:Time)*j.s.high = j.s.high+j.s.high := two_mul _
  have low {y : Time} (h : T < y+j.s.high) : lo ≤ y :=
    (lt_of_add_lt_add_right (la.trans_le (aT.trans h.le))).le
  refine rz.trans hA (on_lt (spot j (X k) z).age) (on_lt (spot j (X k) s).age)
    (S.both ⟨low z₀,z₁.trans th⟩ ⟨low (Tt.trans_lt st.2.1),st.1.trans th⟩ ?_ ?_ mz st.2.2)
  · rw [two,←add_assoc]
    exact (z₁.trans st.2.1.le).trans le_self_add
  rw [two,←add_assoc]
  exact st.1.trans (tT.trans (add_le_add_left z₀.le _))

/-- The first vertex after a lip. -/
theorem Slab.enter {L : ℕ} (Ll : L ≤ l) (lL : l ≤ L+20) (held : Held j (X l) u) (au : a ≤ u) (hb : P n) (hn : n < j.s.U)
    (st : Seat j (X l) u s) (r : round j.s.U 1 n (spot j (X l) s).age.on) : Slab X j P a L l u := by
  refine ⟨held,n,0,l,_,u,hb,hn,(on_lt (spot j (X l) s).age),?_,le_rfl,le_self_add,r,Ll,lL,?_⟩
  · rw [Nat.cast_zero,zero_mul,add_zero]; exact au
  intro m hm
  have : m = l := by omega
  subst this
  exact ⟨s,st.2.1,st.1,st.2.2,.inl ⟨by omega,by omega⟩⟩

/-- One link between two vertices of the band. -/
theorem Slab.next {L : ℕ} (h : Slab X j P a L k t) (S : Steady j (X k) lo hi) (la : lo+j.s.high < a)
    (th : t ≤ hi) (tu : t ≤ u) (kl : k ≤ l+1) (lk : l ≤ k+1) (k₀ : L ≤ k) (k₁ : k ≤ L+20) (l₀ : L ≤ l)
    (l₁ : l ≤ L+20)
    (held : Held j (X l) u) (sk : Seat j (X k) t s) (sl : Seat j (X l) u z)
    (r : round j.s.U 1 (spot j (X k) s).age.on (spot j (X l) z).age.on) : Slab X j P a L l u := by
  obtain ⟨_,base,c,K,A,T,hb,hB,hA,aT,Tt,tT,rb,K₀,K₁,stock⟩ := h
  have here := Slab.seat S la th sk (le_self_add.trans aT) Tt tT hA (stock k (by omega))
  have there := here.trans hA (on_lt (spot j (X k) s).age) (on_lt (spot j (X l) z).age) r
  by_cases big : u ≤ T+j.s.high
  · refine ⟨held,base,c,K,A,T,hb,hB,hA,aT,Tt.trans tu,big,rb,K₀,K₁,?_⟩
    intro m hm
    by_cases old : K ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ K
    · obtain ⟨y,y₀,y₁,y₂⟩ := stock m old
      exact ⟨y,y₀,y₁.trans tu,y₂⟩
    have : m = l := by omega
    subst this
    exact ⟨z,(Tt.trans tu).trans_lt sl.2.1,sl.1,sl.2.2,there.mono (by omega)⟩
  have big := (lt_of_not_ge big).le
  refine ⟨held,base,c+1,l,_,u,hb,hB,(on_lt (spot j (X l) z).age),?_,le_rfl,le_self_add,
    (rb.trans hB hA (on_lt (spot j (X l) z).age) there).mono (by omega),l₀,l₁,?_⟩
  · rw [Nat.cast_succ,add_one_mul,←add_assoc]
    exact (add_le_add_left aT _).trans big
  intro m hm
  have : m = l := by omega
  subst this
  exact ⟨z,sl.2.1,sl.1,sl.2.2,.inl ⟨by omega,by omega⟩⟩

/-- The age at the end. -/
theorem Slab.last {L N : ℕ} (h : Slab X j P a L k t) (S : Steady j (X k) lo hi) (la : lo+j.s.high < a)
    (th : t ≤ hi) (k₀ : L ≤ k) (k₁ : k ≤ L+20) (m : member j.A (X k) t) (len : t ≤ a+(N:Time)*j.s.high) :
    ∃ base, P base ∧ round j.s.U (200*N+200) base (spot j (X k) t).age.on := by
  obtain ⟨_,base,c,K,A,T,hb,hB,hA,aT,Tt,tT,rb,K₀,K₁,stock⟩ := h
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have here := Slab.seat S la th ⟨le_rfl,lt_add_of_pos_right _ pos,m⟩ (le_self_add.trans aT) Tt tT hA
    (stock k (by omega))
  have cN : c ≤ N := by
    have := le_of_add_le_add_left ((aT.trans Tt).trans len)
    exact_mod_cast le_of_mul_le_mul_right this pos
  exact ⟨base,hb,(rb.trans hB hA (on_lt (spot j (X k) t).age) here).mono (by omega)⟩
end
end Gacs.Paper.Frontier.Stage
#print axioms Gacs.Paper.Frontier.Stage.Slab.next
#print axioms Gacs.Paper.Frontier.Stage.Slab.last
