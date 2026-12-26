module

public import Gacs.Paper.Frontier.HueHome

/-! §§14.13–15, 21.12. A solid cell of home o has a trace through its own color and its own grid. The trace ends at an early date in a solid
cell of the same home, or earlier at a cell which finished its period on the body of o. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
open Stage Cradle.Splice Ridge
variable {p : Design} {δ : ℝ} {r : Stage p δ} {o : ℤ} {a : Time} {d : Bool}

/-- A solid cell of home o. With m it is a member. -/
def Kept (r : Stage p δ) (m : Prop) (o x : ℤ) (q : Time) : Prop := Own r o x q ∧ (m → (r.data x q).kind = .member)

/-- A strand which stays near the body. -/
def Rope (r : Stage p δ) (d : Bool) (o x : ℤ) (q : Time) : Prop := Strand r d o x q ∧ |x-o| ≤ 4*((r.s.Q:ℤ)*r.s.B)

/-- Followed back, a solid cell of home o stays on its grid and in its color, and a member comes from members. -/
theorem own_trace {k : Prop} (up : r.s.n ≠ 0) (late : r.M.P.upper < a) {S : Set ℤ} {V : Time}
    (guard : ∀ y ∈ S, ∀ q ≤ V, Fourteen.guard r.M r.h y q true)
    (inside : ∀ y q, a ≤ q+r.M.P.upper → q ≤ V → Kept r k o y q → y ∈ S)
    {x : ℤ} {v : Time} (vV : v ≤ V) (av : a ≤ v) (here : Kept r k o x v) (ink : r.hue (r.h x v) = d) :
    ∃ y c, a < c+r.M.P.upper ∧ c ≤ v ∧ Trace (fun y q => Strand r d o y q ∧ y ∈ S) r.s.B x v y c ∧
      ((c < a+r.M.P.upper ∧ Kept r k o y c) ∨
        (Ripe r o y c ∧ ∃ m, c < m ∧ m ≤ v ∧ m < c+r.M.P.upper ∧ belonging r.A o y m)) := by
  have quarter : 0 < r.M.P.lower/4 := by have := r.M.P.pos; positivity
  suffices ∀ n : ℕ, ∀ x v, v ≤ V → a ≤ v → v ≤ a+(n:Time)*(r.M.P.lower/4) → Kept r k o x v → r.hue (r.h x v) = d →
      ∃ y c, a < c+r.M.P.upper ∧ c ≤ v ∧ Trace (fun y q => Strand r d o y q ∧ y ∈ S) r.s.B x v y c ∧
      ((c < a+r.M.P.upper ∧ Kept r k o y c) ∨
        (Ripe r o y c ∧ ∃ m, c < m ∧ m ≤ v ∧ m < c+r.M.P.upper ∧ belonging r.A o y m)) by
    obtain ⟨n,hn⟩ := Archimedean.arch v quarter
    rw [nsmul_eq_mul] at hn
    exact this n x v vV av (hn.trans le_add_self) here ink
  have pos : 0 < r.M.P.upper := r.M.P.pos.trans_le r.M.P.ordered
  intro n
  induction n with
  | zero =>
    intro x v vV av cap here ink
    have e : v = a := le_antisymm (by simpa using cap) av
    subst e
    exact ⟨x,v,lt_add_of_pos_right _ pos,le_rfl,.stay le_rfl fun q h => by
      rw [le_antisymm h.2 h.1]; exact ⟨⟨⟨here.1.on,ink⟩,here.1.grid⟩,inside x v le_self_add ‹_› here⟩,.inl ⟨lt_add_of_pos_right _ pos,here⟩⟩
  | succ n ih =>
    intro x v vV av cap here ink
    by_cases early : v < a+r.M.P.upper
    · exact ⟨x,v,lt_of_le_of_lt av (lt_add_of_pos_right _ pos),le_rfl,.stay le_rfl fun q h => by
        rw [le_antisymm h.2 h.1]; exact ⟨⟨⟨here.1.on,ink⟩,here.1.grid⟩,inside x v (av.trans le_self_add) vV here⟩,.inl ⟨early,here⟩⟩
    have site := inside x v (av.trans le_self_add) vV here
    have clean (q : Time) (h : q ≤ v) := guard x site q (h.trans vV)
    obtain ⟨q,aq,step,on,cause⟩ := own_step late (le_of_not_gt early) clean here.1
    have qv : q ≤ v := le_self_add.trans step
    have held (s : Time) (hs : s ∈ Set.Icc q v) : Strand r d o x s ∧ x ∈ S := by
      refine ⟨⟨⟨on s hs,?_⟩,here.1.grid⟩,site⟩
      rw [←ink]
      exact (r.keep_hue up hs.2 (fun u _ uv => clean u uv) fun u l h => on u ⟨hs.1.trans l,h⟩).symm
    have first := held q ⟨le_rfl,qv⟩
    rcases cause with ⟨own,keep⟩|⟨ripe,m,qm,mv,mq,mem⟩|⟨y,near,own,same,keep⟩
    · by_cases old : q < a
      · exact ⟨x,q,aq,qv,.stay qv held,.inl ⟨old.trans (lt_add_of_pos_right _ pos),own,fun h => keep (here.2 h)⟩⟩
      have cap' : q ≤ a+(n:Time)*(r.M.P.lower/4) := by
        rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cap
        exact le_of_add_le_add_right (step.trans cap)
      obtain ⟨y,c,ac,cq,tr,fin⟩ := ih x q (qv.trans vV) (le_of_not_gt old) cap' ⟨own,fun h => keep (here.2 h)⟩ first.1.1.2
      refine ⟨y,c,ac,cq.trans qv,(Trace.stay qv held).append tr,?_⟩
      rcases fin with h|⟨h,m,cm,mq,rest⟩
      · exact .inl h
      exact .inr ⟨h,m,cm,mq.trans qv,rest⟩
    · refine ⟨x,q,aq,qv,.stay qv held,.inr ⟨ripe,m,qm,mv,mq,mem⟩⟩
    have ink' := same.trans ink
    by_cases old : q < a
    · exact ⟨y,q,aq,qv,.step qv held near (.stay le_rfl fun u h => by
        rw [le_antisymm h.2 h.1]; exact ⟨⟨⟨own.on,ink'⟩,own.grid⟩,inside y q aq.le (qv.trans vV) ⟨own,fun h => keep (here.2 h)⟩⟩),.inl ⟨old.trans (lt_add_of_pos_right _ pos),own,fun h => keep (here.2 h)⟩⟩
    have cap' : q ≤ a+(n:Time)*(r.M.P.lower/4) := by
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at cap
      exact le_of_add_le_add_right (step.trans cap)
    obtain ⟨z,c,ac,cq,tr,fin⟩ := ih y q (qv.trans vV) (le_of_not_gt old) cap' ⟨own,fun h => keep (here.2 h)⟩ ink'
    refine ⟨z,c,ac,cq.trans qv,.step qv held near tr,?_⟩
    rcases fin with h|⟨h,m,cm,mq,rest⟩
    · exact .inl h
    exact .inr ⟨h,m,cm,mq.trans qv,rest⟩

#print axioms own_trace
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
