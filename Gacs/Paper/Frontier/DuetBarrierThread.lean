module

public import Gacs.Paper.Frontier.DuetBarrierFollow

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

namespace Barrier
variable {n m : ℕ} {l r : Time}

variable {ρ : Time → ℕ}

/-- Backward construction of the adjacent vacancy path. The
two rail endpoints need not be reached until the last extension. -/
structure Thread (j : MachineStage g) (dye : Bool) (X : ℤ) (p q : Time) (ρ : Time → ℕ) : Prop where
  order : p ≤ q
  first : Bad (g:=g) j dye ((ray j.s X true).place (ρ p)) p
  last : ρ q = 44
  range : ∀ u ∈ Set.Icc p q, 1 ≤ ρ u ∧ ρ u ≤ 87
  blocked : ∀ u ∈ Set.Icc p q, Blocked (g:=g) j dye ((ray j.s X true).place (ρ u)) u
  cross : ∀ l r, p ≤ l → l ≤ r → r ≤ q → ∀ k,
    (ρ l ≤ k ∧ k ≤ ρ r ∨ ρ r ≤ k ∧ k ≤ ρ l) →
      ∃ v ∈ Set.Icc l r, ρ v = k

theorem Thread.extend (run : Thread (g:=g) j dye X p q ρ)
    (inside : 1 < ρ p ∧ ρ p < 87) (date : u < p)
    (near : n = ρ p+1 ∨ n+1 = ρ p)
    (vac : Bad (g:=g) j dye ((ray j.s X true).place n) u)
    (blocked : ∀ v ∈ Set.Icc u p, Blocked (g:=g) j dye ((ray j.s X true).place (ρ p)) v) :
    ∃ σ, Thread (g:=g) j dye X u q σ := by
  let σ := fun z => if z ≤ u then n else ρ (max p z)
  have first : σ u = n := ite_eq_left le_rfl
  have old (z) (h : p ≤ z) : σ z = ρ z := by
    simp only [σ,ite_eq_right (date.trans_le h).not_ge,max_eq_right h]
  have link (z) (h : u < z) : σ z = ρ (max p z) := ite_eq_right h.not_ge
  refine ⟨σ,date.le.trans run.order,by rw [first];exact vac,
    (old q run.order).trans run.last,?_,?_,?_⟩
  · intro z h
    rcases h.1.eq_or_lt with h|l
    · rw [←h,first];omega
    rw [link _ l]
    exact run.range _ ⟨le_max_left _ _,max_le run.order h.2⟩
  · intro z h
    rcases h.1.eq_or_lt with h|l
    · rw [←h,first]
      exact ⟨u,le_rfl,vac,fun _ e => (e.2.not_ge e.1).elim⟩
    rcases le_total z p with a|a
    · rw [link _ l,max_eq_left a];exact blocked _ ⟨l.le,a⟩
    rw [old _ a]
    exact run.blocked _ ⟨a,h.2⟩
  · intro l r ul lr rq k inside'
    by_cases hit : σ l = k
    · exact ⟨l,⟨le_rfl,lr⟩,hit⟩
    have ur := ul.trans lr
    have ur' : u < r := ur.lt_of_ne (by
      rintro rfl
      have := le_antisymm ul lr
      subst l
      omega)
    rw [link r ur'] at inside'
    have bridge : ρ (max p l) ≤ k ∧ k ≤ ρ (max p r) ∨
        ρ (max p r) ≤ k ∧ k ≤ ρ (max p l) := by
      rcases ul.eq_or_lt with e|e
      · subst l
        rw [max_eq_left date.le]
        omega
      rw [←link _ e]; exact inside'
    rcases le_total r p with a|a
    · rw [max_eq_left (lr.trans a),max_eq_left a] at bridge
      exact ⟨r,⟨lr,le_rfl⟩,by rw [link _ ur',max_eq_left a];omega⟩
    rw [max_eq_right a] at bridge
    obtain ⟨v,b,eq⟩ := run.cross _ _ (le_max_left _ _) (max_le a lr) rq _ bridge
    exact ⟨v,⟨(le_max_right _ _).trans b.1,b.2⟩,(old _ ((le_max_left _ _).trans b.1)).trans eq⟩

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

