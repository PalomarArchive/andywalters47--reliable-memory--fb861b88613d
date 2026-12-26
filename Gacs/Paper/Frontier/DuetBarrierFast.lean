module

public import Gacs.Paper.Frontier.DuetBarrierTrailGoal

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

theorem firstDead (h : Blocked (g:=g) j dye x v) :
    ¬((j.data x v).kind.live ∧ (atCell j.A ⟨x,v⟩).color = dye) := by
  obtain ⟨t,vt,bad,dormant⟩ := h
  rcases vt.eq_or_lt with rfl|l
  · exact fun live => bad.elim live.1.1 (fun b => b.2 live.2)
  exact fun live => live.1.2 (dormant _ ⟨le_rfl,l⟩)

/-- On moving backwards along a grant or a held interval,
an obstacle cannot pass the occupied coordinate. -/
theorem Trail.bypass (path : Trail (g:=g) j dye X p q ρ)
    (start : p ≤ v) (dates : v ≤ t) (last : t ≤ q)
    (clear : ∀ z ∈ Set.Icc v t, ¬Blocked (g:=g) j dye ((ray j.s X true).place i) z) :
    (i ≤ ρ t → i < ρ v) ∧ (ρ t ≤ i → ρ v < i) := by
  have off (hit : ρ v ≤ i ∧ i ≤ ρ t ∨ ρ t ≤ i ∧ i ≤ ρ v) : False := by
    obtain ⟨z,r,e⟩ := path.cross _ _ start dates last i hit
    have here := path.blocked z ⟨start.trans r.1,r.2.trans last⟩
    rw [e] at here
    exact clear _ r here
  exact ⟨fun l => lt_of_not_ge (fun h => off (.inl ⟨h,l⟩)),
    fun l => lt_of_not_ge (fun h => off (.inr ⟨l,h⟩))⟩

/-- The vacancy cannot remain within the band for the time it
takes the protected member path to cross from the outer pitch. -/
theorem Trail.fast (path : Trail (g:=g) j dye X p q ρ)
    (w : RimTests j.A o X true a b)
    (start : p ≤ a) (endAt : b ≤ q) {n : ℕ}
    (cnt : i+n=88)
    (span : beginRim j.s a + n*(3206010*j.s.high) ≤ t) (done : t ≤ b)
    (yes : Tint.tinted j.A dye o ((ray j.s X true).place i) t)
    (front : i ≤ ρ t) : False := by
  have before : p ≤ beginRim j.s a := start.trans le_self_add
  induction n generalizing i t with
  | zero =>
    have on := path.range t ⟨before.trans (le_self_add.trans span),done.trans endAt⟩
    omega
  | succ n ih =>
    let u := beginRim j.s a + n*(3206010*j.s.high)
    obtain ⟨v,uv,vt,next,clear⟩ := step w (i:=i) (u:=u) (by omega)
      le_self_add (by rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at span;exact span) done yes
    have go := (path.bypass (before.trans (le_self_add.trans uv)) vt
      (done.trans endAt) clear).1 front
    exact ih (i:=i+1) (by omega) uv (vt.trans done) next go

end Barrier

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

