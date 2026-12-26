module

public import Gacs.Paper.Frontier.DuetStand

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

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}

open Sprout
variable {τ : ℕ → Time}

theorem Stand.visit (r : Stand (g:=g) j o i a w v t)
    (run : Walk (g:=g) j (pitch j o i) D w v n τ) {k : ℕ}
    (limit : n ≤ 43) (l : k ≤ n) :
    ∃ z ∈ Set.Icc w (τ k),
      Warm (g:=g) j ((ray j.s (pitch j o i) D).place k) z := by
  apply r.warm _ (Ridge.inward (j:=j) (by omega : k ≤ 120)) _ (run.days k l)
  apply le_trans (run.lag k l)
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 267*k ≤ 12000 by omega)) zero_le) _

theorem Stand.extend (r : Stand (g:=g) j o i a w v t)
    (l : n < 43) (run : Walk (g:=g) j (pitch j o i) D w v n τ) :
    ∃ σ, Walk (g:=g) j (pitch j o i) D w v (n+1) σ := by
  obtain ⟨col,seen⟩ := r.scan _ (Sprout.around j.s _ D l.le)
  have time := run.days n le_rfl
  have age := run.present n le_rfl
  rw [show 44-n = 44-(n+1)+1 by omega] at age
  obtain ⟨z,period,warm⟩ := r.visit run l.le le_rfl
  obtain ⟨d,u,zu,uv,price,side,gap,index,next⟩ := Sprout.inward
    (col.short r.done) (fun _ e => seen _ ⟨e.1,e.2.trans r.done⟩)
    (r.first.trans_le period.1) ⟨period.2,time.2⟩ r.span warm age
  have wu := period.1.trans_lt zu
  obtain ⟨rfl,dir⟩ := orient run.axis side
  rw [Sprout.more] at index next
  let σ := Function.update τ (n+1) u
  have fresh : σ (n+1) = u := Function.update_self _ _ _
  have prior (k) (m : k ≤ n) : σ k = τ k := Function.update_of_ne (by omega) _ _
  refine ⟨σ,?_,?_,?_,?_,?_⟩
  · intro k m
    rcases Nat.eq_or_lt_of_le m with rfl|h
    · rw [fresh]; exact ⟨wu.le,uv.trans time.2⟩
    rw [prior _ (by omega)]
    exact run.days _ (by omega)
  · intro k m
    rcases Nat.eq_or_lt_of_le m with rfl|h
    · rw [fresh]
      exact (run.lag n le_rfl).trans ((add_le_add_left price _).trans (by push_cast; exact le_of_eq (by ring)))
    rw [prior _ (by omega)]
    exact run.lag _ (by omega)
  · intro k m
    rcases Nat.eq_or_lt_of_le m with rfl|h
    · rw [fresh]; exact next
    rw [prior _ (by omega)]
    exact run.present _ (by omega)
  · rw [fresh,index]; exact dir
  · intro k m
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|h
    · rw [fresh,prior _ le_rfl]; exact ⟨uv,gap⟩
    rw [prior _ h,prior _ h.le]
    exact run.linked _ h


theorem Stand.walk (r : Stand (g:=g) j o i a w v t)
    (hot : Growing (g:=g) j (pitch j o i) v 44) :
    ∃ D τ, Walk (g:=g) j (pitch j o i) D w v 43 τ := by
  let D := decide (addrAt j.A ⟨pitch j o i,v⟩ ≤ center j.s)
  have dir : faces j.s D (addrAt j.A ⟨pitch j o i,v⟩) := by
    unfold faces D
    split
    · simp_all only [decide_eq_true_eq]
    · simp only [decide_eq_true_eq] at *
      omega
  have run (k : ℕ) (bound : k ≤ 43) :
      ∃ σ, Walk (g:=g) j (pitch j o i) D w v k σ := by
    induction k with
    | zero =>
      refine ⟨fun _ => v,fun _ _ => ⟨r.start,le_rfl⟩,?_,?_,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
      · simp
      · intro k e
        have := Nat.eq_zero_of_le_zero e
        subst k
        simpa only [Locus.ray,Nat.cast_zero,zero_mul,add_zero,Nat.sub_zero] using hot
      · simpa only [Locus.ray,Nat.cast_zero,zero_mul,add_zero] using dir
    | succ k ih =>
      obtain ⟨σ,walk⟩ := ih (by omega)
      exact r.extend bound walk
  exact ⟨D,run _ le_rfl⟩


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

