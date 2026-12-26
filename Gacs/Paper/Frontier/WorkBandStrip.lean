module

public import Gacs.Paper.Frontier.WorkBandPay
public import Gacs.Paper.Frontier.Processor

/-! The selected task clips every real observation, including exterior
ones. Only the closed interval has to agree with the physical strip.
The two delimiter columns need no assumption on the other side. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}


variable {width a : ℕ} {rows η : Rows ℤ (P.floor n).S} {d : ℕ} {y : ℤ}

theorem Call.replace (e : ∀ k x, Uniform.closed width x → η k x = rows k x)
    (c : Uniform.closed width y) (h : Call P n rows width d y a) :
    Call P n η width d y a := by
  refine ⟨h.read,fun k i j => ?_,?_,?_,?_⟩
  · rw [e _ _ c,e _ _ c,h.held k i j]
  · rw [e _ _ c]; exact h.occupied
  · rw [e _ _ c]; exact h.reset
  obtain ⟨q,w,l,r⟩ := h.switched
  refine ⟨q,by rw [e _ _ c,w],by rw [e _ _ c];exact l,?_⟩
  intro i on
  rw [e _ _ c] at on
  unfold matchesAt
  rw [e _ _ (Uniform.adjacent i (.inl rfl)), e _ _ (Uniform.adjacent i (.inr rfl))]
  exact r i on

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Pass
variable {B : Prop} (g : Pass j o lo hi pivot r B)
include g

def dates (x : ℤ) : ℕ →o Time where
  toFun k := g.date x k
  monotone' := by
    intro a b le
    exact Nat.cast_le.mpr (min_le_min_left _ (max_le_max_left _ le))

def feed (e : j.Task) : Rows ℤ j.L.S :=
  fun k x => j.h (e.x + x*j.M.B) (min e.v (max e.u (g.dates x k)))

structure Inside (e : j.Task) : Prop where
  place : e.x = o
  start : ∀ i < j.s.Q, e.u ≤ g.boot i
  stop : (g.cut:Time) ≤ e.v

variable {e : j.Task}

theorem fromStrip (fit : width < j.s.Q) (cover : g.Inside e) (k : ℕ) (x : ℤ)
    (c : Uniform.closed width x) :
    g.feed e k x = g.rows k x := by
  have on : x.toNat < j.s.Q := by unfold Uniform.closed at c;omega
  have early : e.u ≤ g.dates x k := (cover.start _ on).trans (Nat.cast_le.mpr
    (le_min ((g.ordered on).trans g.extendTo) (le_max_left _ _)))
  have last : g.dates x k ≤ e.v := (Nat.cast_le.mpr (min_le_left _ _)).trans cover.stop
  rw [feed,max_eq_right early,min_eq_right last,rows,point,Nineteen.place,
    Int.toNat_of_nonneg c.1,cover.place]
  rfl

theorem activity {η : Rows ℤ j.L.S} {T : ℕ} (fit : width < j.s.Q) (cost : 3*T ≤ j.s.Q)
    (loc : ∀ k x, Uniform.closed width x → η k x = g.rows k x)
    (sameRule : D.program.rules = (machine v).rules Template.calls)
    (edges : walls D.toTower j.n η width) :
    (∀ k x, Uniform.closed width x →
      Uniform.PendingRead.now Uniform.device (view D.toTower j.n η) k x) ∧
    Uniform.windows Uniform.device width (view D.toTower j.n η) T g.stop := by
  have all : published D.toTower j.n η width := by
    intro k x c
    rcases g.published_at fit k x c with idle|⟨q,h⟩
    · exact .inl (by rw [loc _ _ c,loc _ _ c,idle])
    exact .inr ⟨_,h.replace loc c⟩
  have m := g.marks fit cost
  refine ⟨immediate sameRule edges all,g.mark,m.1,?_⟩
  intro k l
  refine ⟨(m.2 _ l).1,WorkBand.paid sameRule edges all ?_⟩
  intro y i
  obtain ⟨t,u,s,w,h,on⟩ := (m.2 _ l).2 y i
  exact ⟨_,_,s,w,h.replace loc (Uniform.inside i),by rw [loc _ _ (Uniform.inside i)];exact on⟩

end Pass
end
end Gacs.Paper.Frontier.WorkBand
