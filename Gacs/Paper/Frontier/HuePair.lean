module

public import Gacs.Paper.Frontier.HueToll
public import Gacs.Paper.Frontier.HueIssue

/-! §§14.16, 20.2, 21.12. A full young row keeps every cell of another grid off its body until its own cut, and the cut costs almost
one work period. So two overlapping bodies cannot both hold a young full row within that time. No color or capture is used. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
namespace Stage.RimStrip
variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a b u w : Time} {i k A : ℕ}

/-- While the row is full, a cell which overlaps the body is one of its own. -/
theorem own_grid (strip : j.RimStrip o a b i) (at' : w ∈ Set.Icc a b) (on : j.M.L.present (j.h y w))
    (lo : o-(j.s.B:ℤ) < y) (hi : y < o+(j.s.Q:ℤ)*j.s.B) : ∃ k < j.s.Q, y = Nineteen.place j.s o k := by
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have row := (strip.rows w at').2.2
  have size := (stages j.s).1
  have legal := j.ground.regular.legal w
  have q0 : 0 < j.s.Q := by omega
  rcases lt_or_ge y o with left|right
  · have first := (row 0 q0).1
    have at0 : Nineteen.place j.s o 0 = o := by simp [Nineteen.place]
    rw [at0] at first
    exact ((legal y o on first left).not_gt (by change o < y+(j.s.B:ℤ);omega)).elim
  let m := (y-o)/(j.s.B:ℤ)
  have m0 : 0 ≤ m := Int.ediv_nonneg (by omega) pos.le
  have mQ : m < j.s.Q := Int.ediv_lt_of_lt_mul pos (by omega)
  have split : (y-o)%(j.s.B:ℤ)+(j.s.B:ℤ)*m = y-o := Int.emod_add_mul_ediv _ _
  have rem0 := Int.emod_nonneg (y-o) pos.ne'
  have remB := Int.emod_lt_of_pos (y-o) pos
  have site : m.toNat < j.s.Q := by omega
  have eq : Nineteen.place j.s o m.toNat = o+(j.s.B:ℤ)*m := by
    unfold Nineteen.place
    rw [Int.toNat_of_nonneg m0,mul_comm]
  refine ⟨m.toNat,site,?_⟩
  by_contra ne
  have cell := (row m.toNat site).1
  rw [eq] at ne cell
  exact (legal _ y cell on (by omega)).not_gt (by change y < o+(j.s.B:ℤ)*m+(j.s.B:ℤ);omega)

/-- The price of an age, from any common bound A at the start. -/
theorem age_price (strip : j.RimStrip o a b i) (start : a+2*j.s.high = u) (order : u ≤ b)
    (young : ∀ k < j.s.Q, (j.A.F (j.h (Nineteen.place j.s o k) u)).age.val ≤ A) (on : k < j.s.Q) {G : ℕ}
    (old : G < (j.A.F (j.h (Nineteen.place j.s o k) b)).age.val) :
    u + ((132*(G-(A+j.s.Q))-154 : ℕ):Time)*j.s.low ≤ b := by
  let y := Nineteen.place j.s o k
  let t := a+2820*j.s.high
  have big : 10000 ≤ j.s.Q := by
    have := reach_modulus j.s
    omega
  have au : a ≤ u := le_self_add.trans start.le
  have warm : a+j.s.high ≤ u :=
    (add_le_add le_rfl (by rw [two_mul];exact le_self_add)).trans start.le
  have ut : u ≤ t := start.ge.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 2820) zero_le))
  have run : MemberRun j.A y u b :=
    ⟨j.ground,order,fun v h => ((strip.rows v ⟨au.trans h.1,h.2⟩).2.2 _ on).2,
      fun v h => strip.safe _ on _ ⟨au.trans h.1,h.2⟩⟩
  have init : (j.A.F (j.h y u)).age.val ≤ A := young k on
  have drift (v : Time) (uv : u ≤ v) (vt : v ≤ t) (vb : v ≤ b) :
      (j.A.F (j.h y v)).age.val < A+j.s.Q := by
    have h := j.body_drift (n:=2820) (run.during le_rfl uv vb)
      (by simpa only [t,Nat.cast_ofNat] using vt.trans (add_le_add_left au (2820*j.s.high)))
      (fun _ pos => (strip.before_cut on (warm.trans pos.1) (pos.2.trans vb)).2)
    omega
  rcases le_total b t with early|late
  · have none : 132*(G-(A+j.s.Q))-154 = 0 := by
      have := drift b order early le_rfl
      change _ < (j.A.F (j.h y b)).age.val at old
      omega
    rw [none,Nat.cast_zero,zero_mul,add_zero]
    exact order
  have paid := strip.price on le_rfl late le_rfl
  refine (add_le_add ut (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le)).trans paid
  have := drift t ut le_rfl late
  change _ < (j.A.F (j.h y b)).age.val at old
  change _ ≤ 132*((j.A.F (j.h y b)).age.val-(j.A.F (j.h y t)).age.val)-154
  omega

end Stage.RimStrip
end
end Gacs.Paper.Frontier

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


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Spine

variable {y : ℤ}

namespace Passage
open Seventeen.Locus

/-! §21.12. The same for a dry body: its full young row runs to the next cut, so a foreign cell pays for the whole period. -/
namespace Chain
namespace Seen
variable {A : ℕ}

/-- A foreign cell on the body of a full young row comes only after almost a whole work period. -/
theorem foreign_price (dry : Dry (g:=g) j o w) (floor : 2*j.s.high ≤ a) (start : a+2*j.s.high = u) (order : u ≤ w)
    (warm : ∀ z ∈ Set.Icc a u, members j.r j.h o z) (low : ∀ z ∈ Set.Icc a u, j.belowAt o (j.s.Q/2) z)
    (young : ∀ k < j.s.Q, (j.A.F (j.h (Nineteen.place j.s o k) u)).age.val ≤ A)
    (on : j.M.L.present (j.h y w)) (lo : o-(j.s.B:ℤ) < y) (hi : y < o+(j.s.Q:ℤ)*j.s.B)
    (off : ∀ k < j.s.Q, y ≠ Nineteen.place j.s o k) :
    u + ((132*(j.s.U-j.s.Q-1-(A+j.s.Q))-154 : ℕ):Time)*j.s.low ≤ w := by
  have au : a ≤ u := le_self_add.trans start.le
  obtain ⟨b,ab,bw,strip,cut⟩ := Spine.Passage.Chain.Seen.run dry floor (au.trans order) (by rw [start];exact warm) (low a ⟨le_rfl,au⟩)
  rcases cut with rfl|cut
  · obtain ⟨k,site,eq⟩ := strip.own_grid ⟨ab,le_rfl⟩ on lo hi
    exact (off k site eq).elim
  have size := reach_modulus j.s
  rcases le_total u b with ub|bu
  · have cut' : ¬((j.A.F (j.h (Nineteen.place j.s o (j.s.Q/2)) b)).age.val+j.s.Q < j.s.U) := cut
    have gap := (sizes j.s (Sprout.funds j)).2.1
    have old : j.s.U-j.s.Q-1 < (j.A.F (j.h (Nineteen.place j.s o (j.s.Q/2)) b)).age.val := by omega
    exact (strip.age_price start ub young (by omega : j.s.Q/2 < j.s.Q) old).trans bw
  exact (cut (low b ⟨ab,bu⟩)).elim

#print axioms foreign_price

end Seen
end Chain

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
