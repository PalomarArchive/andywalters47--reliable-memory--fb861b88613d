module

public import Gacs.Paper.Uniform.LiveWeaving

/-! §19.5. Every announced interpreter step has an actual
common physical window on a clean wave. No column-by-column
history, clock witness, address prefix or loaded input
string is supplied to the interpreter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Template Access
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {z : Sample}
  (w : Trace v z) (r : Fin 3) (b : Funded v z)

def n (v : Literal p m) (z : Sample) := length (machine v) z (multiplier z.bottom)
def work (v : Literal p m) (z : Sample) := time (machine v) z (multiplier z.bottom)

include b in
theorem covers {i : ℤ} (a : Uniform.closed (n v z) i) : inside z.bottom i := by
  have l : n v z + 1 ≤ z.bottom.Q := b.paid.1
  unfold Uniform.closed at a
  unfold inside
  omega

include b in
theorem speedLimit : firstRun z.bottom r + work v z ≤ paidAt z.bottom r := by
  have h : 3*work v z ≤ z.bottom.Q := b.paid.2
  have j := (overlap _ r b.quarter.1).1
  omega

namespace Trace
variable (u : Inputs w r) (T : ℕ) (l : paidAt z.bottom r ≤ T)
  (h : T ≤ nextRound z.bottom r)
include b u l h

def service : Service v z (multiplier z.bottom) where
  boot i := w.row (loadAt z.bottom i r) i
  row := w.sampled r
  fire := fired z.bottom r
  last := T
  date t := firstRun z.bottom r + t
  init i y := by
    have a := covers b y
    have t := prior _ _ r a b.quarter.1
    refine ⟨w.initialized r a b u,w.proper t a,w.reset b r a,?_,?_⟩
    · rw [w.ordinal t a,Int.toNat_of_nonneg a.1]
    rw [sampled,max_eq_left (Nat.zero_le _),← load_succ]
    exact w.fieldAt t a
  slow _ _ _ y f := congrArg read (w.idle r f)
  fast _ q _ y f := w.step r b (covers b y) f (q.trans_le h)
  endAt := (speedLimit r b).trans l
  mono := fun _ _ e => Nat.add_le_add_left e _
  visits j e i y := by
    let x := firstRun z.bottom r + j
    have j₁ : x < paidAt z.bottom r :=
      lt_of_lt_of_le (Nat.add_lt_add_left e _) (speedLimit r b)
    have g := w.busy r b (covers b (Uniform.inside y)) (Nat.le_add_right _ j) j₁
    exact ⟨x,le_refl _,Nat.lt_succ_self _,g⟩

theorem output : display z (w.row T) = answer (machine v) z := by
  have y := (w.service r b u T l h).output b.job b.scalar
  have q : display z (w.row T) = display z (w.sampled r T) := by
    funext i
    have k := b.narrow
    have a : inside z.bottom (1+(i.val:ℤ)) := by unfold inside; omega
    have e := (ordered _ _ r a b.quarter.1).2.1
    have d := speedLimit r b
    have f : startAt z.bottom (1+(i.val:ℤ)) r ≤ T := by omega
    simp only [display,sampled,max_eq_right f]
  exact q.trans y

end Trace
end
end Gacs.Paper.Uniform.Live.Desk.Wave

