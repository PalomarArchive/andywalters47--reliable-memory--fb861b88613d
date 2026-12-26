module

public import Gacs.Paper.Uniform.LiveRecoverRun

/-! §19.1. Run all field columns simultaneously, with independent windows at the actual consecutive addresses. No left edge wraps to a preceding symbol or requests an input outside this prefix. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover.Tree
open Gacs.Strong (Word)
open Twelve RS Parity
variable {d n t k m i j : ℕ}
set_option synthInstance.maxSize 1024

variable {w z g N : ℕ} {x : Trace} {u : Expr}

theorem startInvoke {a : Inputs} (w z : ℕ) (p : localAt (a.a 0)) (q : localAt (a.b 0)) :
    Parity.starts (invoke w a z 0) := by
  rw [invoke]
  split
  · exact starts_write _ p
  split
  · exact starts_write _ q
  split
  · apply starts_product
  exact starts_write _ (by intro _ _ _;rfl)

theorem startReciprocal (r : ℕ) :
    localAt ((reciprocalOps r).a 0) ∧ localAt ((reciprocalOps r).b 0) := by
  unfold reciprocalOps
  split_ifs <;> constructor <;> intro _ _ _ <;> rfl

theorem Op.localStart (o : Op) (w g z : ℕ) : Parity.starts (Op.run w g o z 0) := by
  rw [Op.run,thenJob]
  split
  next =>
    cases o with
    | load k a => rw [Op.body];apply starts_write;cases a <;> intro _ _ _ <;> rfl
    | join k flag =>
      cases flag
      · rw [Op.body,flipInto,thenJob];split <;> apply starts_write <;> intro _ _ _ <;> rfl
      rw [Op.body]
      apply startInvoke <;> intro _ _ _ <;> rfl
    | inv k =>
      rw [Op.body,reciprocalInto,thenJob]
      split
      · apply starts_write;intro _ _ _;rfl
      rw [thenJob]
      split
      · rw [jobs];exact startInvoke _ _ (startReciprocal _).1 (startReciprocal _).2
      apply starts_write;intro _ _ _;rfl
  intro _ _ _ _;rfl

def columns (w : ℕ) (l : List Op) : Job :=
  fun z i => schedule w (i/w) l z (i%w)

theorem columnsBegin (w g z : ℕ) (l : List Op) : Parity.starts (schedule w g l z 0) := by
  rw [schedule,Test.Album.play,Test.stagesOf]
  cases l[z/Parity.charge w]? with
  | none => intro _ _ _ _;rfl
  | some o => exact Op.localStart o _ _ _

theorem onStripe {l : List Op}
    (p : Plays N x t (l.length*Parity.charge (RS.width d)) (columns (RS.width d) l))
    (h : RS.width d*g+RS.width d ≤ N) :
    Performs d g (window x (RS.width d*g)) t l := by
  intro r a i u k f
  have step := p r a (RS.width d*g+i) (by omega) k f
  rw [columns,Nat.mul_add_div (by omega),Nat.div_eq_of_lt u,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt u] at step
  cases i with
  | zero => rw [columnsBegin _ _ _ _ k] at step;exact step
  | succ i =>
    let b := RS.width d*g
    have eq : source (x (t+r)) (b+(i+1)) = source (window x b (t+r)) (i+1) := by
      funext o
      simp only [source,window,Nat.add_assoc,show b+(i+1)-1=b+i by omega,Nat.add_sub_cancel]
    rw [eq] at step
    exact step

end Gacs.Paper.Uniform.Live.Recover.Tree

