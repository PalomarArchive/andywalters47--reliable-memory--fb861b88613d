module

public import Gacs.Paper.Frontier.WorkBandRead
public import Gacs.Paper.Frontier.WorkBandLag

/-! §§8.11, 19.5 → §20.2. Read a strip from actual lower letters.
Only an active interior call needs to expose both old adjacent letters.
The endpoints never need an external port. The time between a call's
read and its publication is unrestricted while the centre is unchanged. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

variable {width : ℕ} {rows : Rows ℤ (P.floor n).S} {t a b : ℕ} {x : ℤ}
open Uniform.PendingRead

def view (P : Tower) (n : ℕ) (rows : Rows ℤ (P.floor n).S) : Rows ℤ Surface :=
  fun k i => scan P n (rows k i)

def matchesAt (P : Tower) (n : ℕ) (rows : Rows ℤ (P.floor n).S)
    (q : Ten.Input (P.floor n).S) (x : ℤ) (a : ℕ) :=
  visible P n q ∧ q.side false = rows a (x-1) ∧ q.side true = rows a (x+1)

/-- The caller must exhibit a real lower transition from its one input.
For a moving interior cell, the two source positions refer to a common
observation. That observation may be earlier than the commit. -/
structure Call (P : Tower) (n : ℕ) (rows : Rows ℤ (P.floor n).S)
    (width t : ℕ) (x : ℤ) (a : ℕ) : Prop where
  read : a ≤ t
  held : ∀ j, a ≤ j → j ≤ t → rows j x = rows a x
  occupied : (P.cell n (rows (t+1) x)).2.kind.live
  reset : (command P n (rows a x)).reset = false
  switched : ∃ q, q.center = rows a x ∧ Ten.produced (P.floor n).L (P.floor n).Tr q (rows (t+1) x) ∧
    (Uniform.inner width x → (command P n (rows a x)).march = true → matchesAt P n rows q x a)

def published (P : Tower) (n : ℕ) (rows : Rows ℤ (P.floor n).S) (width : ℕ) :=
  ∀ t x, Uniform.closed width x →
    rows (t+1) x = rows t x ∨ ∃ a, Call P n rows width t x a

def visits (P : Tower) (n : ℕ) (rows : Rows ℤ (P.floor n).S) (width a b : ℕ) :=
  ∀ x, Uniform.inner width x → ∃ t u, a ≤ u ∧ t < b ∧
    Call P n rows width t x u ∧ (command P n (rows u x)).march = true

def walls (P : Tower) (n : ℕ) (rows : Rows ℤ (P.floor n).S) (width : ℕ) :=
  ∀ x, Uniform.closed width x → ¬Uniform.inner width x →
    view P n rows 0 x = Nine.wall _

variable (sameRule : P.program.rules = (machine v).rules Template.calls)
include sameRule

theorem Call.result (c : Call P n rows width t x a) :
    view P n rows (t+1) x = view P n rows t x ∨
      ∃ l r, (command P n (rows a x)).march = true ∧
      (Uniform.inner width x → l = view P n rows a (x-1) ∧ r = view P n rows a (x+1)) ∧
      view P n rows (t+1) x = Nine.marching Uniform.device (l,view P n rows a x,r) := by
  obtain ⟨q,h,g,o⟩ := c.switched
  have rule := actual sameRule g c.occupied
  have off : (command P n q.center).reset = false := h.symm ▸ c.reset
  obtain ⟨l,r,j,k⟩ := rule off
  rw [h] at k
  by_cases active : (command P n (rows a x)).march = true
  · rw [ite_eq_left active] at k
    refine .inr ⟨l,r,active,?_,k⟩
    intro y
    obtain ⟨w,m,d⟩ := o y active
    have f := j w
    rw [m,d] at f
    exact f
  rw [ite_eq_right active,← c.held t c.read le_rfl] at k
  exact .inl k

theorem Call.sample (c : Call P n rows width t x a)
    (interior : Uniform.inner width x)
    (on : (command P n (rows a x)).march = true) :
    sampled Uniform.device (view P n rows) t x a := by
  refine ⟨c.read,fun j l u => congrArg (scan P n) (c.held j l u),?_⟩
  obtain ⟨q,h,g,o⟩ := c.switched
  have rule := actual sameRule g c.occupied
  obtain ⟨l,r,j,k⟩ := rule (by rw [h];exact c.reset)
  obtain ⟨w,m,d⟩ := o interior on
  obtain ⟨le,re⟩ := j w
  rw [h,ite_eq_left on,le,re,m,d] at k
  exact k

variable (edges : walls P n rows width) (history : published P n rows width)
include edges history

theorem fixed (c : Uniform.closed width x) (e : ¬ Uniform.inner width x)
    (k : ℕ) : view P n rows k x = Nine.wall _ := by
  induction k with
  | zero => exact edges _ c e
  | succ k ih =>
    rcases history k x c with h|⟨a,w⟩
    · exact (congrArg (scan P n) h).trans ih
    rcases Call.result sameRule w with same|⟨l,r,_,_,h⟩
    · exact same.trans ih
    have old : view P n rows a x = Nine.wall _ :=
      (congrArg (scan P n) (w.held k w.read le_rfl)).symm.trans ih
    rw [h,old]
    exact (Nine.computer Uniform.device).standard.delimiter _ _ _ (fun _ => rfl)

theorem delayed (k : ℕ) (x : ℤ) (c : Uniform.closed width x) :
    view P n rows (k+1) x = view P n rows k x ∨
      (Uniform.inner width x ∧ ∃ a, sampled Uniform.device (view P n rows) k x a) := by
  by_cases h : Uniform.inner width x
  · rcases history k x c with stay|⟨a,w⟩
    · exact .inl (congrArg (scan P n) stay)
    rcases Call.result sameRule w with same|⟨_,_,on,_⟩
    · exact .inl same
    exact .inr ⟨h,a,Call.sample sameRule w h on⟩
  exact .inl ((fixed sameRule edges history c h _).trans (fixed sameRule edges history c h _).symm)

theorem immediate (k : ℕ) (x : ℤ) (c : Uniform.closed width x) :
    now Uniform.device (view P n rows) k x :=
  normalize (delayed sameRule edges history) k x c

theorem paid (calls : visits P n rows width a b) :
    Uniform.serves Uniform.device width (view P n rows) a b := by
  refine Uniform.PendingRead.service (delayed sameRule edges history) ?_
  intro x inner
  obtain ⟨k,u,l,h,c,on⟩ := calls x inner
  exact ⟨k,u,l,h,Call.sample sameRule c inner on⟩

end
end Gacs.Paper.Frontier.WorkBand
