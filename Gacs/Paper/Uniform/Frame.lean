module

public import Gacs.Paper.Uniform.Bank

/-! I → §9.2. Use disjoint portions of the fixed interpreter's
work track for the current operand and saved data. Only one
sweep is active. Branches are taken at a wall by the carry. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Flow

open Nine
variable {α β γ : Type} {m n k : ℕ} {p : Bits} {u v w : ℕ → α} {flag b : Bool}

/-- A pass applying a finite combinational map to every column. -/
def changeAll (f : α → α) (b : Bool) : Flow α :=
  single ⟨false,b,fun c _ x => ⟨c,f x,.star⟩⟩

theorem changeAll_runs (f : α → α) (b : Bool) :
    (changeAll f b).runs m p u 1 (f ∘ u) b :=
  atom ⟨fun _ => b,rfl,rfl,fun _ _ => rfl⟩

/-- Run f on the exposed part, leaving the other part fixed
at its physical position. -/
def saved (f : Flow α) (pack : α → β → γ) (one : γ → α) (other : γ → β) : Flow γ where
  Pc := f.Pc
  small := f.small
  start := f.start
  op q := ⟨(f.op q).back,(f.op q).start,fun c l x =>
    let t := (f.op q).read c l (one x)
    ⟨t.next,pack t.work (other x),t.answer⟩⟩
  edge := f.edge

variable {f g h : Flow α}

theorem Path.saved {a z : End f} (r : f.Path m p a u n z v)
    (pack : α → β → γ) (one : γ → α) (other : γ → β)
    (l : ∀ x y, one (pack x y) = x) (s : ∀ x y, other (pack x y) = y)
    (keep : ℕ → β) :
    (f.saved pack one other).Path m p a (fun i => pack (u i) (keep i))
      n z (fun i => pack (v i) (keep i)) := by
  induction r with
  | stay => exact .stay _ _
  | @step q a b c x n z t _ ih =>
    obtain ⟨c',i,j,o⟩ := t
    refine Path.step (f := f.saved pack one other) (q := q) (c := c) (b := fun i => pack (b i) (keep i)) ?_ ih
    refine ⟨c',i,j,fun k e => ?_⟩
    simp only [Flow.saved,l,s,o k e]

theorem runs.left (r : f.runs m p u n v b) (keep : ℕ → β) :
    (f.saved Prod.mk Prod.fst Prod.snd).runs m p
      (fun i => (u i,keep i)) n (fun i => (v i,keep i)) b :=
  Path.saved r _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) keep

theorem runs.right (r : f.runs m p u n v b) (keep : ℕ → β) :
    (f.saved (fun x y => (y,x)) Prod.snd Prod.fst).runs m p
      (fun i => (keep i,u i)) n (fun i => (keep i,v i)) b :=
  Path.saved r _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) keep

/-- Both alternative graphs are finite. The flag returned by
f selects exactly one entry and only that graph is charged. -/
def alternatives (g h : Flow α) : Flow α where
  Pc := g.Pc ⊕ h.Pc
  small := inferInstance
  start := .inl g.start
  op := Sum.elim g.op h.op
  edge := Sum.elim
    (fun a c => Sum.elim (fun j => .inl (.inl j)) Sum.inr (g.edge a c))
    (fun a c => Sum.elim (fun j => .inl (.inr j)) Sum.inr (h.edge a c))

def branch (f g h : Flow α) :=
  f.follow (g.alternatives h) (fun c => if c then .inl g.start else .inr h.start)

theorem runs.yes (r : f.runs m p u n v true) (t : g.runs m p v k w b) (h : Flow α) :
    (f.branch g h).runs m p u (n+k) w b := by
  have r' := Path.lift (g := f.branch g h) r Sum.inl
    (fun c => .inl (.inr (if c then .inl g.start else .inr h.start)))
    (fun _ => rfl) (fun _ _ => rfl)
  have t' := Path.lift (g := f.branch g h) t (fun x => .inr (.inl x))
    Sum.inr (fun _ => rfl) (by
      intro x c
      change Sum.elim _ _ (Sum.elim _ _ (g.edge x c)) = _
      cases g.edge x c <;> rfl)
  exact r'.chain t'

theorem runs.no (r : f.runs m p u n v false) (t : h.runs m p v k w b) (g : Flow α) :
    (f.branch g h).runs m p u (n+k) w b := by
  have r' := Path.lift (g := f.branch g h) r Sum.inl
    (fun c => .inl (.inr (if c then .inl g.start else .inr h.start)))
    (fun _ => rfl) (fun _ _ => rfl)
  have t' := Path.lift (g := f.branch g h) t (fun x => .inr (.inr x))
    Sum.inr (fun _ => rfl) (by
      intro x c
      change Sum.elim _ _ (Sum.elim _ _ (h.edge x c)) = _
      cases h.edge x c <;> rfl)
  exact r'.chain t'

/-- Move data to the next operand's slots without erasing the flag. -/
def arrange (f : Flow α) (d : α → α) := f.branch (changeAll d true) (changeAll d false)

theorem runs.arrange (r : f.runs m p u n v flag) (d : α → α) :
    (f.arrange d).runs m p u (n+1) (d ∘ v) flag := by
  cases flag
  · exact r.no (changeAll_runs d false) _
  exact r.yes (changeAll_runs d true) _

end Gacs.Paper.Uniform.Flow
