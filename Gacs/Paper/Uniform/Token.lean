module

public import Gacs.Paper.Uniform.Scan
public import Gacs.Paper.Uniform.Strip

/-! I → Nine.computes. A serial visit to a site during one of the
§9.2 passes costs one cellular update of the entire strip. The moving
state is copied into exactly the receiving neighbor, or reverses at
either wall. Only the scanner's current site can commit an answer. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Scan
open Nine
variable {σ γ : Type} (g : Scan σ γ)

/-- Scalar output and local scratch. The input always comes from
the initialized program and three arguments. -/
structure Page (γ : Type) where
  out : ℤ → Letter
  work : ℤ → γ

structure Cursor (σ : Type) where
  pos : ℤ
  dir : Bool
  reg : σ

def sourceAt (p : Bits) (x : ℤ) := (Nine.letters p)[(x-1).toNat]?.getD .star

theorem source_ne (p : Bits) (x : ℤ) : sourceAt p x ≠ .delimiter := by
  unfold sourceAt Nine.letters
  rw [List.getElem?_map]
  cases p[(x-1).toNat]? with
  | none => decide
  | some b => cases b <;> decide

def destination (d : Bool) (x : ℤ) := if d then x-1 else x+1

def stamp (r : Cursor σ) (x : ℤ) :=
  if x = r.pos then some (r.dir,r.reg) else none

variable (p : Bits) (s : ℕ) (a : Page γ) (r : Cursor σ)

def draw (x : ℤ) : g.Work :=
  if 0 < x ∧ x < s then g.encode (sourceAt p x) (a.out x) (a.work x) (stamp r x)
  else wall _

def act := g.visit r.dir r.reg (sourceAt p r.pos) (a.work r.pos)

def shift : Cursor σ :=
  if 0 < destination r.dir r.pos ∧ destination r.dir r.pos < s
  then ⟨destination r.dir r.pos,r.dir,(g.act p a r).next⟩
  else ⟨r.pos,!r.dir,g.turn r.dir (g.act p a r).next⟩

def applyTo : Page γ :=
  ⟨Function.update a.out r.pos (keep (a.out r.pos) (g.act p a r).answer),
   Function.update a.work r.pos (g.act p a r).work⟩

theorem arrives (x : ℤ) : g.draw p s a r x 0 = .delimiter ↔ ¬inner s x := by
  unfold draw inner
  split
  · simp [source_ne, *]
  · exact iff_of_true rfl (by assumption)

/-- At an ordinary cell the bootstrap and wall guards are off. -/
theorem active {x : ℤ} (i : inner s x) :
    nextRow g.localRule (g.draw p s a r) x =
      g.update (g.draw p s a r (x-1)) (g.draw p s a r x) (g.draw p s a r (x+1)) := by
  change 0 < x ∧ x < s at i
  simp only [nextRow,triple,localRule,draw,ite_eq_left i,
    input_encode,source_ne,mark_encode,reduceCtorEq,or_self,ite_false]

theorem interior_at {x : ℤ} (i : inner s x) : g.draw p s a r x =
    g.encode (sourceAt p x) (a.out x) (a.work x) (stamp r x) :=
  ite_eq_left i

/-- The single signal carries exactly the updated finite state. -/
theorem sends (q : inner s r.pos) (x : ℤ) (d : Bool) :
    g.signal (g.draw p s a r x) d =
      if x = r.pos ∧ r.dir = d then some (r.dir,(g.act p a r).next) else none := by
  by_cases e : x = r.pos
  · subst x
    simp [signal,draw,show 0 < r.pos ∧ r.pos < s from q,source_ne,stamp,act]
  by_cases i : 0 < x ∧ x < s
  · simp [signal,draw,i,stamp,e,source_ne]
  · simp [signal,draw,i,wall,e]

theorem origin (q : inner s r.pos) :
    nextRow g.localRule (g.draw p s a r) r.pos =
    g.draw p s (g.applyTo p a r) (g.shift p s a r) r.pos := by
  rw [g.active p s a r q]
  have e : (if r.dir then g.draw p s a r (r.pos-1) else g.draw p s a r (r.pos+1)) 0 =
      .delimiter ↔ ¬inner s (destination r.dir r.pos) := by
    cases h : r.dir <;> simp only [Bool.false_eq_true,ite_false,ite_true,destination,
      arrives]
  have m := g.interior_at p s a r q
  have n := g.interior_at p s (g.applyTo p a r) (g.shift p s a r) q
  rw [n]
  simp only [update,m,data_encode,stamp,ite_true,input_encode,output_encode]
  simp only [e,inner,applyTo,Function.update_self,shift,act]
  have u : r.pos ≠ destination r.dir r.pos := by unfold destination; split <;> omega
  by_cases h : 0 < destination r.dir r.pos ∧ destination r.dir r.pos < s
  · simp [h,u]
  simp [h]

theorem recipient (q : inner s r.pos) {x : ℤ} (i : inner s x) (e : x ≠ r.pos) :
    nextRow g.localRule (g.draw p s a r) x =
    g.draw p s (g.applyTo p a r) (g.shift p s a r) x := by
  rw [g.active p s a r i]
  rw [g.interior_at p s (g.applyTo p a r) (g.shift p s a r) i]
  simp only [update,g.interior_at p s a r i,data_encode,stamp,ite_eq_right e,
    input_encode,output_encode]
  rw [g.sends p s a r q,g.sends p s a r q]
  simp only [applyTo,Function.update_of_ne e,shift]
  unfold inner at i
  rcases Bool.eq_false_or_eq_true r.dir with h|h <;>
    simp [h,destination] <;> split_ifs <;> try rfl
  all_goals first | omega | (dsimp only at *; omega)

/-- The physical local transition represents one serial visit,
on the actual scalar tape and on the entire surrounding line. -/
theorem physical (q : inner s r.pos) :
    nextRow g.localRule (g.draw p s a r) =
    g.draw p s (g.applyTo p a r) (g.shift p s a r) := by
  funext x
  by_cases i : inner s x
  · by_cases e : x = r.pos
    · subst x
      exact g.origin p s a r q
    exact g.recipient p s a r q i e
  have o : ¬(0 < x ∧ x < s) := i
  simp only [nextRow,triple,draw,ite_eq_right o]
  exact g.lawful.delimiter _ _ _ (fun _ => rfl)

end Gacs.Paper.Uniform.Scan
