module

public import Lantern23.Sheltered

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Live.Desk Live.Parity Template
open scoped Classical Control Template.Eval
open Stage Gap15 Seventeen.Locus Stage.Pending WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Shelter.Duet
noncomputable section
set_option maxRecDepth 4600
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {e : j.New}
  {init : j.startBirth} {r : Row j e} {h t V : Time} {i : ℕ} {k : Fin 3}
  {p : Slot r init} {q : Duet.Any.Record p.p k}
open HighSea.ReadEnd
namespace Relay
open Control.Lantern
open Control (Follows fieldPort growPhase)
variable {x : Option Bool} {y m n : Bool} {I : ℕ → Prop}
def castBit (x : Option Bool) (z : Control.Decision) : Bool :=
  match x with
  | none => z.color
  | some b => !z.doomed && z.growing b

def Written (j : MachineStage g) : Prop :=
  ∀ (l : Ten.Input (Control.S j.s)) d, Follows l d →
    l.center.2.kind = .member → d.kind = .member →
    l.center.2.core.val.age.val < j.s.U-1 →
    d.growDepth = lane l ∧
    ∀ x, display x d = if l.center.2.core.val.age.val = j.s.process
      then castBit x l.center.2.result else
      if x.isSome then !Control.keepDoom l && physical l x else physical l x

def carrier (x : Option Bool) (y m n : Bool) (d : Control.D j.s) := copy x d m n = y

def shield (x : Option Bool) (y m : Bool) (d : Control.D j.s) :=
  carrier (j:=j) x y m false d ∧ carrier (j:=j) x y m true d ∧ display x d = y

def Allowed (x : Option Bool) (y : Bool) := x = none ∨ y = false

def patch (s : Level) (m : Bool) (i : ℕ) :=
  centerAt s m false ≤ i ∧ i ≤ centerAt s m true

def Covers (s : Level) (I : ℕ → Prop) (m n : Bool) :=
  ∀ i, I i → ∀ b k, next i k b → toward i (centerAt s m n) b → I k

theorem digit (x : Option Bool) (z : Control.Decision) :
    decide ((((count (numeral z)).val - 1) / weight x) % 2 = 1) = castBit x z := by
  unfold numeral castBit
  cases x with
  | none =>
    simp only
    cases (!z.doomed && z.growing false) <;> cases (!z.doomed && z.growing true) <;>
      cases z.color <;> rfl
  | some b =>
    cases b <;> simp only <;>
      cases (!z.doomed && z.growing false) <;> cases (!z.doomed && z.growing true) <;>
      cases z.color <;> rfl

variable {z : Control.Decision} (wire : Written j)
include wire
theorem relay (v : castBit x z = y) (reach : Covers j.s I m n) :
    Persist j I (carrier (j:=j) x y m n) z := by
  intro i hi l d act was now addr post pre same old peer
  have w := (wire l d act was now pre).1
  unfold carrier Control.Lantern.copy
  rw [w]
  have eq : (Control.cells l).center.age.val = l.center.2.core.val.age.val := rfl
  have safe : ¬Control.atCut l := pre.ne
  simp only [Control.Lantern.lane,was,ite_true,Control.decision,eq,safe,not_false_eq_true,and_true]
  split
  · rw [same,digit];exact v
  · rename_i neu
    split
    · rename_i active
      split
      · rename_i left
        have move : toward i (centerAt j.s m n) false := by
          have := left.2
          change centerAt j.s m n < i
          omega
        have pos : 0 < i := by change centerAt j.s m n < i at move;omega
        have edge : next i (i-1) false := show i-1+1=i by omega
        exact peer active false _ edge (reach i hi false _ edge move) left.1
      split
      · rename_i right
        have move : toward i (centerAt j.s m n) true := by
          have := right.2
          change i < centerAt j.s m n
          omega
        exact peer active true (i+1) rfl (reach i hi true _ rfl move) right.1
      exact old neu
    exact old neu

theorem laneMoves (x : Option Bool) (y m n : Bool) :
    Rule j (carrier (j:=j) x y m n) (fun _ => True) (centerAt j.s m n) := by
  intro i inQ l d input _ b towardK port yes
  have eq : (Control.cells l).center.age.val = l.center.2.core.val.age.val := rfl
  have w := (wire l d input.follows input.was input.now input.pre).1
  have ne : ¬Control.decision l := fun h => by have := h.1; have := input.post;omega
  have phase : growPhase j.s (Control.cells l).center.age.val := by
    rw [eq]
    have := input.post
    have := input.pre
    unfold growPhase Control.steady delta; omega
  unfold carrier Control.Lantern.copy
  rw [w]
  simp only [Control.Lantern.lane, input.was,ite_true,ne,ite_false,phase]
  have adr := input.addr
  cases b
  · change centerAt j.s m n < i at towardK
    have L : fromLeft l m n := ⟨port,by omega⟩
    rw [ite_eq_left L]
    exact yes
  change i < centerAt j.s m n at towardK
  have L : ¬fromLeft l m n := fun h => by have := h.2; omega
  have R : fromRight l m n := ⟨port,by omega⟩
  rw [ite_eq_right L,ite_eq_left R]
  exact yes
#print axioms relay
#print axioms laneMoves

omit wire in
theorem two {d : Control.D j.s} {b : Bool}
    (A : carrier (j:=j) x y m false d) (B : carrier (j:=j) x y m true d)
    (pay : Control.Lantern.majority (fun m n => Control.Lantern.copy x d m n = b)) : b = y := by
  cases m
  · rcases pay with ⟨l,_⟩|⟨_,_,l|l⟩
    · exact l.symm.trans A
    · exact l.symm.trans A
    exact l.symm.trans B
  rcases pay with ⟨_,_,l|l⟩|⟨l,_⟩
  · exact l.symm.trans A
  · exact l.symm.trans B
  exact l.symm.trans A

omit wire in
theorem mask {l : Ten.Input (Control.S j.s)} {d : Control.D j.s}
    (allow : Allowed x y)
    (f : display x d = if l.center.2.core.val.age.val = j.s.process
      then castBit x l.center.2.result else
      if x.isSome then !Control.keepDoom l && physical l x else physical l x)
    (hot : l.center.2.core.val.age.val ≠ j.s.process) (read : physical l x = y) :
    display x d = y := by
  rw [f,ite_eq_right hot,read]
  rcases allow with rfl|rfl
  · rfl
  split <;> simp

theorem protectedPatch (v : castBit x z = y) (allowed : Allowed x y)
    (reach : ∀ n, Covers j.s I m n) :
    Persist j I (shield (j:=j) x y m) z := by
  intro i hi l d act was now addr post pre same old peer
  have carry (n : Bool) := relay wire v (reach n) i hi l d act was now addr post pre same
  refine ⟨carry false (fun ne => (old ne).1) (fun ph b k arrow inside port =>
    (peer ph b k arrow inside port).1),carry true (fun ne => (old ne).2.1)
    (fun ph b k arrow inside port => (peer ph b k arrow inside port).2.1),?_⟩
  have f := (wire l d act was now pre).2 x
  by_cases fresh : l.center.2.core.val.age.val = j.s.process
  · rw [f,ite_eq_left fresh,same,v]
  apply mask (l:=l) allowed f fresh
  obtain ⟨A,B,C⟩ := old fresh
  unfold Control.Lantern.physical
  split
  · split
    · rename_i left; exact two A B left.2
    split
    · rename_i right; exact two A B right.2
    exact C
  exact C

theorem physicalMove (allow : Allowed x y) (m n : Bool) (k : ℕ) :
    Rule j (fun d => display x d = y)
      (fun d => carrier (j:=j) x y m false d ∧ carrier (j:=j) x y m true d ∧
         carrier (j:=j) x y (!m) n d) k := by
  intro i on l d input test b _ port arriving
  have eq : (Control.cells l).center.age.val = l.center.2.core.val.age.val := rfl
  have phase : growPhase j.s (Control.cells l).center.age.val := by
    rw [eq]
    have := input.post
    have := input.pre
    unfold growPhase Control.steady delta; omega
  apply mask (l:=l) allow ((wire l d input.follows input.was input.now input.pre).2 x)
    (by have := input.post;omega)
  obtain ⟨A,B,third⟩ := test
  rw [Control.Lantern.physical,ite_eq_left phase]
  split
  · rename_i left;exact two A B left.2
  rename_i notLeft
  split
  · rename_i right;exact two A B right.2
  rename_i notRight
  have hit : admits l x b := by
    refine ⟨port,?_⟩
    rw [arriving]
    cases m <;> cases n
    · exact .inl ⟨A,B,.inl third⟩
    · exact .inl ⟨A,B,.inr third⟩
    · exact .inr ⟨A,B,.inl third⟩
    exact .inr ⟨A,B,.inr third⟩
  cases b
  · exact False.elim (notLeft hit)
  exact False.elim (notRight hit)
#print axioms protectedPatch
#print axioms physicalMove

end Relay
end
end Gacs.Paper.Frontier.Cradle.Glass.Soundings.Cove
