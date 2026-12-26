module

public import Gacs.Paper.Frontier.RecoverTerminal
public import Gacs.Paper.S20.Mail

/-! §§19–20. Compare the terminal and the mail reader without presupposing exact bits on erased sides. An unheard live neighbor still needs an independent contact argument. An arbitrary erased-side adjacency pin is harmless to the common work result. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ribbon
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Gacs.Paper.Uniform Live Live.Parity.Height Nineteen Twenty
open Fourteen
set_option maxRecDepth 3000

variable {s : Level} {r : ℕ} (room : Room s r)

theorem interpreted_clean (w : LetterRead.HeadWord s (Solo s)) :
    interpret s (Solo s) w (WidthZero.empty _) ∉
      (Upper.alphabet s.next (Upper.aux s (Solo s))).bad := by
  unfold interpret
  dsimp only
  generalize parsed s (Solo s) w = z
  split
  · split
    · exact fun g => (LetterRead.fallback s.next).property g.1
    · exact fun g => g.2 rfl
  rename_i h
  exact fun g => h g.1

/-- The reader gives the blank letter for each vacant word. -/
theorem interpreted_solid (w : LetterRead.HeadWord s (Solo s)) :
    (interpret s (Solo s) w (WidthZero.empty _)).2.1.kind = .vac →
      interpret s (Solo s) w (WidthZero.empty _) = Upper.vacancy _ _ := by
  unfold interpret
  dsimp only
  generalize parsed s (Solo s) w = z
  split
  · split
    · exact fun g => ((LetterRead.fallback s.next).property g).elim
    · exact fun _ => rfl
  rename_i h
  exact fun g => (h g).elim

abbrev Ink := ℕ → ℕ → Bool

def physical (center : Ink) (side : Bool → Ink) (adj : Bool → Bool) :
    Ten.Input (Upper.Raw s (Solo s)) :=
  ⟨readBand room Slot.util center,fun j => readBand room (Slot.retrieved j) (side j),adj⟩

theorem physical_clean (center : Ink) (side : Bool → Ink) (adj : Bool → Bool) :
    Ten.clean (Upper.alphabet s.next (Upper.aux s (Solo s))) (physical room center side adj) :=
  ⟨interpreted_clean _,fun _ => interpreted_clean _⟩

theorem shifted {w : Ink} {l m : ℕ} {x : Ink}
    (h : wordAt (checks s) (degree s r) l w = wordAt (checks s) (degree s r) m x) :
    readBand room l w = readBand room m x := by
  have e : corrected room l w = corrected room m x := by
    funext i
    let z := cell (s:=s) (r:=r) (Fin.castLE room i)
    exact congrFun (congrFun (congrArg (RS.Wire.decode (n:=checks s) (t:=4)) h) z.1) z.2
  rw [readBand,readBand,e]

theorem off (ok : Scale s.plan r) {l : ℕ} {w : Ink}
    (h : wordAt (checks s) (degree s r) l w = fun _ _ => false) :
    ¬seenLetter (Upper.alphabet s.next (Upper.aux s (Solo s))) (readBand room l w) := by
  rw [shifted room (x:=fun _ _ => false) (m:=l) h]
  exact muted ok room l

section Mail
variable {p : Tower} {n : ℕ} (ok : Scale p.plan r) (space : Room (p.lev n) r)
  (receipt : Receipt (p.lev n) (p.floor n).S)
  (center : Block (p.floor n).S (p.lev n).Q) (side : Bool → Ink) (adj : Bool → Bool)

def intended := Twenty.answer (wires p n ok space).reader
    (letter (wires p n ok space).reader.tracks center) receipt

def panel := physical space (bands p n center) side adj

def handed (j : Bool) :=
  let code := wordAt (checks (p.lev n)) (degree (p.lev n) r)
  let u := code (Slot.retrieved j) (side j)
  (¬ Twenty.masked (L:=p.floor n) (receipt.letters j) ∧
    u = code Slot.util (bands p n (receipt.letters j).raw) ∧ adj j = (receipt.letters j).adj) ∨
  (u = (fun _ _ => false) ∧
    ¬ seenLetter (p.floor (n+1)).L ((intended ok space receipt center).side j))

theorem sameSides (h : ∀ j, handed ok space receipt center side adj j) (j : Bool) :
    ((panel space center side adj).side j = (intended ok space receipt center).side j ∧
        (panel space center side adj).adjacent j = (intended ok space receipt center).adjacent j) ∨
      (¬ seenLetter (p.floor (n+1)).L ((panel space center side adj).side j) ∧
        ¬ seenLetter (p.floor (n+1)).L ((intended ok space receipt center).side j)) := by
  rcases h j with ⟨showing,sent,asserted⟩|⟨silent,missing⟩
  · refine .inl ⟨?_,asserted⟩
    apply (shifted space sent).trans
    apply (installedReads ok space (receipt.letters j).raw).trans
    exact (ite_eq_right showing).symm
  · exact .inr ⟨off space ok silent,missing⟩

theorem samePorts (h : ∀ j, handed ok space receipt center side adj j) :
    Upper.sensed (p.lev n) (Solo (p.lev n)) (panel space center side adj) =
      Upper.sensed (p.lev n) (Solo (p.lev n)) (intended ok space receipt center) := by
  apply matchPorts (installedReads ok space center)
  intro j
  rcases h j with ⟨showing,sent,asserted⟩|⟨silent,missing⟩
  · refine .inl ⟨?_,asserted⟩
    apply (shifted space sent).trans
    apply (installedReads ok space (receipt.letters j).raw).trans
    exact (ite_eq_right showing).symm
  · exact .inr ⟨off space ok silent,missing⟩
end Mail

end
end Gacs.Paper.Frontier.Ribbon

