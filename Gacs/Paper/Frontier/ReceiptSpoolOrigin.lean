module

public import Gacs.Paper.Frontier.ReceiptSpoolChart

/-! §18.3–4. The observed release signal fixes the first admissible tag at a blank. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Spool
open Mark
set_option maxRecDepth 3200


open ClearLine
variable {q i : ℤ} {x : Lane} {r : ℤ → Mark} {p b : Token}

variable (h : Chart q x r) (on : inside q i)
include h on

theorem Chart.fill {n : ℤ} (hole : r i = hollow n) (sc : Scope q i p) (label : p.home = n)
    (fresh : i+1 < q → n=i → ∃ y, x (i+1) = some y ∧ y.home=i+1)
    (far : i+2 < 2*q) : West q i (r i) (r (i+1)) (ink p) := by
  have old := h.front on far
  rw [hole] at old ⊢
  have ifNew (short : i+1 < q) (own : n=i) :
      ∃ y, r (i+1) = ink y ∧ y.home=i+1 := by
    obtain ⟨y,seen,target⟩ := fresh short own
    exact ⟨y,h.letter ⟨by have := on.1; omega,by omega⟩ seen,target⟩
  cases m : r (i+1) with
  | hollow t =>
    rw [m] at old
    have eq := old.resolve_right (by
      rintro ⟨short,own,_⟩
      obtain ⟨y,z,_⟩ := ifNew short own
      rw [m] at z; contradiction)
    exact ⟨sc,label.trans eq,.inr ⟨p,rfl,label,.inl (congrArg hollow eq.symm)⟩⟩
  | ink y =>
    rw [m] at old
    have cases' : y.home = n+1 ∨ (q ≤ i+1 ∧ n=q-1 ∧ y.home+q=i+1) := by
      rcases old with ⟨short,left|⟨own,endAt⟩⟩|term
      · exact .inl left
      · obtain ⟨z,eq,offset⟩ := ifNew short own
        rw [m] at eq
        cases Mark.ink.inj eq
        have := on.1;omega
      exact .inr term
    refine ⟨sc,?_,.inr ⟨p,rfl,label,.inr ⟨y,rfl,?_⟩⟩⟩
    · exact .inr (by omega)
    omega

theorem Chart.release
    (empty : x i = none) (valid : i < q)
    (home : p.home = i) (trig : lamp q i x) :
    Writes q i r (ink p) := by
  have zero := on.1
  have sc : Scope q i p := by constructor <;> omega
  obtain ⟨n,hole⟩ := h.empty on empty
  have fresh (short : i+1 < q) : ∃ y, x (i+1) = some y ∧ y.home=i+1 :=
    trig.resolve_left (fun z => short.ne z.1)
  have eq : n=i := by
    by_cases short : i+1 < q
    · obtain ⟨y,seen,pos⟩ := fresh short
      have rel := h.front on (by omega)
      rw [hole,h.letter ⟨by omega,by omega⟩ seen] at rel
      simp only [fits] at rel
      omega
    have band := h.valid on
    rw [hole] at band
    simp only [good] at band
    omega
  subst n
  refine ⟨sc,?_,h.fill on hole sc home (fun s _ => fresh s)⟩
  intro start
  have rel := h.back on start
  have rear := h.valid (i:=i-1) ⟨by omega,by have := on.2;omega⟩
  rw [hole] at rel ⊢
  cases m : r (i-1) with
  | ink u =>
    rw [m] at rel rear
    have a : Scope q (i-1) u := rear
    have := a.passed
    simp only [fits] at rel
    omega
  | hollow t =>
    rw [m] at rel rear
    simp only [fits] at rel
    simp only [good] at rear
    have a : t=i-1 := by omega
    subst t
    refine ⟨by rw [sub_add_cancel]; exact sc,?_,.inr ⟨by simp, .inl ⟨p,rfl,.inr ⟨rfl,?_⟩⟩⟩⟩
    · simp only [fits];omega
    rw [sub_add_cancel]

end Spool

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime


