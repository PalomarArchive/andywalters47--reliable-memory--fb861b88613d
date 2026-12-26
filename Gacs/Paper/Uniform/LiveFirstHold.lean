module

public import Gacs.Paper.Uniform.LiveEntryWord

/-! G, I, J → F. Across the complete line the old data, not
assumed tape responses, determine the actual successor control
and utility at the local first Process calls. The times in the
vector are explicit. Subsequent overlay and Finish are separate. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
variable {s : Level} {p : Plan} {m : ℕ} {v : Literal p m} {d : Seed s}
    {x i : ℤ} {y : Wave.Triple s} {t : ℕ}

variable {root : Turn.seat s.next x = 0} {r : Fin 3}


def Held (v : Literal p m) (d : Seed s) (u : UpperRow s) :=
  ∀ x, Turn.seat s.next x = 0 →
    (fun j : Fin ((task (triple u x)).trailer+1) =>
      (d.memo v x (entry s.next j.val) j.val).narrow 8) =
      Desk.narrow (s:=s.next) (a:=slots Access.fixed s.next)
        (false,Table.output (machine v) (task (triple u x)))

theorem holds (codec : p.codec = wires) (mode : p.mode = .guarded)
    (fund : ∀ y : Wave.Triple s, Funded v (task y))
    {u : UpperRow s} {paint : Bool} (ok : honest u paint) (coins : ℕ → ℤ → Bool) (wide : Extra s) :
    Held v (seed u paint coins wide) u := by
  have g := allRead v u paint coins wide codec mode fund ok
  have h : Colonies v (seed u paint coins wide) := fun k b => ⟨triple u k,g k b⟩
  exact fun k b => wholeHeader h codec mode (g k b)

theorem firstHold (setup : ℕ) (c : ℝ) (hc : 1 < c)
    (K : ℕ) (positive : 2^19 ≤ K) (cutoff : ℕ) :
    ∃ g : Eleven.Layout, Lift21.Margins c g ∧ g.K = K ∧ g.h = 129 ∧ cutoff ≤ g.R ∧
      ∀ n (u : UpperRow ⟨g,n⟩), ∀ paint, honest u paint →
        ∀ coins wide, Operates (literal setup 128) u paint coins wide ∧
          Held (literal setup 128) (seed u paint coins wide) u := by
  obtain ⟨g,a,b,h,l,w⟩ := sized setup c hc K positive cutoff
  refine ⟨g,a,b,h,l,?_⟩
  intro n u paint ok coins wide
  exact ⟨operates (literal setup 128) u paint coins wide rfl rfl (w n) ok,
    holds rfl rfl (w n) ok coins wide⟩


end
end Gacs.Paper.Uniform.Live.Systematic
