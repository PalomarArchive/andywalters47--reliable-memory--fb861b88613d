module

public import Gacs.Paper.Uniform.LiveYieldSide

/-! §19.5 → §19.7. Every physical write to the addressed
vote is in the post-computation interval. At least one write
occurs before the last column enters Process. -/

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


def marked (p : Plan) (s : Level) (i : ℤ) (t : ℕ) (r : Fin 3) :=
  hits r ((⟨s,i,p.setup⟩ : Visit).compute (clock s (Wave.count s i t)))


private theorem rejoin (a e r w u n : ℕ) (le : e ≤ a) (hr : (a-e)/w = r)
    (below : 3*u+2 ≤ (a-e)%w) (size : (a-e)%w < 3*u+2+n) :
    ∃ k, a = e + r*w + 3*u + 2 + k ∧ k < n := by
  let x := (a-e)%w
  have h : x + r*w = a-e := by
    rw [Nat.mul_comm, ← hr]
    exact Nat.mod_add_div _ _
  exact ⟨x-(3*u+2),by omega,by omega⟩

private theorem smaller {n q u k : ℕ} (b : 2+2*n+2*q ≤ u) (h : k < n) : 2+k+q ≤ u := by omega

theorem onPaid (fund : Funded v (task y)) (a : Wave.inside s.next i)
    (fromCompute : s.next.compute ≤ Wave.count s.next i t)
    (h : marked p s.next i t r) :
    paidAt s.next r ≤ t ∧ t < nextRound s.next r := by
  obtain ⟨hr,h₀,h₁,_⟩ := onlyResult ⟨s.next,i,p.setup⟩ r (clock s.next (Wave.count s.next i t)) h
  obtain ⟨k,g,b⟩ := rejoin (Wave.count s.next i t) s.next.compute r.val
    (Eval.span s.next) (Eval.unit s.next) ((p.setup+42)*s.next.Q) fromCompute hr h₀ h₁
  exact during s.next r i k t a g (smaller fund.quarter.2 b)
def writesAt (s : Level) (i : ℤ) (r : Fin 3) := date s i (due s r 0)

theorem atFirst (fund : Funded v (task y)) (i : ℤ) (r : Fin 3) :
    marked p s.next i (writesAt s.next i r) r ∧
    s.next.compute ≤ Wave.count s.next i (writesAt s.next i r) ∧
    writesAt s.next i r < entry s.next i - 1 := by
  let b := s.next
  let j : Visit := ⟨b,i,p.setup⟩
  have size : 2+2*j.code+2*b.Q ≤ Eval.unit b := fund.quarter.2
  have q := (stages b).1
  have time : 2+0+b.Q ≤ Eval.unit b := by omega
  have n : 0 < (p.setup+42)*b.Q := Nat.mul_pos (by omega) (by omega)
  refine ⟨?_,?_,?_⟩
  · let head : Face := ⟨i,due b r 0,true,true,false,false,false⟩
    have lt : head.age < b.process := by
      have l := (room b r).1
      have m : 4*Eval.unit b ≤ Eval.span b := by unfold Eval.unit; omega
      change due b r 0 < _;unfold Wave.due;omega
    have h := Wave.issued b r 0 i 0 p.setup 0 head rfl rfl time n
    rw [Visit.issue,ite_eq_right (fun k => lt.not_ge k.1),ite_eq_left (show head.member = true by rfl)] at h
    unfold marked writesAt; rw [date_count]; exact ⟨_,h,rfl⟩
  · unfold writesAt;rw [date_count];unfold Wave.due Wave.origin;omega
  · have l := (room b r).1
    have m : 4*Eval.unit b ≤ Eval.span b := by unfold Eval.unit; omega
    rw [entry_date];change writesAt b i r < date b i b.process - 1
    unfold writesAt date Wave.due;omega


end
end Gacs.Paper.Uniform.Live.Systematic
