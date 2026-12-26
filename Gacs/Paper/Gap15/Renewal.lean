module

public import Gacs.Paper.Gap15.Reopen

/-! G, 15.12 and 15.16. A return to an unmarked offer requires a last clearance or unchanged debit. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x : ℤ} {a b₀ t : Time}

namespace Resident
variable (c : Resident p x a b₀)

/-- Follow the real updates back from an eligible grant. If
there was any interruption by non-exposure, recover its last
pair of observations and physical switch. Otherwise neither
the count nor an earlier unmarked flag was lost in this span. -/
theorem renewal (w : Span A.h x a t) (endAt : t ≤ b₀)
    (e : surfaceAt p x b₀) (f : (p.repair (A.h x b₀)).decaying = false)
    (near : b₀ < t+A.M.P.upper) (still : ∀ v ∈ Set.Icc t b₀, A.h x v = A.h x t)
    (c : Resident p x a b₀) :
    ((p.repair (A.h x a)).decaying = false ∧
      loadAt p ⟨x,b₀⟩ = loadAt p ⟨x,a⟩) ∨
    ∃ i z r, a < i ∧ r ≤ b₀ ∧ Reopen p x i z r := by
  have back (k : ℕ) (l : k ≤ w.n) (u : Time) (bound : u ≤ b₀)
      (time : w.t k ≤ u) (fresh : u < w.t k+A.M.P.upper)
      (same : ∀ v ∈ Set.Icc (w.t k) u, A.h x v = A.h x (w.t k))
      (seen : slowMark (p.input (Fields.nearby (A := A) x u)) (p.delay (A.h x u))) (clear : (p.repair (A.h x u)).decaying = false)
      (load : loadAt p ⟨x,b₀⟩ = loadAt p ⟨x,u⟩) :
      ((p.repair (A.h x a)).decaying = false ∧
        loadAt p ⟨x,b₀⟩ = loadAt p ⟨x,a⟩) ∨
      ∃ i z r, a < i ∧ r ≤ b₀ ∧ Reopen p x i z r := by
    induction k generalizing u with
    | zero =>
      have one := same _ ⟨time,le_rfl⟩
      rw [w.first] at one
      exact Or.inl ⟨by rwa [one] at clear,load.trans (congrArg (fun v => (p.repair v).healing.val) one)⟩
    | succ k ih =>
      have lo := (w.member k (by omega)).1
      have h := w.consecutive k l
      obtain ⟨i,lo₀,hi,lag,held,act,_,write⟩ :=
        c.step lo (w.seen k (by omega)) h (time.trans bound)
      have final := same u ⟨time,le_rfl⟩
      rw [final] at clear
      let z := p.input (Fields.nearby (A := A) x i)
      have free : (repairControl z (p.delay (A.h x i))).2.1 = false := by
        unfold z
        rw [write]; exact clear
      by_cases ep : slowMark z (p.delay (A.h x i))
      · have slow := dim_mark z (p.delay (A.h x i)) ep
        have prior : z.center.decaying = false := by
          by_contra! g
          have h₀ := slow.2.1.mpr (Or.inl (Bool.eq_true_of_not_eq_false g))
          rw [free] at h₀; contradiction
        have val : loadAt p ⟨x,u⟩ = loadAt p ⟨x,i⟩ := by
          have r := slow.1
          unfold z at r
          rw [write] at r
          change (p.repair (A.h x u)).healing.val = _
          rw [final]; exact congrArg Fin.val r
        exact ih (by omega) i (hi.le.trans (time.trans bound)) lo₀.le
          (hi.trans_le (Fourteen.upper c.ground.tests h (c.ground.letters _
            (show (A.F (A.h x (w.t k))).kind.live from
              (show (atCell A ⟨x,w.t k⟩).kind.live by rw [c.live _ ⟨lo,h.1.le.trans (time.trans bound)⟩]; trivial))).1
            (arm_self A.M (c.check _ ⟨lo.trans_lt h.1,time.trans bound⟩ h.2.1))
            c.ground.regular.right))
          (fun _ hv => throughout c.ground.regular.right h hv.1 (hv.2.trans_lt hi))
          ep prior (load.trans val)
      have noHigh : ¬Fourteen.higher z := by
        intro h₀
        rw [fast_mark _ _ (fun k => ep (.inl k)) (by_contra fun k => ep (.inr ⟨h₀,k⟩))] at free
        contradiction
      have zero : loadAt p ⟨x,w.t (k+1)⟩ = 0 := by
        have z₀ := clear_mark z (p.delay (A.h x i)) (fun k => ep (.inl k)) noHigh
        unfold z at z₀
        rw [write] at z₀
        exact congrArg (fun k => k.1.val) z₀
      exact Or.inr ⟨i,w.t (k+1),u,lo.trans_lt lo₀,bound,
        hi,time,lag,fresh,w.seen _ l,held,same,act,fun k => ep (.inl k),noHigh,clear,zero,seen⟩
  exact back w.n le_rfl b₀ le_rfl (by rwa [w.last]) (by rwa [w.last]) (by rwa [w.last]) (.inl e) f rfl

end Resident

end
end Gacs.Paper.Gap15
