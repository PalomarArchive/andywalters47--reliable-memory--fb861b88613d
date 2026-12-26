module

public import Gacs.Paper.Uniform.LiveTransmit

/-! I → F. Multiplex over a fixed bank. All literal
candidates, comparisons and additions are charged. The
postfix chain needs no growth in the simultaneous stack. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Template
open scoped Classical
noncomputable section

namespace Form
variable {m d : ℕ} {a : Sample → ℕ}

def scan (u : Form m (d+1) a) (v : ℕ → Sample → ℕ)
    (entries : ∀ j, Form m (d+5) (v j)) :
    (n : ℕ) → Form m (d+8) (fun t => if a t < n then v (a t) t else 0)
  | 0 => (Form.const 0).change (by simp)
  | n+1 =>
    let h := u.eq (Form.const n)
    (Form.append (Form.choose h (entries n) (Form.const 0))
      (scan u v entries n)).change (by
        intro t _
        by_cases e : a t = n
        · simp [e]
        have f : a t < n + 1 ↔ a t < n := by omega
        simp [e,f])

end Form

def Flag.scan {m d : ℕ} {a : Sample → ℕ} (u : Form m (d+1) a) (v : ℕ → Sample → Bool)
    (entries : ∀ j, Flag m (d+5) (v j)) (n : ℕ)
    (empty : ∀ t j, n ≤ j → v j t = false) : Flag m (d+8) (fun t => v (a t) t) :=
  (u.scan (fun j t => (v j t).toNat) entries n).change (by
    intro t _
    split
    · rfl
    dsimp only
    rw [empty t (a t) (by omega)]
    rfl)

end
end Gacs.Paper.Uniform.Live
