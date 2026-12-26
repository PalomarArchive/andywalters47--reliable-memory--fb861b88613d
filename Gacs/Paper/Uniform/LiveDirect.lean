module

public import Gacs.Paper.Uniform.LiveOperands

/-! I → F. Between two ordinary drawers both widths are
one. In this case the §18.5 second-leg reservation is idle,
and the issued counter is exactly the first local time. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Flight
open Twelve Template
open scoped Classical
noncomputable section

theorem direct (s : Level) (a b i j n t : ℕ) :
    transferOne s a b i j n t = if t < 10*s.Q then
      some ⟨⟨lane a i,lane b j,n⟩,t⟩ else none := by
  let c : Copy := ⟨lane a i,lane b j,n⟩
  have short : c.direct = true := by simp [c,Copy.direct,lane,Place.w]
  change c.run s t = _
  simp only [Copy.run,Copy.route,short,↓reduceIte,decide_eq_true_eq]
  by_cases h : t < 10*s.Q
  · simp [h,Nat.mod_eq_of_lt h,show ¬20*s.Q ≤ t by omega,show ¬10*s.Q ≤ t by omega,c]
  simp [h,show 10*s.Q ≤ t by omega]

variable {m d : ℕ} {a b i j n t : Sample → ℕ}

def straight (p : Form m (d+5) a) (q : Form m (d+5) b)
    (x : Form m (d+5) i) (y : Form m (d+5) j) (z : Form m (d+5) n) (r : Form m (d+2) t) :
    Flight m (d+5) (fun u => transferOne u.s (a u) (b u) (i u) (j u) (n u) (t u)) :=
  let live := Test.flag (r.lt ((Calendar.Q m 10).widen (by omega)))
  ⟨fun u => ⟨lane (a u) (i u),lane (b u) (j u),n u⟩,_,
   ⟨Position.slim p x,Position.slim q y,z⟩,r.widen (by omega),
   live.change (by intro u _; dsimp only; rw [direct]; split <;> simp_all),
   fun u => by rw [direct]; split; exact Or.inl rfl; exact Or.inr rfl⟩

end
end Gacs.Paper.Uniform.Live.Flight
