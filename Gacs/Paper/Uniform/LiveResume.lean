module

public import Gacs.Paper.Uniform.LiveWaveCover

/-! §§13, 19–20. A later period is the suffix of the same physical run. At its origin keep the whole old control and auxiliary record, including in-flight messages. The proof uses the absolute wave phase only to justify the call schedule. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave
open Nine Twelve Thirteen Seventeen Template Frontier Access
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section


namespace Seed
variable {p : Plan} {m : ℕ} (v : Literal p m) {s : Level} (d : Seed s)
  (n : ℕ) (a : Turn.rowAt d.paint (Turn.Powered.controls (d.line v (epoch s.next n))) (epoch s.next n))

theorem rawCoin (t : ℕ) (x : ℤ) : (d.line v t x).1 = d.coins t x := by
  cases t <;> rfl

def resume : Seed s :=
  ⟨d.paint,fun x => (d.line v (epoch s.next n) x).2.2,fun j => d.coins (epoch s.next n+j),
   some ⟨n,fun x => (d.line v (epoch s.next n) x).2.1,a⟩⟩

theorem resumeBase : (d.resume v n a).base = epoch s.next n := rfl

theorem originalRow : (d.resume v n a).initialRow = d.line v (epoch s.next n) := by
  funext x
  exact Prod.ext (d.rawCoin v (epoch s.next n) x).symm rfl

theorem resumeLine (t : ℕ) : (d.resume v n a).line v t = d.line v (epoch s.next n+t) := by
  induction t with
  | zero => exact d.originalRow v n a
  | succ t ih =>
    funext x
    change ((d.resume v n a).coins (t+1) x,
      Table.output (machine v) (Turn.Powered.view ((d.resume v n a).line v t) x)) =
      (d.coins (epoch s.next n+t+1) x,Table.output (machine v)
        (Turn.Powered.view (d.line v (epoch s.next n+t)) x))
    rw [ih]
    rfl

theorem resumeSite (x i : ℤ) (t : ℕ) : (d.resume v n a).site v x t i =
    d.site v x (epoch s.next n+t) i := by
  rw [site,site,resumeLine]

theorem afterResume (ok : Colonies v (d.resume v n a)) {t : ℕ}
    (lo : epoch s.next n ≤ t) (hi : t < epoch s.next (n+1)+132*s.next.process) :
    Turn.Powered.Sound d.paint (d.line v t) t := by
  have e : t-epoch s.next n < 132*(s.next.U + s.next.process) := by
    unfold epoch at *;rw [Nat.mul_succ] at hi;omega
  have k := ok.absolute _ e
  rw [resumeBase,resumeLine,Nat.add_sub_of_le lo] at k
  exact k
end Seed

end
end Gacs.Paper.Uniform.Live.Desk.Wave

