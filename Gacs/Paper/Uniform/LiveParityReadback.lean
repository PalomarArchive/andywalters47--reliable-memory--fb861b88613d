module

public import Gacs.Paper.Uniform.LiveParityFunded

/-! §19.1 → §19.5. At the end of each paid header
encode window the actual low and high readings together are a
complete systematic codeword, given the gate service on that bank.
The information source is precisely the prepared pre-pulse row.
Columns are read at their own age dates. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}

namespace Pulse
variable {N z src dst home : ℕ} {f : ℕ → Orders}

open Twelve Desk.Wave
variable {s : Level} {c start : ℕ} {X : Layout.Pass c}

def atAge (s : Level) (X : Layout.Pass c) : Layout.Pass c :=
  fun j t i => X j (date s i t) i

def sliced (s : Level) (X : Layout.Pass c) (start : ℕ) : Layout.Pass c :=
  fun j => trace s (endAge s start) (X j)

theorem initial (h : own k) (j : Fin c) :
    sliced s X start j 0 i k = atAge s X j (endAge s start) i k := by
  simp only [sliced,trace,Nat.mul_zero,Nat.add_zero,read s h,atAge]

theorem complete (ok : Height.Scale s.plan r) (u : dst < 30)
    (p : ∀ j, service s (Header.atLevel s dst) (Live.low dst) start (fee s) (X j)) :
    Header.read (Height.checks s) (Height.degree s r) (54*s.P) (Live.low dst)
      (Live.high dst) (start+fee s) (atAge s X) =
    (Stripes.code (Height.degree s r) (Header.identity (Height.checks s) c)
      (Height.header_room s ok)).encode
        (Header.raw (Height.checks s) (Height.degree s r) (54*s.P)
          (endAge s start) (atAge s X)) := by
  have b := Header.payable s ok (show dst < 40 by omega)
  have o := header ok u
  have q : ∀ j, (Header.atLevel s dst).Phase (Live.low dst) (sliced s X start j) 0 :=
    fun j => phase o (p j)
  have m := Header.encoded b q
  rw [zero_add] at m
  refine Eq.trans ?_ (m.trans ?_)
  · funext g
    apply Stripes.equal
    intro j; funext k
    rw [Header.read,Header.read,Stripes.stripe_bundle,Stripes.stripe_bundle]
    have e := Header.inside (show g.val < Height.checks s+8 from g.isLt)
      (k.isLt.trans_eq b.size.symm) b.fit
    exact rest o (p j) e (by split;exact low u;exact high u)
  apply congrArg
  funext g
  apply Stripes.equal
  intro j;funext k
  rw [Header.raw,Header.raw,Stripes.stripe_bundle,Stripes.stripe_bundle]
  exact initial (k:=Header.prepared) (by unfold own Header.prepared;omega) j


end Pulse

end
end Gacs.Paper.Uniform.Live.Parity

