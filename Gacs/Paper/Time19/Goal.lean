module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.S20.Draw

/-! §§19.7, 20.2(5) and 20.9. The four sampling fields of Frontier on
the installed reader. These are quantified on the original crop and charge
an occupied lower switch pair on the same path as the actual readout. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

abbrev installed := Assembly.receiver.design
abbrev Choice :=
  ∀ g, Trial (installed g).base g.val → ℕ → ℤ → Time → Sampling (installed g)

variable (sample : Choice)

def Dated : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x a,
    let p := installed g
    let e := sample g m n x a
    ∀ w ∈ crop p.qread m n x a, Twenty.dated p.plan n a (e.when w)

def Causal : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x a,
    let p := installed g
    let e := sample g m n x a
    ∀ w ∈ crop p.qread m n x a, ∀ v ∈ crop p.qread m n x a,
      Lift21.agrees e.sites (e.when w) w v → e.when v = e.when w

def Draw : Prop :=
  ∀ g (m : Trial (installed g).base g.val) n x a,
    let p := installed g
    let e := sample g m n x a
    ∀ w ∈ crop p.qread m n x a, ∀ u v, SelfOrg.guarded p.orbit m (n+1) x a w u v →
      ∃ k t z, Ten.dates12 (p.floor n).L (p.M m n).P
          (p.history n w) x (e.when w) k t ∧
        (p.floor n).L.present (p.history n w x t) ∧
        Nineteen.close (p.reader n).tracks.util
          (Nineteen.block (p.lev n) (p.floor n) (p.history n w) x v)
          ((p.wire n).store (SelfOrg.bitAt p.orbit n x w t) z)

def Target : Prop := ∃ choose : Choice, Dated choose ∧ Causal choose ∧ Draw choose

end
end Gacs.Paper.Frontier.Time19
