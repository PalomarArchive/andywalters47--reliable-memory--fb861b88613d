module

public import Gacs.Paper.Uniform.LiveFreeze

/-! The receiving register, moved here unchanged from LiveListen. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live
open Twelve Template
open scoped Classical
noncomputable section

structure Reception (m d : ℕ) (v : Sample → Latch) where
  active : Flag m d (fun x => (v x).receiving)
  entry : ∀ j, Snapshot m d (fun x => (v x).port j)

namespace Reception
variable {m d : ℕ} {a b : Sample → Latch}

def choose {p : Sample → Prop} [DecidablePred p] (c : Test m d p)
    (x : Reception m d a) (y : Reception m d b) :
    Reception m (d+2) (fun t => if p t then a t else b t) :=
  ⟨(Flag.choose (p := p) c x.active y.active).change
    (by intro t _; by_cases h : p t <;> simp [h]),fun j => by
      have e : (fun t => (if p t then a t else b t).port j) =
          (fun t => if p t then (a t).port j else (b t).port j) := by
        funext t
        by_cases h : p t <;> simp [h]
      rw [e]
      exact Snapshot.choose (p := p) c (x.entry j) (y.entry j)⟩

def encode (v : Reception m 180 a) :
    Encoded m 188 (fun x => Store.latch x.s) a :=
  let body := Form.cons (v.entry false).save (Sizes.heard m).widen (v.entry true).save.widen
  Form.cons v.active.widen (Sizes.bit m).widen body.widen

end Reception

end
end Gacs.Paper.Uniform.Live
