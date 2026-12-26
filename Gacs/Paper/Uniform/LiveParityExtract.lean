module

public import Gacs.Paper.Uniform.LiveParityFind

/-! §19.3 → Frontier.Wires. An explicit data-only inverse
returning a full lower field at every ordinal in the upper packet.
It agrees with any actual old low field, including nonzero offsets.
The final Gather is the real upper packet layout. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Twelve
namespace Height

def sideIndex (b : Bool) : Fin 2 := ⟨b.toNat,by cases b <;> decide⟩

def make {p c : ℕ} (s : Bool) (j : Fin p) (k : Fin c) : Fin (Stripes.lanes p c) :=
  finProdFinEquiv (sideIndex s,finProdFinEquiv (j,k))

theorem unpack {p c : ℕ} (s : Bool) (j : Fin p) (k : Fin c) :
    Layout.side (make s j k) = s ∧ Layout.key (make s j k) = j.val ∧
      Layout.base (make s j k) = k := by
  simp only [Layout.side,Layout.key,Layout.base,make,Stripes.dimension,
    Equiv.symm_apply_apply,sideIndex]
  cases s <;> decide

abbrev Payload (s : Level) (r : ℕ) := Block
  (Stripes.Row (Stripes.lanes s.P (Fabric.width s)) (degree s r)) (count s)

variable (s : Level) (ok : Scale s.plan r)

def position (i : Fin (Fabric.span s)) :=
  Address.find ((show 2 ≤ 9 by decide).trans (few s)) (long s ok)
    (length s ok) i.val (by rw [← twice s ok]; exact i.isLt)

def extract (word : Payload s r) (i : Fin (Fabric.span s)) : Word (Fabric.width s) :=
  let a := position s ok i
  fun k => Stripes.split word (make a.side a.j k) a.y (Fin.cast (width s ok).symm a.k)

theorem extract_dataWord (X : Layout.Pass (Fabric.width s)) (A t src : ℕ)
    (i : Fin (Fabric.span s)) :
    extract s ok (Layout.dataWord (degree s r) X A (half s) t src (long s ok)) i =
      fun k => X k t (A+i.val) src := by
  funext k
  let a := position s ok i
  let h := make a.side a.j k
  obtain ⟨u,v,b⟩ := unpack a.side a.j k
  dsimp only [extract,Stripes.split,Layout.dataWord]
  rw [Stripes.stripe_bundle]
  have f : 8*a.j.val+8 ≤ count s := by have := long s ok;omega
  have q : (Stripes.payloadPlace (long s ok) (Fabric.width s) h (Fin.castAdd 8 a.y)).val =
      (Stripes.exchange f (Fin.castAdd 8 a.y)).val := by
    change Stripes.logical (count s) (Layout.key h) a.y.val = _
    rw [show Layout.key h = a.j.val from v];rfl
  change X (Layout.base h) t
    (Layout.dataAt s.P A (half s) (Layout.side h)
      (Stripes.payloadPlace (long s ok) (Fabric.width s) h (Fin.castAdd 8 a.y)).val
      (Layout.key h) a.k.val) src = _
  unfold h at *
  rw [u,v,b,q,a.exactAt f A]

def fromLow (f : ℕ → Word (Fabric.width s)) : Payload s r :=
  Layout.dataWord (degree s r) (fun k _ i _ => f i k) 0 (half s) 0 0 (long s ok)

theorem extract_low (f : ℕ → Word (Fabric.width s)) (i : Fin (Fabric.span s)) :
    extract s ok (fromLow s ok f) i = f i.val := by
  rw [fromLow,extract_dataWord,Nat.zero_add]

theorem gather_low (f : ℕ → Word (Fabric.width s)) :
    Fabric.gather s (extract s ok (fromLow s ok f)) = Fabric.gather s (fun i => f i.val) :=
  congrArg (Fabric.gather s) (funext (extract_low s ok f))

end Height


end
end Gacs.Paper.Uniform.Live.Parity

