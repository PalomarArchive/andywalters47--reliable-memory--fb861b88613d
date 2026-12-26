module

public import Gacs.Paper.S17.RidgeTrack
public import Gacs.Paper.S17.Beam
public import Gacs.Paper.Gap15.MeetLevel

/-! §17.2. A first meeting survives every later clock call on two retained members. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}
namespace Seam
open Locus
variable {X Y : ℕ → Marked s} {a b : ℕ → ℤ} {r : Bool} {k n i l N : ℕ}

/-- Once the two true columns first meet, their later age writes cannot
break contact. They need not have met at the initial index. -/
theorem after_meeting (a : CheckedColumn X Y r 2 N) (b : CheckedColumn Y X (!r) 2 N)
    (m : ∀ i, i ≤ N → Matched (X i).toCell (Y i).toCell r)
    (c : warms X Y r N) (c' : warms Y X (!r) N)
    (atMost : i ≤ N) (hit : siblings (X i).toCell (Y i).toCell r) :
    siblings (X N).toCell (Y N).toCell r := by
  have exists₀ : ∃ k, siblings (X k).toCell (Y k).toCell r := ⟨i,hit⟩
  let z := Nat.find exists₀
  have ordered : z ≤ N := (Nat.find_min' exists₀ hit).trans atMost
  have first : siblings (X z).toCell (Y z).toCell r := Nat.find_spec exists₀
  obtain ⟨u,v,l,t,initial⟩ := meeting_lifts (X:=X) (Y:=Y) (m z ordered) first
  have p := a.readout m l t
  have q := b.readout (fun j bound => reversed (m j bound)) t l
  have hh (n : ℕ) (start : z ≤ n) (stop : n ≤ N) :
      track X Y (unroll X u) (unroll Y v) r n := by
    induction n,start using Nat.le_induction with
    | base =>
      intro h k g d meet
      have earliest : z ≤ h := Nat.find_min' exists₀ meet
      rwa [show k=z by omega]
    | succ n past ih =>
      have d : n < N := stop
      have old := ih d.le
      have linked₀ := old z n past le_rfl first
      have left := active old p q a b c d linked₀
      have right := active old.rev q (by simpa only [Bool.not_not] using p)
        b (by simpa only [Bool.not_not] using a) c' d (reverse_link linked₀)
      have now := persistent linked₀ (old.keeps p d.le) (history old p a c d.le)
        (history old.rev q b c' d.le) (fun _ v => v.1) (fun _ v => v.1)
        (fun h bound => different_lifts (X:=X) (Y:=Y) (m _ (bound.trans d.le))) left right
      intro h k x y touch
      rcases (Nat.eq_or_lt_of_le y) with eq|lt
      · rw [eq]
        exact now
      exact old h k x (Nat.le_of_lt_succ lt) touch
  have now := hh N ordered le_rfl
  exact adjacent (m N le_rfl) (residue l N) (residue t N) (now z N ordered le_rfl first)

end Seam

end
end Gacs.Paper.Seventeen
