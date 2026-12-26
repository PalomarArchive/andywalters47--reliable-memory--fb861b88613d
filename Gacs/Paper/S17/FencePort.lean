module

public import Gacs.Paper.S17.DeepHue

/-! §17.2. Both geometric comparisons in the real service call follow from the charged exterior test. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Fifteen (atCell)
open Gap15 (near viewed belonging loadAt)
open Locus
variable {j tone : Bool} {n m K : ℕ} {o : ℤ} {u v c : Time} {I : Set ℤ}
namespace Fence
variable (w : Fence f I o K a c b)
include w

/-- Read a real visible member through the actual masking
operation. Hidden, dormant or absent letters yield a vacant
port and cannot be qualified competitors. -/
theorem other (guard : pass A I o K a c b) (kill : Purging A)
    (room : healSpan+2 ≤ K) (inside : Seventeen.baseAt A o n ∈ I)
    (late : c+5632*A.M.P.upper ≤ t) (end' : t ≤ b)
    (fields : ∀ d, (p.repair d).kind = (A.F d).kind)
    (present : A.M.L.present (A.h (Seventeen.baseAt A o n) t))
    (paid : offer (localView p A.h (Seventeen.baseAt A o n) t) j)
    (tint : ∀ d, (p.repair d).wish = (A.F d).wish) (keep : fastHue A) (rim : rimHue A I o tone c b) (join : joins A p)
    (lat : (p.repair (A.h (Seventeen.baseAt A o n) t)).kind = .latent)
    (give : complete p (A.h (Seventeen.giver A.M (Seventeen.baseAt A o n) j) t) (!j))
    (fit : A.M.L.fits (A.h (Seventeen.baseAt A o n) t) (A.h (Seventeen.giver A.M (Seventeen.baseAt A o n) j) t)) :
    (localView p A.h (Seventeen.baseAt A o n) t).adjacent j = true := by
  let y := Seventeen.baseAt A o n
  let view := Ten.neighborhood A.M.L A.M.B (atTime A.h t) y
  have seen : seenLetter A.M.L (view.side j) := by
    by_contra off
    have vacant : (p.repair A.M.L.vacancy.vac).kind = .vac := by
      by_contra fail
      rw [←p.kind] at fail
      exact (p.visible _).mpr fail A.M.L.vacancy.empty
    have h := paid.1.1
    change (p.repair ((ports A.M.L view).side j)).kind = .member at h
    simp [ports,off,vacant] at h
  have act : ∃ z, Ten.neighbor A.M.L A.M.B (atTime A.h t) y j z := by
    by_contra off
    have off' : view.side j = A.M.L.vacancy.vac :=
      congrArg Prod.fst (Ten.port_of_absent A.M.L off)
    rw [off'] at seen
    exact seen.1 A.M.L.vacancy.empty
  obtain ⟨z,h⟩ := act
  have eq := Ten.port_of_neighbor A.M.L (w.ground.regular.legal t) h
  obtain ⟨side,adj⟩ := unchanged A.M.L view j present seen
  have member₀ := paid.1.1
  change (p.repair ((ports A.M.L view).side j)).kind = .member at member₀
  rw [side,fields] at member₀
  have s₀ : view.side j = A.h z t := congrArg Prod.fst eq
  rw [s₀] at member₀
  have exact₀ := w.next_pitch guard kill room inside h.2.2.1 late end' member₀
  change (ports A.M.L view).adjacent j = true
  rw [adj]
  subst exact₀
  refine (congrArg Prod.snd eq).trans (decide_eq_true ⟨rfl,?_⟩)
  have send := paid.2.1
  change (p.repair ((ports A.M.L view).side j)).wish (!j) = .member at send
  rw [side,s₀,tint] at send
  have width := A.M.width
  have early : a+A.M.P.upper ≤ c := w.warm.le
  have day : c+44*A.M.P.upper ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans late
  have colony₀ (x : ℤ) (close : |x-Seventeen.baseAt A o n| ≤ 2*(A.M.B:ℤ)) (mem : member A x t) :
      Twelve.colony x (atCell A ⟨x,t⟩).toHead = o := by
    have loc := near_charged (f := f) room _ inside close t
    have day' := w.warm.le.trans (le_self_add.trans late)
    have legal := w.toScan.head_ok (w.scans _ loc.inside _ ⟨le_self_add.trans day',end'⟩)
      (le_add_self.trans day') (by rw [show (atCell A ⟨x,t⟩).kind = .member from mem]; trivial)
    exact ((placed x _ legal).1 mem).trans (w.based guard kill loc late end' mem)
  have mem₁ : member A (Seventeen.giver A.M (Seventeen.baseAt A o n) j) t := (fields _).symm.trans give.2.1.1
  have send₁ := give.2.2
  rw [tint] at send₁
  refine join _ _ _ present give.1.1 h.2.1 lat ?_ fit
  exact (w.toScan.bidder_tone keep rim early end' day mem₁ (colony₀ _ (shift_close _ _ _) mem₁) send₁).trans
    (w.toScan.bidder_tone keep rim early end' day member₀ (colony₀ _ (shift_close _ _ _) member₀) send).symm

/-- The remaining premise of the rival call is just the
liveness of advertised competitor credentials. No perfect
alignment assumption occurs in the charging proof. -/
theorem rivals (guard : pass A I o K a c b) (kill : Purging A)
    (room : healSpan+2 ≤ K) (inside : Seventeen.baseAt A o n ∈ I)
    (late : c+5632*A.M.P.upper ≤ u) (end' : t ≤ b)
    (fields : ∀ d, (p.repair d).kind = (A.F d).kind)
    (valid : ∀ y, y = Seventeen.baseAt A o n ∨ strip (Seventeen.baseAt A o n) A.M.B j y →
      ∀ v, u ≤ v → v ≤ t → awaiting p (A.h y v) → validRival p A.h y j v)
    (free : ∀ v, u ≤ v → v ≤ t → awaiting p (A.h (Seventeen.baseAt A o n) v) →
      ¬barred (localView p A.h (Seventeen.baseAt A o n) v) (!j))
    (tint : ∀ d, (p.repair d).wish = (A.F d).wish) (keep : fastHue A) (rim : rimHue A I o tone c b) (join : joins A p) :
    Rivals A p (Seventeen.baseAt A o n) j u t := by
  refine ⟨valid,?_,free,?_⟩
  · exact fun _ _ l h atY lat give fit bid => w.other guard kill room inside (late.trans l)
      (h.trans end') fields atY.1 bid tint keep rim join lat give fit
  exact fun _ next _ l h => w.weak guard kill room inside next (late.trans l) (h.trans end')
end Fence

end
end Gacs.Paper.Seventeen
