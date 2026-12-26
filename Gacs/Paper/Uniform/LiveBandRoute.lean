module

public import Gacs.Paper.Uniform.LiveBandChecks

/-! §§18.5,19.11. For a courier with an ordinary destination, its only other possible destination is the reserved buffer. This also bounds the shifts that follow a reload. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


variable {u : Level} {l : Leg} {c : Copy} {j₁ : ℕ}

theorem dest (s : Level) (t : ℕ)
    (p : c.dst.place = .bank (Slot.box j true) ∨ c.dst.place = .bank (Slot.box j false))
    (hi : j < 30) (e : k ≠ j) (l : k < 29) : untouched s (Live.copy (c.run u t)) k := by
  apply Bands.route _ (by omega)
  intro z b
  have ok : ∃ i < 60, c.dst.place = .bank i ∧ ∀ y, Slot.box k y ≠ i := by
    rcases p with p|p
    · exact ⟨_,allocated s hi true,p,fun _ r => e (by rw [Mail.equality] at r;exact r.1)⟩
    exact ⟨_,allocated s hi false,p,fun _ r => e (by rw [Mail.equality] at r;exact r.1)⟩
  rw [Copy.run] at b
  split at b
  · contradiction
  rw [Copy.route] at b
  split at b
  · split at b
    · contradiction
    cases b
    exact ok
  dsimp only at b
  split at b
  · cases b
    exact ok
  cases b
  exact ⟨Slot.box Slot.buffer false,by decide,rfl,
    fun b r => (freeBand l b) (congrArg Place.bank r)⟩

theorem pair (s u : Level) (src dst x y m t : ℕ)
    (hi : dst < 30) (e : k ≠ dst) (l : k < 29) :
    untouched s (Live.copy (transferPair u src dst x y m t)) k := by
  unfold transferPair transferOne
  apply dest _ _ _ hi e l
  cases decide (20*u.Q ≤ t) <;> first | exact Or.inr rfl | exact Or.inl rfl

theorem along (s u : Level) (src dst x y m t : ℕ)
    (hi : dst < 30) (e : k ≠ dst) (l : k < 29) :
    untouched s (Live.copy (transferOne u src (Live.low dst) x y m t)) k :=
  dest _ _ (Or.inr rfl) hi e l

theorem outward (s u : Level) (a dst z age : ℕ)
    (hi : dst < 30) (e : k ≠ dst) (l : k < 29) :
    untouched s (Live.copy (spread u a dst z age false)) k := by
  unfold spread
  dsimp only
  split
  · exact Bands.idle _ _
  apply dest (c:=unload u a dst z (age/(20*u.Q))) _ _ _ hi e l
  unfold unload
  dsimp only
  split
  · exact Or.inr rfl
  exact Or.inl rfl

theorem firstRows (s : Level) (w : Visit) (a t : ℕ) (b : Bool) :
    untouched s (if b then w.nextSlice a t else Live.copy (spread w.s a Slot.refresh 0 t false))
      Slot.redun := by
  cases b
  · exact outward _ _ _ _ _ _ (by decide) (by decide) (by decide)
  rw [ite_eq_left rfl,Visit.nextSlice]
  split
  · exact outward _ _ _ _ _ _ (by decide) (by decide) (by decide)
  split
  · exact Bands.pair _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  exact Bands.idle _ _

theorem slide (s : Level) (w : Visit) (a t : ℕ) (e : t < 80*w.s.Q) :
    untouched s (w.slide a t) Slot.redun := by
  by_cases b : a+1 < w.s.next.P
  · by_cases f : t < 40*w.s.Q
    · rw [startSide w b f]
      exact Bands.pair _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp f)
    rw [endSide w b (by omega)]
    exact Bands.pair _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
  rw [Visit.slide,ite_eq_left (not_lt.mp b)]
  exact Bands.idle _ _


end
end Gacs.Paper.Uniform.Live.Parity.Bands

