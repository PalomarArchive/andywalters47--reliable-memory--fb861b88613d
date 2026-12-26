module

public import Gacs.Paper.Uniform.LiveLane23
public import Gacs.Paper.Uniform.LiveParityIssuedHeader
public import Gacs.Paper.Uniform.LiveDrawerOutput

/-! §§19.3–11. A two-band footprint of a protected work call. It excludes a rewrite of either part even if the parcel and courier inputs are arbitrary. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


def untouched (s : Level) (q : Task) (k : ℕ) :=
  ∀ (o : Orders), o.put = none → o.get = none → ∀ b,
    Mail.code o k b = Mail.idle → ∀ (i : Ten.Input View) (advance : Bool),
      quietPort (Live.merge (carrying s.next i q.leg (q.assign o) advance).2
        ((q.pending.map wires).getD {}).wide) (.bank (Slot.box k b))

theorem idle (s : Level) (k : ℕ) : untouched s blank k :=
  fun o h _ _ w _ _ => ⟨by change ∀ _, o.put = _ → _; simp [h],w⟩

theorem gate (s : Level) {f : Orders → Orders}
    (off : ∀ o : Orders, o.put = none → ∀ b, Mail.code o k b = Mail.idle →
      (f o).put = none ∧ Mail.code (f o) k b = Mail.idle) : untouched s (assign f) k := by
  intro o h _ b w _ _
  obtain ⟨a,d⟩ := off o h b w
  exact ⟨by change ∀ _, (f o).put = _ → _; simp [a],d⟩

theorem codec (s : Level) (v : Visit) (sc : Scope) (read : Bool) (a b : Track) (t : ℕ)
    (l : k < 30) (g : k ≠ b.slot) : untouched s (v.work sc read a b t) k := by
  intro o h _ j w _ _
  let U := Need.mk v.s v.addr t sc read a b
  have e := Electrical.off U (show k < 40 by omega) g j
  change quietPort (Live.merge o (wires U).wide) _
  refine ⟨by simp [Live.merge,h],?_⟩
  change Mail.code (Live.merge o (wires U).wide) k j = Mail.idle
  simpa only [Mail.code,Live.merge,e.2.1,e.2.2] using w

theorem route (s : Level) {l : Option Leg} (a : k < 30)
    (off : ∀ u, l = some u → ∃ j < 60, u.route.dst.place = .bank j ∧ ∀ b, Slot.box k b ≠ j) :
    untouched s (Live.copy l) k := by
  intro o h _ b w i u
  have own : quietPort o (.bank (Slot.box k b)) := ⟨by simp [h],w⟩
  cases l with
  | none => exact own
  | some l =>
    obtain ⟨j,l₀,e,f⟩ := off l rfl
    cases u
    · exact own
    have low : Allocated s (.bank (Slot.box k b)) := by
      change Slot.box k b < 60
      cases b <;> simp [Slot.box] <;> omega
    exact own.step (l:=l) low (by rw [e];exact l₀) (by rw [e];exact fun g => f b (Place.bank.inj g)) _

theorem visible {q : Task} (w : untouched s q k) (cd : Writing p s) (b : Bool) (l : k < 30)
    (e : issuedAt v y i n = q) (d : Seed s) (x : ℤ) (t : ℕ) :
    quietPort (LocalCopy.outgoing v d x i t y n) (.bank (Slot.box k b)) := by
  have m := Gacs.Paper.Uniform.Live.Deck23.mailOnly s.next (d.port v x t i)
  have q₀ := w _ m.1 m.2 b (Gacs.Paper.Uniform.Live.Deck23.spared _ _ k b (by omega)) (d.oldInput v x t i)
    (decide (t = atEnd s.next i n))
  simp only [LocalCopy.outgoing,e]
  exact ⟨q₀.1,Repair.port (q:=q) cd _ k b (by omega)
    (u:=.keep) (.inl (.inl rfl)) q₀.2⟩


end
end Gacs.Paper.Uniform.Live.Parity.Bands

