module

public import Gacs.Paper.S20.Before
public import Gacs.Paper.S19.ClockGate

/-! §20.2. A paired input with any terminal stamp reads fresh data on both sides, even for a transition to vacancy. -/

@[expose] public section

namespace Gacs.Paper.Twenty
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} {r : Reader s L A} {h : History ℤ L.S}
    {a u v z : Time} {x : ℤ} {j : Bool}

/-- The first endpoint, including the zero anchor, is an actual
packet capture. The clean lookback never goes outside the given
upper test. -/
theorem captured_first (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a j) (p : paired r h x a u v) : captures r h x u := by
  have f := first r h p
  exact (capture_at_switch r h d p.2.1 f.2
    (read_prior r h safe g f.1 (p.2.2.1.1.le.trans p.2.2.2))).1

/-- At the second endpoint any terminal stamp is current. The
guard starts early enough to exclude a conflict ending silently
between that stamp and the final reading. -/
theorem terminal_date (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a j) (p : paired r h x a u v)
    (old : Nineteen.last r h x z v) : z = v := by
  rcases old.1.eq_or_lt with eq|lt
  · exact eq
  have w := p.2.2.1
  have clear := read_prior r h safe g ((first r h p).1.trans w.1.le) p.2.2.2
  have read (b : Time) (l : z ≤ b) (e : b ≤ v) :
      decoded r h x b = fromRow r h x z := by
    have q := clear b e (old.2.1.trans_le (add_le_add_left l _))
    exact at_last r h d (earlier_last r h old l e) q.1 q.2
  have before : leftValue (decoded r h) x v (fromRow r h x z) :=
    ⟨z,lt,fun t l e => read t l.le e.le⟩
  rcases w.2.1 with eq|⟨_,b,k⟩
  · exact False.elim (lt.not_ge (eq.symm ▸ zero_le))
  exact False.elim (k ((read v old.1 le_rfl).trans (left_unique before b)))

/-- There is no switch caused by a refresh or an in-place
payload command. The last structural stamp at the final
switch always supplies a fresh packet, if it exists. -/
theorem captured_final (d : discrete h) (safe : protectedReads r h)
    (g : guarded r h x a j) (p : paired r h x a u v)
    (old : Nineteen.last r h x z v) : captures r h x z := by
  have q := terminal_date d safe g p old
  subst z
  have w := p.2.2.1
  have f := (first r h p).1
  have clear := read_prior r h safe g (f.trans w.1.le) p.2.2.2 v le_rfl
    (old.2.1.trans_le (add_le_add_left old.1 _))
  apply capture_end d (captured_first d safe g p) w.1
    (p.2.2.2.trans (add_le_add_left f _)) p.2.1 _ _ clear old.2.2.1
  · intro t l
    exact throughout (right_discrete (decoded_grid r h d)) w l.1 l.2
  rcases w.2.1 with eq|⟨_,b,k⟩
  · exact False.elim (w.1.not_ge (eq.symm ▸ zero_le))
  exact fun e => k (e.trans (left_unique (unchanged r h d w) b))

end
end Gacs.Paper.Twenty
