module

public import Gacs.Paper.S19.Capture

/-! §19.5 → §20.2. A selected packet cannot appear retrospectively or survive the first observation gap. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} (r : Reader s L A) (h : History ℤ L.S) (x : ℤ)

variable {r h x} {u v w z t : Time}

/-- A retained word is present only with both a real capture
and an accepted packet at the selected date. -/
theorem retained_present (d : discrete h) (e : A.L.present (retained r h x v)) :
    ∃ z, currentWord r h x z v ∧ accepted r.tracks (block s L h x z) ∧
      retained r h x v = content r.tracks (block s L h x z) := by
  unfold retained at e
  split at e
  · rename_i p
    have c := last_capture d p
    refine ⟨_,c,?_,retained_at d c⟩
    by_contra b
    rw [content_vacant r.tracks b] at e
    exact e A.L.vacancy.empty
  exact False.elim (e A.L.vacancy.empty)

/-- At a later starting stamp the same cover is usable. When
the original witness is earlier than the new start, the latter
is itself an admissible replacement. -/
theorem linkedDates.start_at (a : linkedDates r h x u v) (p : u ≤ w)
    (good : candidate r h x w) : linkedDates r h x w v := by
  intro t h
  obtain ⟨z,_,zt,close,stamp⟩ := a t ⟨p.trans h.1,h.2⟩
  rcases le_total w z with l|l
  · exact ⟨z,l,zt,close,stamp⟩
  exact ⟨w,le_rfl,h.1,close.trans_le (add_le_add_left l _),good⟩

/-- Retention on the whole interval certifies the same capture
at all the intermediate lower observation times. A later candidate
cannot expire before an older one still held now. -/
theorem currentWord.earlier (a : currentWord r h x u v) (p : u ≤ w) (q : w ≤ v) :
    currentWord r h x u w := by
  have h := a.1
  refine ⟨⟨h.1,p,q.trans h.2.2.1,fun t e => h.2.2.2 t ⟨e.1,e.2.trans q⟩⟩,?_⟩
  intro z r z₀
  apply a.2 _ r
  exact ⟨z₀.1,z₀.2.1.trans q,h.2.2.1.trans (add_le_add_left r.le _),
    h.2.2.2.start_at r.le z₀.1.1⟩

/-- A break in the structural reads rules out every older
stored packet, including an otherwise valid payload. -/
theorem after_gap (a : supported r h x u v) (b : t ≤ v)
    (gap : ¬∃ w, w ≤ t ∧ t < w+lookback s ∧ candidate r h x w) : t < u := by
  by_contra! f
  obtain ⟨w,_,p⟩ := a.2.2.2 t ⟨f,b⟩
  exact gap ⟨w,p⟩

/-- Move back from an observation at t to any point between
the selected capture and t. There was a structural stamp there,
and it still read precisely the same packet. -/
theorem currentWord.recent (a : currentWord r h x u v) (d : discrete h)
    (k : last r h x v t) (l : u ≤ w) (e : w ≤ t) :
    ∃ z, last r h x z w ∧ currentWord r h x u z := by
  have e₀ : ∃ z, u ≤ z ∧ z ≤ w ∧ w < z+lookback s ∧ candidate r h x z := by
    rcases le_total v w with m|m
    · exact ⟨v,a.1.2.1,m,e.trans_lt k.2.1,k.2.2.1⟩
    exact a.1.2.2.2 w ⟨l,m⟩
  obtain ⟨z,uz,zw,live,stamp⟩ := e₀
  obtain ⟨i,rfl⟩ := grid_candidate r h x d stamp
  have read : (choices r h x ⌊w⌋₊).Nonempty :=
    ⟨i,(in_choices ..).mpr ⟨zw,live,stamp⟩⟩
  have m := latest r h x d w read
  have after : (i:Time) ≤ ((choices r h x ⌊w⌋₊).max' read:Time) :=
    Nat.cast_le.mpr (Finset.le_max' _ _ ((in_choices ..).mpr ⟨zw,live,stamp⟩))
  exact ⟨_,m,a.earlier (uz.trans after) (le_of_not_gt fun j =>
    k.2.2.2 _ j (m.1.trans e) m.2.2.1)⟩

/-- On the integer grid a structural cover through z pays the
predecessor up to z itself, including exact expiry. The
lookback contains no jump smaller than one grid interval. -/
theorem linkedDates.no_entry (d : discrete h) (a : linkedDates r h x u v)
    (c : candidate r h x u) (b : candidate r h x z)
    (uz : u < z) (zv : z ≤ v) : ¬vacantBefore r h x z := by
  obtain ⟨i,ui⟩ := grid_candidate r h x d c
  obtain ⟨k,zk⟩ := grid_candidate r h x d b
  cases k with
  | zero =>
    rw [zk,Nat.cast_zero] at uz
    exact (uz.not_ge zero_le).elim
  | succ n =>
    have sn : u ≤ (n:Time) := by
      rw [ui,zk] at uz
      rw [ui]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.cast_lt.mp uz))
    have nz : (n:Time) < z := by rw [zk]; exact_mod_cast Nat.lt_succ_self n
    obtain ⟨t,_,tn,order,seen⟩ := a n ⟨sn,nz.le.trans zv⟩
    obtain ⟨j,tj⟩ := grid_candidate r h x d seen
    intro bad
    refine bad ⟨t,tn.trans_lt nz,?_,seen⟩
    rw [tj,← Nat.cast_add] at order
    rw [zk,tj,← Nat.cast_add]
    exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp order))

/-- A second capture on any continuously covered interval
forces a separate, complete old-period observation. This
also handles repeated young readings and the empty-start case. -/
theorem another_capture (d : discrete h) (first : captures r h x u)
    (second : captures r h x v) (order : u < v) (link : linkedDates r h x u v) :
    ∃ b, u < b ∧ b < v ∧ v ≤ b+s.next.high ∧
      candidate r h x b ∧ members r h x b ∧ highRow r h x b := by
  obtain ⟨b,bv,near,member,gate,no,_⟩ := second.2.2
  have here : u < b := lt_of_not_ge fun e => no u e order first.1 first.patient
  have late := gate.resolve_left (link.no_entry d first.1 member here bv)
  exact ⟨b,here,bv.lt_of_ne (fun e => second.2.1.now.2.not_high (e ▸ late.2)),
    near,member,late⟩

end
end Gacs.Paper.Nineteen
