module

public import Gacs.Paper.Gap15.ClockSeam

/-! G · §16.4 → §20.2. Observed calls and a bounded age comparison across the unique island suffice for the complete ongoing clock witness. No time path, waits, endpoint, winding or price are supplied separately. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)

theorem physical_wait (paid : j.protectedBand e.y e.a e.u e.v)
    (cost : ∀ t, Nineteen.last j.r j.h e.y t e.v → e.settled t)
    (compare : ∀ t, Nineteen.last j.r j.h e.y t e.v → e.compares t) :
    Nonempty (Slow j.r j.h e.u e.v) := by
  obtain ⟨t,lastAt,rows⟩ := e.latest_member
  have normal := cost _ lastAt
  by_cases early : t ≤ e.u
  · exact e.on_left lastAt rows (.inl early) normal
  have watch : j.protectedBand e.y e.a e.u t :=
    fun z l w g h => paid _ l _ g (h.trans (add_le_add_left lastAt.1 _))
  by_cases dry : j.clearBand e.y e.u t
  · exact e.on_left lastAt rows (.inr dry) normal
  obtain ⟨a,b,ua,at',ab,span,left,right⟩ :=
    (j.split_band watch (le_of_not_ge early)).resolve_left dry
  rcases ua.eq_or_lt with eq|lt
  · subst a; exact e.on_right lastAt rows ab span right normal
  have clear := left.resolve_left lt.ne'
  obtain ⟨w,seen,faces⟩ := e.member_at ua (at'.trans lastAt.1)
  obtain ⟨i,hi,n,hn,meet⟩ := compare t lastAt dry a b lt at' ab span clear right w seen
  obtain ⟨prior,loc⟩ := faces i hi
  obtain ⟨last,addr⟩ := rows n hn
  have front := j.first_strip clear (normal _ _ le_rfl ua at' clear) 0 seen.1 prior (e.last_calm seen hi)
  have dist : radius j.r j.h (e.seat i w) ≤ 2*j.s.Q := by
    unfold radius seat
    rw [loc]
    change ((i:ℤ)-center j.s).natAbs ≤ 2*j.s.Q
    unfold center
    omega
  obtain ⟨l,wind,walk⟩ := j.join_at (i:=e.seat i w) front dist seen.1 seen.2.1 ab span at' last (e.last_calm lastAt hn)
    right (fun h => normal _ _ (ua.trans ab) h le_rfl right) meet
  exact e.of_timed lastAt hn addr walk wind (fits_gap _).1

end Stage.Pending

end
end Gacs.Paper.Frontier
