module

public import Finish.On.WholePort
public import Gacs.Paper.S17.ShoulderFlag

/-! CLAUDE_1, 23 December 2026. §17.2. An undamaged full row through a stretch of time, read with the clocks of
the present window, and the loads it clears. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- All pitches are members of one ordinary work period at each
date of this guard interval. No outside ports are constrained. -/
structure SolidOn (j : Stage p d) (x : ℤ) (a b : Time) : Prop where
  order : a ≤ b
  guard : j.pitchGuard x a b
  row : ∀ t ∈ Set.Icc a b, rowOn j.r j.h x t

namespace SolidOn
variable (h : j.SolidOn x a b)
include h

/-- A full ordinary row gives an uninterrupted tested member life. -/
theorem run (g : k < j.s.Q) : MemberRun j.A (Nineteen.place j.s x k) a b :=
  ⟨j.ground,h.order,fun w t => ((h.row w t).2.2 k g).2,h.guard k g⟩

/-- When a physical peer is a member, the raw fields at that port
come from this very peer. The adjacency bit is also high. -/
theorem port {r : Bool} (g : k < j.s.Q) (i : t ∈ Set.Icc a b)
    (other : member j.A (near j.A (Nineteen.place j.s x k) r) t) :
    let y := Nineteen.place j.s x k
    let u := readAt j.fields y t
    ((j.A.F (j.A.h y t)).color = (j.A.F (j.A.h (near j.A y r) t)).color → u.adjacent r) ∧ u.side r = j.fields.repair (j.h (near j.A y r) t) := by
  let y := Nineteen.place j.s x k
  let w := Fields.nearby (A:=j.A) y t
  refine ⟨fun link => ?_,congrArg j.fields.repair
    (j.raw_at ((h.run g).live t i) other (h.guard k g t i))⟩
  have seen := (j.contact_at ((h.run g).live t i) other (h.guard k g t i)).1 link
  change (ports j.M.L w).adjacent r = true at seen
  simp only [ports] at seen
  split at seen
  · exact seen
  contradiction

/-- The last raw port at an endpoint is irrelevant to exposure. -/
theorem covered (g : k < j.s.Q) (i : t ∈ Set.Icc a b) :
    ¬anyExposed (readAt j.fields (Nineteen.place j.s x k) t) := by
  rintro ⟨r,_,unpaired,raw⟩
  rcases j.pitch_linkOn g (h.row t i) r with edge|⟨other,link,_⟩
  · exact raw (.inl ⟨(h.run g).live t i,edge⟩)
  obtain ⟨seen,letter⟩ := h.port g i other
  apply unpaired
  refine ⟨seen link.2.2.2.1,?_⟩
  change siblings _ (((readAt j.fields (Nineteen.place j.s x k) t).side r).toCell) r
  rw [letter]
  exact link
end SolidOn


namespace SolidOn
variable (h : j.SolidOn x a b)
include h

/-- On the band inset one more pitch both real ports see loads
bounded by the preceding band. No rule for an outside port is used. -/
theorem bound_ports {n z : ℕ} (inside : recessed j.s (n+1) k)
    (i : t ∈ Set.Icc a b)
    (level : ∀ l, recessed j.s n l →
      (j.fields.repair (j.h (Nineteen.place j.s x l) t)).healing.val ≤ z) (r : Bool) :
    ((readAt j.fields (Nineteen.place j.s x k) t).side r).healing.val ≤ z := by
  unfold recessed at inside
  obtain ⟨l,w,loc⟩ : ∃ l, recessed j.s n l ∧
      near j.A (Nineteen.place j.s x k) r = Nineteen.place j.s x l := by
    cases r
    · cases k with
      | zero => omega
      | succ k => exact ⟨k,by unfold recessed; omega,(j.pitch_next x k).2⟩
    exact ⟨k+1,by unfold recessed; omega,(j.pitch_next x k).1⟩
  have other : member j.A (near j.A (Nineteen.place j.s x k) r) t := by
    rw [loc]
    exact (h.run (k:=l) (by unfold recessed at w; omega)).live t i
  rw [(h.port (by omega) i other).2,loc]
  exact level l w

/-- Every block of q+2 upper dwells reduces the Healing ceiling
by one on a band inset one farther from arbitrary outside letters. -/
theorem layers (n : ℕ) (l : n ≤ healSpan) (on : recessed j.s n k)
    (start : a+(n:Time)*tau (Control.releaseDelay+1) j.s.high ≤ t) (end₁ : t ≤ b) :
    (j.fields.repair (j.h (Nineteen.place j.s x k) t)).healing.val ≤ healSpan-n := by
  induction n generalizing k t with
  | zero => exact Nat.le_of_lt_succ (j.fields.repair _).healing.isLt
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at start
    have ok : k < j.s.Q := by unfold recessed at on; omega
    have life := (h.run ok).slice le_self_add (le_self_add.trans start) end₁
    have low := below_ceiling life j.clearClock (healSpan-n) (by decide) (by omega)
      (fun _ i => h.covered ok ⟨le_self_add.trans i.1,i.2.trans end₁⟩)
      (fun _ i r _ => h.bound_ports on ⟨le_self_add.trans i.1,i.2.trans end₁⟩
        (fun _ u => ih (by omega) u i.1 (i.2.trans end₁)) r) start
    change (j.fields.repair (j.h (Nineteen.place j.s x k) t)).healing.val < healSpan-n at low
    omega
end SolidOn


namespace SolidOn
variable (h : j.SolidOn x a b)
include h

/-- By two upper periods of continuous support, the timer is fully
reset or the last active service read saw a strictly higher port. If
the flag remains, that read saw a strictly higher port. -/
theorem flag (g : k < j.s.Q) (room : a+2*j.s.high ≤ t) (end₁ : t ≤ b) :
    let y := Nineteen.place j.s x k
    (j.fields.delay (j.h y t) = loaded markDelay ∨
      ∃ w, a ≤ w ∧ w < t ∧ t < w+2*j.s.high ∧ Fourteen.higher (readAt j.fields y w)) ∧
    ((j.fields.repair (j.h y t)).decaying = true →
      ∃ w, a ≤ w ∧ w < t ∧ t < w+2*j.s.high ∧ Fourteen.higher (readAt j.fields y w)) := by
  let y := Nineteen.place j.s x k
  have r := (h.run g).until (le_self_add.trans room) end₁
  obtain ⟨w,e,d,z,auth⟩ := r.latest room
  obtain ⟨_,_,real,p⟩ := j.clearClock.update _ _ auth (r.active ⟨e,d.le⟩)
    (r.active ⟨r.first,le_rfl⟩)
  rw [real ⟨atTime j.h w,y,rfl⟩] at p
  have out := congrArg (fun u => (u.2.1,u.2.2.1)) p
  change (repairControl (readAt j.fields y w) (j.fields.delay (j.h y w))).2 =
    ((j.fields.repair (j.h y t)).decaying,j.fields.delay (j.h y t)) at out
  have quiet := h.covered g ⟨e,d.le.trans end₁⟩
  by_cases hi : Fourteen.higher (readAt j.fields y w)
  · exact ⟨.inr ⟨w,e,d,z,hi⟩,fun _ => ⟨w,e,d,z,hi⟩⟩
  rw [clear_mark _ _ quiet hi] at out
  exact ⟨.inl (congrArg Prod.snd out).symm,fun hp => False.elim
    (Bool.noConfusion ((congrArg Prod.fst out).trans hp))⟩

/-- The complete numerical price includes the two extra dwells for
the Decaying flag after the forty-three reductions of Healing. -/
theorem reset (inside : recessed j.s 44 k) (room : a+800000000000*j.s.high ≤ t)
    (end₁ : t ≤ b) :
    let y := Nineteen.place j.s x k
    (j.fields.repair (j.h y t)).healing.val = 0 ∧
    (j.fields.repair (j.h y t)).decaying = false ∧ j.fields.delay (j.h y t) = loaded markDelay := by
  have rate : (healSpan:Time)*tau (Control.releaseDelay+1) j.s.high+2*j.s.high ≤
      800000000000*j.s.high := by
    change (43:Time)*((((18195485089:ℕ):Time)+1) * j.s.high)+2*j.s.high ≤ _
    norm_num
    rw [←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have budget : a+(healSpan:Time)*tau (Control.releaseDelay+1) j.s.high+2*j.s.high ≤ t := by
    rw [add_assoc]; exact (add_le_add_right rate _).trans room
  have on : recessed j.s healSpan k := by
    unfold recessed at *
    change 43 ≤ k ∧ k+43 < _
    omega
  have low := h.layers healSpan le_rfl on (le_self_add.trans budget) end₁
  rw [Nat.sub_self] at low
  obtain ⟨fresh,test⟩ := h.flag (k:=k) (by unfold recessed at inside; omega)
    ((add_le_add_left le_self_add _).trans budget) end₁
  suffices calm : ¬∃ w, a ≤ w ∧ w < t ∧ t < w+2*j.s.high ∧
      Fourteen.higher (readAt j.fields (Nineteen.place j.s x k) w) by
    exact ⟨Nat.eq_zero_of_le_zero low,Bool.eq_false_iff.mpr (fun damaged => calm (test damaged)),
      fresh.resolve_right calm⟩
  rintro ⟨w,early,lt,last,r,more⟩
  have after := le_of_add_le_add_right (budget.trans last.le)
  have seen := h.bound_ports (n:=healSpan) inside ⟨early,lt.le.trans end₁⟩
    (fun _ g => h.layers healSpan le_rfl g after (lt.le.trans end₁)) r
  rw [Nat.sub_self] at seen
  exact more.2.not_ge (seen.trans (Nat.zero_le _))
end SolidOn

end Stage

end
end Gacs.Paper.Frontier
