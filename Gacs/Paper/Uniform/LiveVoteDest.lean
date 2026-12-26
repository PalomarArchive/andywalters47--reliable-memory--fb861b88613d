module

public import Gacs.Paper.Uniform.LiveCycle
public import Gacs.Paper.Uniform.LiveWaveWindow

/-! §19.5. Exactly one kind of systematic write can
touch a given low vote location. It consumes the adjacent
Cpt bit on a funded result tick of that very round. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval


def dest (r : Fin 3) := 2 * Slot.vote r.val

def hits (r : Fin 3) (q : Task) := ∃ a, q.pending = some a ∧ pin a.output = dest r

variable (v : Visit) (r : Fin 3)

private theorem outside (j : ℕ) (h : 8 ≤ j) : 2*j ≠ dest r := by
  unfold dest Slot.vote; omega

private theorem spare (a b t : ℕ) (h : 8 ≤ b) (read : Bool) :
    ¬hits r (v.comp read a b t) := by
  rintro ⟨u,g,e⟩
  have k : u = ⟨v.s,v.addr,t,.complement,read,whole a,whole b⟩ := (Option.some.inj g).symm
  subst u
  exact outside r b h e

private theorem exempt (src t : ℕ) : ¬hits r (v.legalize src t) := by
  unfold Visit.legalize
  dsimp only
  split
  · rintro ⟨_,g,_⟩; contradiction
  split
  · rintro ⟨_,g,_⟩; contradiction
  split
  · exact spare _ r _ _ _ (by decide) _
  exact spare _ r _ _ _ ((show 8 ≤ 19 by decide).trans (Nat.le_add_right _ _)) _

private theorem setup_free (k t : ℕ) : ¬hits r (v.prepare k t) := by
  unfold Visit.prepare
  dsimp only
  split
  · apply exempt
  generalize t - (if k == 0 then 6*v.legalPeriod else 0) = u₀
  split
  · exact spare _ r _ _ _ (by decide) _
  split
  · rintro ⟨_,g,_⟩; contradiction
  split
  · exact spare _ r _ _ _ (Nat.le_add_right _ _) _
  rintro ⟨u,g,e⟩
  change some _ = some u at g
  obtain rfl := Option.some.inj g
  have z (b : Bool) : pin (.adjArgument b) ≠ dest r := by
    unfold dest Slot.vote
    cases b <;> simp [pin,Track.number] <;> omega
  exact z _ e

private theorem flags_free (t : ℕ) : ¬hits r (v.flags t) := by
  unfold Visit.flags
  dsimp only
  split
  · rintro ⟨_,g,_⟩; contradiction
  split
  · rintro ⟨_,g,_⟩; contradiction
  split <;> rintro ⟨u,g,e⟩ <;> change some _ = some u at g <;> obtain rfl := Option.some.inj g
  · exact outside r (Slot.flag (decide (4 ≤ t/(v.gap+v.code)))) (by unfold Slot.flag;omega) e
  exact outside r (Slot.flagCheck (t/(v.gap+v.code)%4)) (by unfold Slot.flagCheck;omega) e

theorem onlyResult (c : Clock) (h : hits r (v.compute c)) :
    c.round = r.val ∧ 3*c.unit+2 ≤ c.tick ∧ c.tick < 3*c.unit+2+v.code ∧
    (v.compute c).pending =
      some ⟨v.s,v.addr,c.tick-(3*c.unit+2),.result,false,.cpt,whole (Slot.vote r.val)⟩ := by
  unfold Visit.compute at h ⊢
  split
  · rw [ite_eq_left (by assumption)] at h
    rcases h with ⟨_,g,_⟩; contradiction
  rw [ite_eq_right (by assumption)] at h
  split
  · rw [ite_eq_left (by assumption)] at h
    split at h
    · exact (flags_free v r _ h).elim
    rcases h with ⟨_,g,_⟩; contradiction
  rw [ite_eq_right (by assumption)] at h
  split
  · rw [ite_eq_left (by assumption)] at h
    exact (setup_free v r _ _ h).elim
  rw [ite_eq_right (by assumption)] at h
  split
  · rename_i interval
    rw [ite_eq_left interval] at h
    obtain ⟨a,g,e⟩ := h
    change some _ = some a at g
    obtain rfl := Option.some.inj g
    change 2 * (5 + c.round) = 2 * (5 + r.val) at e
    have same : c.round = r.val := by omega
    exact ⟨same,interval.1,interval.2,by rw [same];rfl⟩
  rw [ite_eq_right (by assumption)] at h
  split at h
  · obtain ⟨a,g,e⟩ := h
    change some _ = some a at g
    obtain rfl := Option.some.inj g
    exact (outside r (Slot.work 15) (by decide) e).elim
  obtain ⟨_,g,_⟩ := h; contradiction


end
end Gacs.Paper.Uniform.Live.Systematic
