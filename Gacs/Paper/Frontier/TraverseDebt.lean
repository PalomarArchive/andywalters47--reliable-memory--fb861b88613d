module

public import Gacs.Paper.Frontier.TraverseRear

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {s : Level} {c : Ten.Input (S s)} {d : D s} {e : Edit s} {i : Bool}

def remain {p : ℕ} (d : Counter p) := if d.val = 0 then p+1 else d.val
def debt (v : D s) (i : Bool) (m : Option Bool) :=
  match m with
  | none => remain v.passive
  | some g => remain (v.growWait i g)

theorem less {p : ℕ} (pos : 0 < p) (w : Counter p) (no : w.val ≠ 1) :
    remain (waitStep true w).2 < remain w := by
  by_cases z : w.val = 0
  · simp [remain,waitStep,z,loaded,pos.ne']
  simp only [remain,waitStep,Bool.not_true,Bool.false_or,decide_eq_true_eq,
    ite_eq_right z,ite_eq_right no]
  rw [ite_eq_right (show w.val-1 ≠ 0 by omega)]
  omega

def bill (c : Ten.Input (S s)) (i : Bool) (m : Option Bool) :=
  match m with
  | none => Seventeen.offer (read c) i
  | some g => extRequest c i g

theorem paidMember (act : Follows c d) (l : c.center.2.kind = .latent)
    (h : d.kind = .latent) (can : able (c.side i).2 i)
    (o : Seventeen.offer (read c) i) :
    debt d i none < debt c.center.2 i none := by
  have auth : c.adjacent i = true ∨ clears c :=
    or_iff_not_imp_left.mpr fun no => ⟨i,Bool.eq_false_iff.mpr no,can⟩
  have write : change c = takeMember c i o := by
    rw [change,ite_eq_right (by simp [l]),ite_eq_left l,dormant_winner c l i o auth]
  have k := act.kind.symm.trans h
  have off : d.kind ≠ .vac := by simp [h]
  obtain ⟨q,rfl⟩ := act.on off
  have out : (put (assembled c (change c)) q).passive = (change c).passive := by
    rw [put_passive];rfl
  change remain _ < remain c.center.2.passive
  rw [out,write]
  rw [write] at k
  unfold takeMember at k ⊢
  split_ifs at k ⊢
  · exact False.elim (Kind.noConfusion (show Kind.germ = .latent from k))
  · exact False.elim (Kind.noConfusion (show Kind.member = .latent from k))
  · exact less (by decide : 0 < p₁) _ (by assumption)
  exact False.elim (Kind.noConfusion (show Kind.vac = .latent from k))

theorem receiveNow (k : Kind) (live : k.live) :
    (receive c i k (germStart c)).kind = .vac ∨
    (receive c i k (germStart c)).kind.live := by
  unfold receive
  split
  · split
    · dsimp only
      split
      · exact .inr live
      exact .inr (by decide : Kind.germ.live)
    exact .inr (by decide : Kind.germ.live)
  exact .inl rfl

theorem unpaid (can : ∀ b, (c.side b).2.kind.live → able (c.side b).2 b)
    (l : c.center.2.kind = .latent) (h : (change c).kind = .latent)
    (clean : Pure c) : (prefer c).kind = .latent := by
  rw [change,ite_eq_right (by simp [l]),ite_eq_left l,dormant] at h
  by_cases vac : (prefer c).kind = .vac
  · have w : Wake c (prefer c) := by
      unfold prefer
      split
      · apply take_wake
      split
      · apply take_wake
      exact other_wake c clean
    obtain ⟨b,on,f⟩ := sleeper_erased c l w vac
    rw [ite_eq_left vac,ite_eq_left (show clears c from ⟨b,f,can b on⟩)] at h
    split at h
    · exact False.elim (Kind.noConfusion (show Kind.germ = .latent from h))
    exact h
  rwa [ite_eq_right vac] at h

end Traverse

end
end Gacs.Paper.Frontier
