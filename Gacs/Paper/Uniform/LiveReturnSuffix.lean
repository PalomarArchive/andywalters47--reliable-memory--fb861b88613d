module

public import Gacs.Paper.Uniform.LiveReturnOutput
public import Gacs.Paper.Uniform.LiveFirstFinish

/-! §19.11–12. After restore only the display unloads and
idle suffix remain in Process. Neither direct nor buffered legs
write any stack position there. This includes a final active age
immediately before Grow. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {g : TableAt} {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}
    {r r₀ r₁ n₀ n₁ n₂ : ℕ} {y : Wave.Triple s}

theorem unloadDest (s : Level) (q b z part : ℕ) (g : 4 < b ∧ b < 29) :
    ∃ k < 60, low Slot.hold < k ∧ (unload s q b z part).dst.place = .bank k := by
  have lowBound : low b < 60 := by simp [low,Slot.box];omega
  have highBound : high b < 60 := by simp [high,Slot.box];omega
  unfold unload
  dsimp only
  split
  · exact ⟨_,lowBound,by unfold low Slot.hold Slot.box;omega,rfl⟩
  exact ⟨_,highBound,by simp [low,high,Slot.hold,Slot.box];omega,rfl⟩

theorem viaDest {c : Copy} {l : Leg} (s : Level)
    (bound : ∃ k < 60, low Slot.hold < k ∧ c.dst.place = .bank k) (e : c.run s t = some l) :
    ∃ k < 60, low Slot.hold < k ∧ l.route.dst.place = .bank k := by
  rw [Copy.run] at e
  split at e
  · contradiction
  rw [Copy.route] at e
  split at e
  · split at e
    · contradiction
    cases e
    exact bound
  dsimp only at e
  split at e
  · cases e
    exact bound
  cases e
  exact ⟨Slot.box Slot.buffer false,by decide,by decide,rfl⟩

theorem onlyUnload (s : Level) (q b z age : ℕ) (g : 4 < b ∧ b < 29) :
    Excludes s (Live.copy (spread s.next q b z age false)) (fun k => k = Slot.hold) := by
  apply legAway
  intro l e
  unfold spread at e
  dsimp only at e
  split at e
  · contradiction
  obtain ⟨k,h,r,a⟩ := viaDest s.next (unloadDest s.next q b z (age/(20*s.next.Q)) g) e
  rw [a]
  exact ⟨h,by simp,fun _ _ eq e => r.ne (eq ▸ Place.bank.inj e)⟩

theorem lastAction (u : Visit) {w ℓ : ℕ} (c : Command u.s w ℓ)
    (e : afterRestore u ≤ t) : u.after c t = u.displays (t-afterRestore u) := by
  unfold afterRestore restoreAt resumeAt commitAt endPass at *
  unfold Visit.after
  dsimp only
  split_ifs <;> first | omega | (congr 1;omega)

theorem noReload (e : finishAt s p ≤ n) :
    Excludes s (issuedAt v y i n) (fun k => k = Slot.hold) := by
  let l := n-done s p
  have b : afterRestore (visitAt p s i) ≤ l := by
    change afterRestore (bench p s) ≤ _
    unfold finishAt at e
    unfold l;omega
  have eq : n=done s p+l := by unfold l;unfold finishAt at e;omega
  rw [eq,actual]
  unfold agenda
  erw [lastAction _ _ b]
  unfold Visit.displays
  split
  · exact onlyUnload s _ _ _ _ (by unfold Slot.temp;have := Bool.toNat_le (decide (60*(visitAt p s i).s.Q ≤ l-afterRestore (visitAt p s i)));omega)
  exact vacated _ _


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
