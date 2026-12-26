module

public import Gacs.Paper.Uniform.LiveEntryBank

/-! §19.11. Phase-local exclusion on the real wide writes. The
copy route, both snapshots, issued work and guarded outgoing mail
are visible. No clean assumption on the old inboxes. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic.ReadBack
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Repair Recover
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z : ℕ}


variable {ok : ℕ → Prop} {q : Task} {L : Place} {f : ℕ → Act}

def Leaves (o : Orders) (ok : ℕ → Prop) (s : Level) :=
  quietPort o (.stack s.next.P) ∧
  ∀ k, k < 29 → ok k → quietPort o (.bank (low k))

def Excludes (s : Level) (q : Task) (ok : ℕ → Prop) :=
  ∀ (o : Orders), o.put = none → o.get = none →
    (∀ k, k < 29 → Mail.code o k false = Mail.idle) →
    ∀ (i : Ten.Input View) (b : Bool),
      Leaves (Live.merge (carrying s.next i q.leg (q.assign o) b).2
        ((q.pending.map wires).getD {}).wide) ok s

theorem fromLocal (code : installs q f)
    (keep : ∀ k, k < 29 → ok k → f k = .keep) : Excludes s q ok := by
  intro o l r w i b
  rw [code.1,carrying_none]
  have h := code.2 o l r
  refine ⟨h.2.1,fun k a g => ⟨by simp [h.1],?_⟩⟩
  exact (h.2.2 k (w k a)).trans (by rw [keep _ a g];rfl)

theorem vacated (s : Level) (ok : ℕ → Prop) : Excludes s blank ok :=
  fromLocal installs_idle (fun _ _ _ => rfl)

theorem legAway {leg : Option Leg}
    (t : ∀ l, leg = some l → Allocated s l.route.dst.place ∧
      l.route.dst.place ≠ .stack s.next.P ∧ ∀ k, k < 29 → ok k → .bank (low k) ≠ l.route.dst.place) :
    Excludes s (Live.copy leg) ok := by
  intro o l r w i b
  have own : Leaves o ok s :=
    ⟨r,fun k u _ => ⟨by simp [l],w k u⟩⟩
  cases leg with
  | none => exact own
  | some z =>
    obtain ⟨alloc,stack,off⟩ := t z rfl
    cases b
    · exact own
    exact ⟨own.1.step (l:=z) (s:=s) rfl alloc stack.symm _,
      fun k u a => (own.2 k u a).step (l:=z) (lowerAvailable _ u) alloc (off k u a) _⟩

theorem singleLane (s : Level) (a b y z t : ℕ) (bound : b < 29) (avoid : ∀ k, k < 29 → ok k → k ≠ b) :
    Excludes s (Live.copy (transferOne s.next a (low b) y z (Live.span s.next) t)) ok := by
  apply legAway
  intro l h
  let c : Copy := ⟨lane a y,lane (low b) z,Live.span s.next⟩
  have direct : c.direct = true := by simp [c,Copy.direct,lane,Place.w]
  change c.run s.next t = some l at h
  rw [Copy.run] at h
  split at h
  · contradiction
  rw [Copy.route,ite_eq_left direct] at h
  split at h
  · contradiction
  simp only [Option.map_some,Option.some.injEq] at h
  subst l
  refine ⟨lowerAvailable s bound,by simp [c,lane],?_⟩
  intro k u e
  simp only [c,lane,low,Place.bank.injEq,Mail.equality,ne_eq]
  exact fun o => avoid k u e o.1


end
end Gacs.Paper.Uniform.Live.Systematic.ReadBack
