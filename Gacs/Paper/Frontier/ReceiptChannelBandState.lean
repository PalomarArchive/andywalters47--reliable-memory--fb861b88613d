module

public import Gacs.Paper.Frontier.ReceiptChannelBandLift

/-! §19.4. A real age report outside the eligible interval stays ineligible after encoding. A changed report renews the lease even if a prior lease was stale. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Gacs.Paper.Uniform Live Live.Access
open Fourteen Fifteen Seventeen Stage Stage.Ballot Stage.Pending
open Live.Mail Live.Mail.Drain ClearLine
open Loading Loading.Post Reserve Reserve.Mouth Caller.Field
namespace Channel
set_option maxRecDepth 3200
variable {s : Level} {v : Ten.Input View} {α β n : ℕ} {d : Bool} {except : Option ℕ}

def Cold (s : Level) (z : Option ℕ) := ∀ α, z = some α → outside s α ∧ α < s.U

def Guarded (s : Level) (n : ℕ) (except : Option ℕ) (z : Heard) :=
  z.age.isSome = true ∧ Cold s z.age ∧ (n < z.atAge + Live.quiet s ∨ except = z.age)

def Lease (s : Level) (n : ℕ) (d : Bool) (except : Option ℕ) (z : Latch) :=
  z.receiving = true → Guarded s n except (z.port d)

theorem coldAge {a : Option ℕ} (ok : Cold s a) : a.map (Post.rawAge s) = a := by
  cases a with
  | none => rfl
  | some x => rw [Option.map_some,Post.storedAge (Store.holds s x (ok x rfl).2)]

theorem renewal (pre : v.center.head.age < s.compute) (ok : (Store.latch s).ok v.center.old.latch)
    (live : v.center.old.latch.receiving = true → Guarded s n except (Post.accepts s v d)) :
    Lease s n d except (Post.snapshot s v) := by
  intro openAt
  obtain ⟨prev,e⟩ := Post.entered pre openAt
  have clock := (Post.incomingStatus pre ok openAt d).2.1
  obtain ⟨present,valid,paid⟩ := live prev
  have value : ((Post.snapshot s v).port d).age = (Post.accepts s v d).age := by
    rw [e,Post.retainedAge]; exact coldAge valid
  unfold Guarded
  rw [clock,value]
  exact ⟨present,valid,paid⟩

theorem sameAge (hit : (Post.offer s v d).age = some α) :
    (Post.accepts s v d).age = some α := by
  unfold Post.accepts Heard.accept
  rw [hit]
  simp only [Option.isSome_some,Bool.true_and,bne_iff_ne]
  split <;> grind

variable (pre : v.center.head.age < s.compute) (ok : (Store.latch s).ok v.center.old.latch)

include pre ok

theorem beginLease (hit : (Post.offer s v d).age = some α)
    (safe : Cold s (Post.offer s v d).age) : Lease s n d (some α) (Post.snapshot s v) := by
  apply renewal pre ok
  intro _
  unfold Guarded
  rw [sameAge hit]
  exact ⟨rfl,hit ▸ safe,.inr rfl⟩

theorem keepLease (old : Lease s n d except v.center.old.latch)
    (recent : n < v.center.head.age + Live.quiet s) (cold : Cold s (Post.offer s v d).age) :
    Lease s n d except (Post.snapshot s v) := by
  apply renewal pre ok
  intro prior
  obtain ⟨present,valid,paid⟩ := old prior
  by_cases e : (Post.offer s v d).age.isSome && (Post.offer s v d).age != (v.center.old.latch.port d).age
  · have has := (Bool.and_eq_true _ _).mp e
    simp only [Guarded,Post.accepts,Heard.accept,e,ite_true]
    exact ⟨has.1,cold,.inl recent⟩
  simp only [Guarded,Post.accepts,Heard.accept,ite_eq_right e]
  exact ⟨present,valid,paid⟩

theorem finishLease (old : Lease s n d (some α) v.center.old.latch)
    (recent : n < v.center.head.age + Live.quiet s) (cold : Cold s (Post.offer s v d).age)
    (hit : (Post.offer s v d).age = some β) (distinct : α ≠ β) :
    Lease s n d none (Post.snapshot s v) := by
  apply renewal pre ok
  intro prior
  obtain ⟨_,_,paid⟩ := old prior
  unfold Guarded
  rw [sameAge hit]
  refine ⟨rfl,hit ▸ cold,.inl ?_⟩
  by_cases h : (v.center.old.latch.port d).age = some β
  · have active := paid.resolve_right fun eq => distinct (Option.some.inj (eq.trans h))
    simpa [Post.accepts,Heard.accept,hit,h] using active
  simpa [Post.accepts,Heard.accept,hit,Ne.symm h] using recent

end Channel

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

