module

public import Gacs.Paper.Time19.PressureRobustChild

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)
variable {g : Goal} {e : Round g}
variable {c : ℤ} {i k : Address e.j.s} {b q t u : Time} {r : Bool}

theorem robustParent (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (agree : ∀ t ≤ b, ¬atypical e c t) (st : stands e c i b) (close : closer e c i k r b)
    (prior : earlierPair e c i k r b) : datedAge e c k b ≤ datedAge e c i b + 1 := by
  obtain ⟨q,v,older,endAt,read,same,gap,_,now⟩ := switchView seed cap clear close.2.2.1
  have low := read.1.le.trans endAt
  by_cases old : stands e c i q
  · have prev := close.back seed clear cap st low old
    have layer := prior q older low old prev
    rcases hearTwice seed (low.trans cap) (clear.earlier low) prev.2.2.1 now read.2.2.2 with
      hold|⟨step,ready,u,look,atU,eq⟩
    · rw [datedAge.eq same]
      exact hold.trans_le (layer.2.trans (Nat.add_le_add_right (agesForward seed cap clear old low) _))
    have uq : u ≤ q := le_self_add.trans look.2.1
    have ub := uq.trans low
    by_cases early : stands e c i u
    · have earlier := prev.back seed (clear.earlier low) (low.trans cap) old uq early
      have prevStep := prior u ((Nat.floor_mono uq).trans_lt older) ub early earlier
      rw [datedAge.eq same]
      apply step.trans
      rcases oneMatch seed (low.trans cap) (clear.earlier low)
          (fun t ht => agree t (ht.trans low)) old prev
        (fun s o l => prior s (o.trans older) (l.trans low)) early look.2.1 look.2.2 with a|a
      · exact (ready.parent (clear.earlier low) (low.trans cap) prev old layer a).trans
          (Nat.add_le_add_right (agesForward seed cap clear old low) _)
      rw [←eq]
      exact (atU.parent (clear.earlier ub) (ub.trans cap) earlier early prevStep a).trans
        (Nat.add_le_add_right (agesForward seed cap clear early ub) _)
    have price : v ≤ u+5*e.j.s.high :=
      read.2.1.le.trans ((add_le_add_left look.2.2.le _).trans_eq (by ring))
    exact afterOpening seed cap clear st close ub early endAt price same gap
  have price : v ≤ q+5*e.j.s.high := read.2.1.le.trans (add_le_add_right
    (le_mul_of_one_le_left' (by norm_num)) _)
  exact afterOpening seed cap clear st close low old endAt price same gap

theorem robustPair : RobustPair := by
  intro seed g e c b cap clear agree i k r st close
  suffices ∀ n : ℕ, ∀ v : Time, ⌊v⌋₊ = n → v ≤ b → stands e c i v → closer e c i k r v →
      inStep e c i k v from this _ b rfl le_rfl st close
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v date hi now atV
    have prior : earlierPair e c i k r v :=
      fun t old lo => ih _ (old.trans_eq date) t rfl (lo.trans hi)
    have previous := clear.earlier hi
    have ok : ∀ t ≤ v, ¬atypical e c t := fun _ ht => agree _ (ht.trans hi)
    exact ⟨robustChild seed (hi.trans cap) previous ok now atV prior,
      robustParent seed (hi.trans cap) previous ok now atV prior⟩

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
