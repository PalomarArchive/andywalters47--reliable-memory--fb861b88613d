module

public import Gacs.Paper.Time19.PressureReachAge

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
variable {f : ℕ → ℕ}

def sizeAt (e : Round g) (c : ℤ) (i : Address e.j.s) (u : Time) :=
  (col e.j c i.val u).core.val.size.val

def reading (e : Round g) (c : ℤ) (i : Address e.j.s) (u : Time) :=
  (report (col e.j c i.val u).ends).val

theorem reading.mono (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (st : stands e c i u) (early : u ≤ b) : reading e c i u ≤ reading e c i b := by
  have last := clear.stay seed cap st early le_rfl
  have lo := (complete.mp (st.ready seed clear cap early)).2.count
  have hi := (complete.mp (last.ready seed clear cap le_rfl)).2.count
  have bound := growsWidth seed cap clear last le_rfl st early
  rw [←lo,←hi] at bound
  exact Int.ofNat_le.mp bound

theorem centerSize (seed : Seeded) (cap : b ≤ e.stop) (clear : steady e c b)
    (book : records e c b f) (st : stands e c i b) (mid : i.val = center e.j.s) :
    sizeAt e c i b ≤ reading e c i b := by
  suffices ∀ n : ℕ, ∀ t : Time, ⌊t⌋₊ = n → t ≤ b → stands e c i t →
      sizeAt e c i t ≤ reading e c i t from this _ b rfl le_rfl st
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t stamp upper live
    obtain ⟨q,older,lag,present,read,hist⟩ := previous (seed g e.j) (clear i t upper live).1
      (upper.trans cap) live.on
    change Follows (atCol e.j c i.val q) (col e.j c i.val t) at read
    have before : q ≤ t := le_self_add.trans lag
    rcases previousKind read (((installed g).present _ _).mp present) live.on with old|born
    · have was : stands e c i q := hist.stood live ⟨old,
        (congrArg Subtype.val (captured read old live.on).1).symm.trans live.addr⟩
      apply le_trans _ (reading.mono seed (upper.trans cap) (clear.earlier upper) was before)
      unfold sizeAt
      rw [(readout read old live.on).2.2.1]
      unfold sizeStep
      dsimp only
      split
      · exact le_rfl
      exact ih _ (older.trans_eq stamp) q rfl (before.trans upper) was
    rcases birthReach seed (upper.trans cap) (clear.earlier upper) live read born hist with
      ⟨_,zero⟩|⟨off,_⟩
    · rw [sizeAt,book.width upper live,zero,Stamp.series]
      exact (complete.mp (live.ready seed clear cap upper)).2.positive
    exact (off mid).elim

theorem records.before (book : records e c b f) (early : t ≤ b) : records e c t f :=
  fun _ h => book _ (h.trans early)

theorem sizeAt.eq (same : e.j.h (body e.j c i.val) q = e.j.h (body e.j c i.val) t) :
    sizeAt e c i q = sizeAt e c i t := by
  unfold sizeAt col Stage.data
  rw [same]

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
