module

public import Barrier21.Spread

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Barrier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Gap15 Seventeen Seventeen.Locus
open Stage Stage.Doom WorkBand WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Damage
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 6000
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {s : Level}
    {a b c d h l p q r t u v w z : Time} {m n i k : ℕ} {e : j.New} {D : Bool}

/-- Rewind only the untouched column. No claim about the rest of
the row at any date after the strike is made. -/
theorem back (clean : Quiet j.s j.L j.h x a v) (ready : 2*j.s.high ≤ a)
    (old : Stock j o x t m) (cost : m+stepCost j.s ≤ lossJ j.s)
    (lo : a+2*j.s.high ≤ u) (ut : u ≤ t) (tv : t ≤ v) (step : t ≤ u+stride j.s) :
    Stock j o x u (m+stepCost j.s) := by
  obtain ⟨p,eq⟩ := exists_add_of_le (le_add_self.trans lo)
  rw [add_comm] at eq
  have ap := le_of_add_le_add_right (lo.trans eq.le)
  have past : p+j.s.high < u := by
    rw [eq,two_mul]
    exact add_lt_add_right (lt_add_of_pos_right _ (positive j.s)) _
  have short : t ≤ p+reachSpan j.s := by
    rw [eq,add_assoc] at step
    exact step.trans (add_le_add_right (stride_room j.s) _)
  have q := clean.inside ap tv
  have col := j.quiet_column q (ready.trans ap)
  have bank := Splice.rewind (j.table (funds j)) j.orders col
    (fun _ date => j.quiet_see q (ready.trans ap) date.1 date.2)
    short old.home old.old cost le_rfl le_rfl
  obtain ⟨_,base,⟨hold⟩⟩ := bank u past ut
  have prior := hold.older_role (j.table (funds j)) old.old
  have charge : hold.n ≤ stepCost j.s := hold.charges
  exact ⟨base,prior.live,prior.former,prior.age.trans
    (Nat.add_le_add_left (Nat.add_le_add_left charge m) _)⟩

theorem rewind (clean : Quiet j.s j.L j.h x a v) (ready : 2*j.s.high ≤ a)
    (eq : a+2*j.s.high = b)
    (n : ℕ) (old : Stock j o x t m) (cost : m+n*stepCost j.s ≤ 201*stepCost j.s)
    (lo : b ≤ t) (tv : t ≤ v) (limit : t ≤ b+(n:Time)*stride j.s) :
    Stock j o x b (m+n*stepCost j.s) := by
  induction n generalizing m t with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at limit ⊢
    exact (lo.antisymm limit).symm ▸ old
  | succ n ih =>
    rw [Nat.succ_mul] at cost ⊢
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc] at limit
    have pay : m+stepCost j.s ≤ lossJ j.s := by have := Damage.capacity j.s;omega
    have enough : m+stepCost j.s+n*stepCost j.s ≤ 201*stepCost j.s := by omega
    obtain ⟨u,low,before,one,rest⟩ :
        ∃ u, b ≤ u ∧ u ≤ t ∧ t ≤ u+stride j.s ∧ u ≤ b+(n:Time)*stride j.s := by
      rcases le_or_gt t (b+stride j.s) with early|later
      · exact ⟨_,le_rfl,lo,early,le_self_add⟩
      obtain ⟨u,date⟩ := exists_add_of_le (le_add_self.trans later.le)
      rw [add_comm] at date
      exact ⟨u,le_of_add_le_add_right (later.le.trans date.le),le_self_add.trans date.ge,
        date.le,le_of_add_le_add_right (date.ge.trans limit)⟩
    have previous := back clean ready old pay (eq.le.trans low) before tv one
    rw [show m+(n*stepCost j.s+stepCost j.s) =
      m+stepCost j.s+n*stepCost j.s by omega]
    exact ih previous enough low (before.trans tv) rest

structure Protected (j : MachineStage g) (o : ℤ) (D : Bool) (a b v : Time) : Prop where
  floor : 2*j.s.high ≤ a
  eq : a+2*j.s.high = b
  clear : ∀ i ≤ 120, Quiet j.s j.L j.h ((corridor j.s o D).place i) a v
  row : members j.r j.h o b

theorem Collapse.protected (h₀ : Collapse j o c r v l b)
    (cluster : Cluster j o c v X h) (side : ClearSide j o X D) :
    ∃ a, Protected j o D a b v := by
  have low := h₀.floor
  rw [show 4*j.s.high = 2*j.s.high+2*j.s.high by ring] at low
  obtain ⟨a,eq⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at eq
  refine ⟨a,le_of_add_le_add_right (low.trans eq.le),eq.symm,?_,h₀.closed.row.1⟩
  intro i on
  obtain ⟨k,site,_,place⟩ := corridor_site j o D on
  have near := side i on
  rw [place] at near ⊢
  exact cluster.columns eq.symm h₀.before.le k site near

theorem Protected.none (quiet : Protected j o D a b v) (on : i ≤ 120)
    (bt : b ≤ t) (tv : t ≤ v) (hi : t ≤ traceEnd j.s b)
    (old : Stock j o ((corridor j.s o D).place i) t (stepCost j.s)) : False := by
  have limit : t ≤ b+(200:Time)*stride j.s := by
    unfold stride
    rw [show (200:Time)*(5000000*halfRead j.s) = 1000000000*halfRead j.s by ring]
    exact hi
  have prior := rewind (quiet.clear i on) quiet.floor quiet.eq 200 old (by omega)
    bt tv (by simpa using limit)
  obtain ⟨k,site,_,place⟩ := corridor_site j o D on
  rw [place] at prior
  exact prior.old.former (quiet.row.2.2 k site).2

end
end Gacs.Paper.Frontier.Cradle.Glass.Barrier
