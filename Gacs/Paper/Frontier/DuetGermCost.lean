module

public import Gacs.Paper.Time19.PressureRipeRangeGerm
public import Gacs.Paper.Time19.PressureInbound
public import Gacs.Paper.Time19.PressureRipeRangePrice
public import Gacs.Paper.Frontier.DuetGermPast

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
open Control
open Ten (Input)
set_option maxRecDepth 4096
set_option maxHeartbeats 750000
noncomputable section

open Time19.Chase Time19.Chase.Pressure Time19.Chase.Pressure.Ripe
open Seventeen.Locus Gap15 Cradle Cradle.Glass Ribbon
variable {g : Goal} {j : MachineStage g} {o c x : ℤ} {v t q r : Time}

def InternalCost (j : MachineStage g) (o : ℤ) (t : Time) :=
  ∀ i : Address j.s, innerAddr j.s i.val → (col j (axis j o) i.val t).kind = .germ →
    (col j (axis j o) i.val t).core.val.addr = i → (ticksAt (col j (axis j o) i.val t):Time)*j.s.low ≤ t

theorem InternalCost.step (start : j.startBirth) (dry : Dry (g:=g) j o v)
    (endAt : t ≤ v) (early : q ≤ t) (delay : r+j.s.low ≤ t)
    (atQ : InternalCost (g:=g) j o q) (atR : InternalCost (g:=g) j o r) {i : Address j.s} (inside : innerAddr j.s i.val)
    (same : col j (axis j o) i.val q = col j (axis j o) i.val r) (on : j.present (Pressure.body j (axis j o) i.val) q)
    (act : Follows (atCol j (axis j o) i.val q) (col j (axis j o) i.val t))
    (live : (col j (axis j o) i.val t).kind = .germ) (addr : (col j (axis j o) i.val t).core.val.addr = i) :
    (ticksAt (col j (axis j o) i.val t):Time)*j.s.low ≤ t := by
  rcases previousKind act (((Assembly.receiver.design g).present _ _).mp on) live with old|born
  · have label : (col j (axis j o) i.val q).core.val.addr = i := (captured act old live).1.symm.trans addr
    have paid := atR i inside (same ▸ (show (col j (axis j o) i.val q).kind = .germ from old)) (same ▸ label)
    rw [←same] at paid
    have charge : ticksAt (col j (axis j o) i.val t) ≤ ticksAt (col j (axis j o) i.val q) + 1 := tickPrice act old live
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr charge) zero_le).trans ?_
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (add_le_add_left paid _).trans delay
  have reset : (col j (axis j o) i.val t).marchWait.val = p₁ := congrArg Fin.val (latentBoth act born live).2
  rw [ticksAt,reset,Nat.sub_self,Nat.add_zero]
  let u := atCol j (axis j o) i.val q
  rcases act.germ born live with fresh|⟨d,b,terms,src,pos,copy⟩
  · have zero : (col j (axis j o) i.val t).core.val.age.val = 0 := congrArg (fun x => x.age.val) fresh
    rw [zero,Nat.mul_zero,Nat.cast_zero,zero_mul]
    exact zero_le
  let k := (u.side d).2.core.val.addr
  have label : (col j (axis j o) i.val t).core.val.addr = b := congrArg (fun x => x.addr) copy
  have place : k.val = i.val+sign d := by rw [←addr,label];exact pos
  have see := ((animate_iff _ _).mp terms.2).2.2
  have atK := sameRootSide (i:=i) (j:=j) (c:=axis j o) (r:=d) (q:=q) see place
  change col j (axis j o) k.val q = (u.side d).2 at atK
  have germ : (col j (axis j o) k.val q).kind = .germ := by rw [atK];exact src
  have good : innerAddr j.s k.val := by
    have near : -1 ≤ k.val ∧ k.val ≤ j.s.Q := by
      unfold innerAddr at inside
      cases d <;> simp [sign] at place <;> omega
    obtain ⟨_,_,_,_,_,_,_,_,step⟩ :=
      priorPaid start dry (early.trans endAt) (i:=k) near (by rw [germ];decide)
    have go : outward (col j (axis j o) i.val t).core.val (!d) := by
      apply inwardStep step germ (r:=d)
      · change (col j (axis j o) k.val q).sprout.wish (!d) = .germ
        rw [atK];exact terms.1.2.2
      change (col j (axis j o) k.val q).core.val.addr.val = _
      rw [atK,addr];exact place
    unfold outward at go
    rw [addr] at go
    unfold innerAddr at inside ⊢
    exact (show ∀ (n : ℕ) (a b : ℤ) (r : Bool), 0 ≤ a ∧ a < n →
      b = a + sign r → (if !r then (n:ℤ)/2 < a else a < (n:ℤ)/2) →
      0 ≤ b ∧ b < n by
        intro n a b r good step side
        cases r <;> simp [sign] at step side <;> omega) j.s.Q _ _ _ inside place go
  have back := atQ k good (by rw [atK];exact src) (by rw [atK])
  rw [atK,ticksAt] at back
  have age : (col j (axis j o) i.val t).core.val.age = (u.side d).2.core.val.age :=
    congrArg (fun x => x.age) copy
  rw [age]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) zero_le).trans
    (back.trans early)

theorem withinBody (start : j.startBirth) (dry : Dry (g:=g) j o t) : InternalCost (g:=g) j o t := by
  suffices ∀ m : ℕ, ∀ v : Time, ⌊v⌋₊ = m →
      v ≤ t → InternalCost (g:=g) j o v from this _ t rfl le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v date paid i inside live addr
    have ok : (col j (axis j o) i.val v).kind.live := by rw [live];decide
    obtain ⟨q,r,older,lag,rq,delay,same,on,act⟩ := priorPaid start dry paid (i:=i)
      ⟨(by exact (by decide : (-1:ℤ) ≤ 0).trans inside.1),inside.2.le⟩ ok
    have early : q ≤ v := le_self_add.trans lag
    have atQ := ih _ (older.trans_eq date) q rfl (early.trans paid)
    have atR := ih _ ((Nat.floor_mono rq.le).trans_lt (older.trans_eq date)) r rfl
      (rq.le.trans (early.trans paid))
    exact atQ.step start dry paid early delay atR inside same on act live addr


end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter.Duet.FirstInk

