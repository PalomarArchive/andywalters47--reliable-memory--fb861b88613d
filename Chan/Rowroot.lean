module

public import Chan.Heal
public import Chan.Fitroot

/-! **The end cell of a standing row steers the arm.** While its age is in the work part and not below N+2, a row which stands has at its end k
everything the healed arm (`Land'.healed`) asks of the root. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {D : Design} {δ : ℝ} {j : Stage D δ} {o : ℤ} {lo hi b t : Time} {N : ℕ} {k : Bool}

/-- The end cell's place. -/
def endPlace (j : Stage D δ) (o : ℤ) (k : Bool) : ℤ := Nineteen.place j.s o (endIx j.s k)

theorem Run.steers (R : Run j o lo hi) (L : Law j.s j.M) (cell : L.cell = j.cell) (gap : j.s.compute ≤ growAt j.s)
    (lb : lo+4*j.M.P.upper ≤ b) (th : t ≤ hi)
    (a0 : ∀ q, lo ≤ q → q ≤ t → N+2 ≤ endAge j o k q) (a1 : ∀ q, lo ≤ q → q ≤ t → endAge j o k q ≤ j.s.compute)
    (cool : ∀ q, b ≤ q → q ≤ t → (j.data (endPlace j o k) q).core.val.frozen.val = 0)
    (safe : ∀ q, b ≤ q → q ≤ t → Fourteen.guard j.M j.h (pitchAt j.M (endPlace j o k) k 1) q true) :
    Steers L j.h (endPlace j o k) k (endAddr j.s k) N 0 b t := by
  have on := (end_on j.s k).1
  have en := (end_on j.s k).2.2
  have R0 : pitchAt j.M (endPlace j o k) k 0 = endPlace j o k := by unfold pitchAt; cases k <;> simp
  have gv := pitch_giver (M := j.M) (o := endPlace j o k) (k := k) 0
  have pos : 0 < j.M.P.upper := j.M.P.pos.trans_le j.M.P.ordered
  have three : lo+4*j.M.P.upper = lo+3*j.M.P.upper+j.M.P.upper := by ring
  have two : lo+3*j.M.P.upper = lo+2*j.M.P.upper+j.M.P.upper := by ring
  have lo2 : ∀ {q}, b ≤ q → lo+2*j.M.P.upper ≤ q := fun l => (by rw [three,two]; exact le_self_add.trans le_self_add : _ ≤ lo+4*j.M.P.upper).trans (lb.trans l)
  have lo0 : ∀ {q}, b ≤ q → lo ≤ q := fun l => le_self_add.trans (lo2 l)
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have written : ∀ q, b ≤ q → q ≤ t → Written (j.cell (j.h (endPlace j o k) q)) k := by
    intro q l u
    refine R.holds on (P := fun v => Written (j.cell v) k) (c := lo+3*j.M.P.upper) (e := t) le_self_add th
      (fun τ ct h sw => ?_) (by rw [← three]; exact lb.trans l) u
    obtain ⟨v,vl,vt,short,held,f⟩ := R.call on ((add_le_add le_rfl (le_mul_of_one_le_left zero_le (by norm_num))).trans ct.le) (h.trans th) sw
    have c : lo+2*j.M.P.upper ≤ v := (lt_of_add_lt_add_right (by rw [← two]; exact ct.trans short)).le
    exact (R.word gap c (vt.le.trans (h.trans th)) (by have := a0 v (le_self_add.trans c) (vt.le.trans h); omega)
      (a1 v (le_self_add.trans c) (vt.le.trans h)) _ f).2
  have mem : ∀ q, b ≤ q → q ≤ t → (j.data (endPlace j o k) q).kind = .member := fun q l u => R.mem (lo0 l) (u.trans th) on
  refine {
    ready := fun q l u => by
      rw [R0,cell]
      refine (written q l u).ready ?_ ?_ (a1 q (lo0 l) u)
      · change (j.data (endPlace j o k) q).kind.live
        rw [mem q l u]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
      · have := a0 q (lo0 l) u
        exact Nat.lt_of_lt_of_le (Nat.succ_pos _) this
    wish := fun q l u v _ made => by
      rw [R0] at made
      rw [cell]
      exact (R.word gap (lo2 l) (u.trans th) (by have := a0 q (lo0 l) u; omega) (a1 q (lo0 l) u) false (j.physical _ _ _ made)).2.raw
    fits := fun q l u on' => by
      have h := R.fits k (lo0 l) (u.trans th) (gv.trans R0) (safe q l u) on'
      have e : L.look j.h (pitchAt j.M (endPlace j o k) k (0+1)) q =
          j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h q) (pitchAt j.M (endPlace j o k) k (0+1)))) := by
        unfold Law.look; rw [cell]; rfl
      rw [e]; exact h
    body := fun q l u g => by
      rw [R0,data_eq,mem q l u] at g
      exact Kind.noConfusion g
    still := fun q l u _ => by rw [R0,data_eq]; exact cool q l u
    addr := fun q l u => by
      rw [R0,data_eq]
      have := R.addr (lo0 l) (u.trans th) on
      change ((j.data (endPlace j o k) q).core.val.addr.val:ℤ) = _ at this
      rw [this,en]; push_cast; ring
    old := fun q l u => by
      rw [R0,data_eq]
      exact a0 q (lo0 l) u
    chain := fun m m0 => absurd m0 (Nat.not_lt_zero _) }

end
end Gacs.Paper.SteadyBirth.Chan
