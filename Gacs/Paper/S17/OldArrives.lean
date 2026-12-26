module

public import Gacs.Paper.S17.NoFreshSide

/-! G → §16.1. Direct, unhurt cover of a disputed coordinate from a displaced old nonmember. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {j : Bool}

set_option maxRecDepth 4096 in
/-- Every displaced live old nonmember supplies the correct
earlier coordinate. The actual age-zero contact from the
previous alternative has been eliminated by the terminal
service bound, in either geometric direction. -/
theorem Approach.occupies (law : Table A) (orders : germOrders A)
    (clock : LastClock A) (kill : Purging A)
    (scan : ∀ z, 25*|z-y| ≤ (s.next.B:ℤ) → Column A z a b)
    (seen : ∀ z, 25*|z-y| ≤ (s.next.B:ℤ) → ∀ v ∈ Set.Icc a b, viewed A z v)
    (window : b ≤ a+reachSpan s)
    (route : Approach A o x y t j i)
    (cost : 25*i ≤ s.Q)
    (stock : Mature (atCell A ⟨x,t⟩) m)
    (limit : m+1203*i ≤ lossJ s)
    (past : a+s.high < u) (wait : u+oldLag s i ≤ t) (before : t ≤ b) :
    (atCell A ⟨y,u⟩).kind.live ∧ Twelve.colony y (atCell A ⟨y,u⟩).toHead = o := by
  induction i generalizing m x t with
  | zero =>
    have eq : y = x := by simpa using route.reach
    subst x
    have c := (scan y (by simp)).short before
    have alive := c.old_unbroken law orders (before.trans window) stock (by omega)
    rw [←c.high] at past
    have p := c.preserved law alive past (le_self_add.trans wait) le_rfl
      (show presentResidue A y t (residue A y t) from ⟨stock.live,rfl⟩)
    exact ⟨p.1,by unfold Twelve.colony; rw [p.2]; exact route.base⟩
  | succ i ih =>
    have pos := Frontier.inspect cost route.dist.le
    have c := (scan x pos).short before
    obtain ⟨w,warm,eq⟩ := old_lag ((add_lt_add_left past _).trans_le wait)
    have earlier : a+A.M.P.upper < w := by rw [c.high]; exact le_self_add.trans_lt warm
    obtain ⟨v,r,_,old,step⟩ := c.next_stock law orders clock kill (before.trans window)
      stock (by omega) route.internal earlier eq
      (fun v q => seen x pos v ⟨le_self_add.trans (earlier.le.trans q.1),q.2.trans before⟩)
    have price : oldLag s (i+1) = oldLag s i+533*s.high := by simp [oldLag,add_mul]
    rw [price,←add_assoc] at wait
    have paid : u+oldLag s i ≤ w := le_of_add_le_add_right (wait.trans eq.ge)
    exact ih (route.next c.width step) (by omega) old (by omega) (paid.trans r.1)
      (r.2.trans before)

end
end Gacs.Paper.Seventeen.Locus
