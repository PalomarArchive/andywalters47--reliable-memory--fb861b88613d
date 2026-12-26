module

public import Gacs.Paper.Uniform.LiveEffects23
public import Gacs.Paper.Uniform.LiveLocalClock

/-! Signal E on the clean line. The donor end lights its own lane as soon as its
age is safe, and the light crosses into the next colony one cell per row. After
Q+2 rows every receiver hears the lane that feeds it. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live

private theorem Digits.half {α : Type} (d : Digits α) (x : Bool → α) (k : Bool) :
    d.pair.get (d.pair.put x) k = d.get (d.put (x k)) := by
  simp only [Digits.pair,Digits.via,Digits.components]
  cases k <;> rfl

/-- The two latch bits the receiver uses survive a store with no side condition. -/
theorem Store.bits_back (s : Twelve.Level) (a : Panel) (m : Memory) :
    (load s a (store s m)).latch.receiving = m.latch.receiving ∧
    ∀ j, ((load s a (store s m)).latch.port j).adj = (m.latch.port j).adj := by
  rw [load,Nat.mod_eq_of_lt (fits s m)]
  simp only [store,format,Digits.components,strip,replace,latch,Digits.via,Digits.half]
  refine ⟨Digits.flag.read _ trivial,fun j => ?_⟩
  simp only [heard,Digits.via,Digits.components]
  exact Digits.flag.read _ trivial

namespace Desk.Wave.Line23
open Twelve Seventeen Template Access Mail
open scoped Classical Template.Eval
noncomputable section

variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s} {n : ℕ}

theorem same_true (ck : Clocked v d n) (ck' : Clocked v d (n+1)) (y : ℤ) :
    Access.same (d.site v 0 n y).blur = true := by
  have next := LocalCopy.selected (x:=0) (i:=y) ck
  have b := Seed.member ck' 0 y
  have a := (ck' (0+y)).site
  have o := (ck (0+y)).site
  change (d.site v 0 (n+1) y).data.center.2.1.core.val.addr.val = _ at a
  erw [next,Control.put_kind] at b
  erw [next,Control.put_core] at a
  have old : (d.site v 0 n y).blur.seen.center.2.core.val.addr.val = Turn.seat s.next (0+y) := o
  unfold Access.same
  rw [decide_eq_true_eq]
  refine ⟨?_,?_⟩
  · erw [b]; decide
  exact a.trans old.symm

/-- The stored light of a lane is exactly the light the call computed. -/
theorem lit_next (ck : Clocked v d n) {job : Wave.Triple s} (fee : Funded v (task job))
    (md : p.mode = .guarded) (y : ℤ) (k l : Bool) :
    Sign23.lit (d.port v 0 (n+1) y).center k l =
      Sign23.bit s.next (d.port v 0 n y) (Access.same (d.site v 0 n y).blur) k l := by
  obtain ⟨z,w⟩ := written ck fee 0 y
  have e := call_rack md (d.site v 0 n y).blur k l .age
  have ok := written_ok (s:=s.next) (d.port v 0 n y) k l (age_lt ck 0 y)
    (fun l f => memo_dated v d 0 n y k l f)
    (fun l f => by
      rw [Drainage.portSide ck]
      exact memo_dated v d 0 n _ k l f) .age
    (Sign23.bit s.next (d.port v 0 n y) (Access.same (d.site v 0 n y).blur) k l)
  have e' : (p.call (d.site v 0 n y).blur).effect.mail.rack k l .age = _ := e
  change ((d.memo v 0 (n+1) y).rack k l .age).any Stamp.adj = _
  rw [w,Store.stamp _ _ _ _ _ _ (by rw [e']; exact ok),e']
  have some_ : ∃ a, Pace23.writeback (Pace23.atLevel s.next) (d.port v 0 n y) k l
      (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l) .age = some a := by
    have q := (stages s.next).1
    have clk : ∃ f, (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l).clock =
        Pace23.marker (d.port v 0 n y).center.here ((d.port v 0 n y).center.mail k l .age) f := by
      unfold Pace23.step
      dsimp only
      split <;> exact ⟨_,rfl⟩
    obtain ⟨f,cf⟩ := clk
    refine ⟨Pace23.marker (d.port v 0 n y).center.here ((d.port v 0 n y).center.mail k l .age) f,?_⟩
    change ageSeal s.next .age l (d.port v 0 n y).center.here .guarded
      (fence s.next .guarded (some (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l).clock)) = _
    rw [cf]
    have ix : indexed s.next
        (Pace23.marker (d.port v 0 n y).center.here ((d.port v 0 n y).center.mail k l .age) f) := by
      refine ⟨rfl,?_⟩
      change (if f then 2 else Pace23.rest ((d.port v 0 n y).center.mail k l .age)-1) < s.next.Q
      have : Pace23.rest ((d.port v 0 n y).center.mail k l .age) ≤ 2 := min_le_left _ _
      split <;> omega
    rw [show fence s.next .guarded (some _) = some _ from ite_eq_left ix]
    unfold ageSeal
    dsimp only
    split
    · exact ite_eq_left ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
    rfl
  obtain ⟨a,ea⟩ := some_
  change (Sign23.stampIt (Sign23.bit s.next (d.port v 0 n y) (Access.same (d.site v 0 n y).blur) k l) .age
    (Pace23.writeback (Pace23.atLevel s.next) (d.port v 0 n y) k l
      (Pace23.step (Pace23.atLevel s.next) (d.port v 0 n y) k l) .age)).any Stamp.adj = _
  rw [ea]
  rfl

theorem coord_place (s : Level) (k : Bool) (i : ℤ) : Sign23.coord s k (Mail.place s k i) = i := by
  cases k <;> simp [Sign23.coord,Mail.place]

section light
variable {x : ℤ} {k : Bool} (root : Turn.seat s.next x = 0) {A B : ℕ}
    (clock : ∀ n, A ≤ n → n ≤ B → Clocked v d n)
    {job : Wave.Triple s} (fee : Funded v (task job)) (md : p.mode = .guarded)
    (calm : ∀ n, A ≤ n → n < B → ∀ y, safe s.next (some (d.port v 0 n y).center.here.age) = true)
include root clock fee md calm

/-- The donor end of the colony behind is lit from the second row on. -/
theorem lit_donor (n : ℕ) (a : A < n) (b : n ≤ B) :
    Sign23.lit (d.port v 0 n (spot s.next x k (s.next.Q-1))).center k false = true := by
  obtain ⟨n,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  have ck := clock n (by omega) (by omega)
  have q := (stages s.next).1
  obtain ⟨ad,me,li,-,-⟩ := cell (k:=k) (i:=s.next.Q-1) root ck (by omega)
  rw [ite_eq_left (by omega)] at ad
  have c : Sign23.coord s.next k (d.port v 0 n (spot s.next x k (s.next.Q-1))).center.here.addr =
      (s.next.Q:ℤ)-1 := by
    rw [ad,coord_place]; omega
  rw [lit_next ck fee md,same_true ck (clock (n+1) (by omega) b)]
  have sf := calm n (by omega) (by omega) (spot s.next x k (s.next.Q-1))
  have r : (s.next.Q:ℤ)-1 ≤ 2*(s.next.Q:ℤ)-2 := by omega
  simp [Sign23.bit,Sign23.cause,Sign23.lane,c,me,li,sf,r]

/-- The light has crossed j cells of the receiving colony after j+2 rows. -/
theorem lit_lane (j : ℕ) (hj : j < s.next.Q) : ∀ n, A+2+j ≤ n → n ≤ B →
    Sign23.lit (d.port v 0 n (spot s.next x k (s.next.Q+j))).center k true = true := by
  have q := (stages s.next).1
  induction j with
  | zero =>
    intro n a b
    rw [Nat.add_zero]
    obtain ⟨n,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    have ck := clock n (by omega) (by omega)
    obtain ⟨ad,-,li,up,-⟩ := cell (k:=k) (i:=s.next.Q) root ck (by omega)
    have up := (up (by omega)).1
    rw [ite_eq_right (lt_irrefl _)] at ad
    obtain ⟨bd,-,le,-,-⟩ := cell (k:=k) (i:=s.next.Q-1) root ck (by omega)
    rw [ite_eq_left (by omega)] at bd
    have c : Sign23.coord s.next k (d.port v 0 n (spot s.next x k s.next.Q)).center.here.addr = 0 := by
      rw [ad,coord_place]; simp
    have e : Sign23.coord s.next k (d.port v 0 n (spot s.next x k (s.next.Q-1))).center.here.addr =
        (s.next.Q:ℤ)-1 := by
      rw [bd,coord_place]; omega
    have lt := lit_donor (k:=k) root clock fee md calm n (by omega) (by omega)
    rw [lit_next ck fee md,same_true ck (clock (n+1) (by omega) b)]
    have r : (s.next.Q:ℤ)-1 ≤ 2*(s.next.Q:ℤ)-2 := by omega
    have r₁ : 1-(s.next.Q:ℤ) ≤ 0 := by omega
    simp [Sign23.bit,Sign23.cause,Sign23.lane,up,c,e,li,le,lt,r,r₁]; omega
  | succ j ih =>
    intro n a b
    obtain ⟨n,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
    have ck := clock n (by omega) (by omega)
    obtain ⟨ad,-,li,up,-⟩ := cell (k:=k) (i:=s.next.Q+(j+1)) root ck (by omega)
    have up := (up (by omega)).1
    rw [show s.next.Q+(j+1)-1 = s.next.Q+j by omega] at up
    rw [ite_eq_right (by omega)] at ad
    obtain ⟨bd,-,le,-,-⟩ := cell (k:=k) (i:=s.next.Q+j) root ck (by omega)
    rw [ite_eq_right (by omega)] at bd
    have c : Sign23.coord s.next k (d.port v 0 n (spot s.next x k (s.next.Q+(j+1)))).center.here.addr =
        (j:ℤ)+1 := by
      rw [ad,coord_place]; push_cast; ring
    have e : Sign23.coord s.next k (d.port v 0 n (spot s.next x k (s.next.Q+j))).center.here.addr =
        (j:ℤ) := by
      rw [bd,coord_place]; push_cast; ring
    have lt := ih (by omega) n (by omega) (by omega)
    have adj : (d.port v 0 n (spot s.next x k (s.next.Q+(j+1)))).adjacent (!k) = true := Drainage.adjacent ck _ _ _
    rw [lit_next ck fee md,same_true ck (clock (n+1) (by omega) b)]
    have r₁ : 1-(s.next.Q:ℤ) ≤ (j:ℤ)+1 := by omega
    have r₂ : (j:ℤ)+1 ≤ (s.next.Q:ℤ)-1 := by omega
    have r₃ : 1-(s.next.Q:ℤ) ≤ (j:ℤ) := by omega
    have r₄ : (j:ℤ) ≤ (s.next.Q:ℤ)-1 := by omega
    simp [Sign23.bit,Sign23.cause,Sign23.lane,up,c,e,li,le,lt,adj,r₁,r₂,r₃,r₄]
end light

end
end Desk.Wave.Line23
end Gacs.Paper.Uniform.Live
