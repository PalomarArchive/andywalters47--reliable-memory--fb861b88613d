module

public import Cont.Stillrow
public import Cont.Weakland

/-! **On dry ground no cell beyond the target asks for a member toward the sender.** Late enough each base up to one pitch beyond the body
of the target is full, whole or retiring (`Dryzone.tidy`). This gives the conditions `east` of the left sender (`Dryzone.east`) and the
first half of `west` of the right sender (`Dryzone.west`). -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {x y z k : ℤ} {a N n r h : ℕ} {t : Time} {dir : Bool}

theorem turning_shift (t : turning j z (a+r) h) (late : 1000*(j.s.Q*highN j.s) ≤ h) : turning j z a (r+h) := by
  obtain ⟨D,q,q1,q2,fr,mix⟩ := t
  refine ⟨D,r+q,by omega,by omega,fun m m1 m2 => ?_,fun l l0 lQ m m1 m2 => ?_⟩
  · obtain ⟨m',rfl⟩ : ∃ m', m = r+m' := ⟨m-r,by omega⟩
    exact fresh_shift (fr m' (by omega) (by omega))
  · obtain ⟨m',rfl⟩ : ∃ m', m = r+m' := ⟨m-r,by omega⟩
    have := mix l l0 lQ m' (by omega) (by omega)
    rwa [date_shift] at this

/-- Two present cells less than a body apart are one cell. -/
theorem present_apart (lx : j.M.L.present (j.h x t)) (ly : j.M.L.present (j.h y t)) (near : |x-y| < (j.s.B:ℤ)) : x = y := by
  by_contra ne
  have legal : separated j.A.M.L.vacancy j.A.M.B (atTime j.A.h t) := j.ground.regular.legal t
  have b : j.A.M.B = j.s.B := rfl
  have near := abs_lt.mp near
  rcases lt_or_gt_of_ne ne with q|q
  · have := legal _ _ lx ly q
    rw [b] at this; omega
  · have := legal _ _ ly lx q
    rw [b] at this; omega

/-- A live cell is present. -/
theorem live_present {l : ℤ} (h : liveAt j z l t) : j.M.L.present (j.h (pt j z l) t) := (j.ground.letters _ h).1

/-- A member is a claim of the base which its address names. -/
theorem claim_of (m : (j.readControl y t).center.2.kind = .member) :
    ∃ r : ℤ, 0 ≤ r ∧ r < j.s.Q ∧ claim j (y-r*j.s.B) r t ∧ pt j (y-r*j.s.B) r = y ∧ (j.readControl y t).center.2.core.val.addr.val = r := by
  have m' : (j.data y t).kind = .member := m
  have r0 : 0 ≤ (j.data y t).repair.addr.val ∧ (j.data y t).repair.addr.val < j.s.Q := by
    have lg2 := legal_actor (j.cell (j.A.h y t))
    have m'' : (actor (j.cell (j.A.h y t))).kind = .member := m'
    unfold Twelve.legal at lg2
    rw [m''] at lg2
    exact lg2
  have e : pt j (y-(j.data y t).repair.addr.val*j.s.B) (j.data y t).repair.addr.val = y := by unfold pt; ring
  exact ⟨_,r0.1,r0.2,⟨by rw [e]; exact m',by rw [e]; rfl⟩,e,rfl⟩

/-- A member at the end of its row makes no member bid outward. -/
theorem end_quiet {i : Ten.Input (Control.S j.s)} (m : i.center.2.kind = Kind.member) (e : i.center.2.core.val.addr.val = endAddr j.s dir) :
    ¬announces i dir := fun h => h.1.1.2.2 (.inl ⟨m,by
  change i.center.2.core.val.addr.val % (j.s.Q:ℤ) = _
  rw [e]
  have two := (stages j.s).1
  exact Int.emod_eq_of_lt (by cases dir <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true] <;> omega)
    (by cases dir <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true] <;> omega)⟩)

/-- The date of a time, with the next date after it. -/
theorem at_floor {q : Time} {m : ℕ} (l : date a m ≤ q) :
    ∃ i, m ≤ i ∧ date a i ≤ q ∧ q < date a (i+1) ∧ ∀ y, j.h y q = j.h y (date a i) := by
  have top : q ≤ date a (⌊q⌋₊+1) := by
    unfold date
    refine (Nat.lt_floor_add_one q).le.trans ?_
    exact_mod_cast (by omega : ⌊q⌋₊+1 ≤ a+(⌊q⌋₊+1))
  classical
  obtain ⟨i,m1,_,i1,_⟩ := at_date (j := j) l top
  let f := Nat.findGreatest (fun i => date a i ≤ q) (⌊q⌋₊+1)
  have hf : date a f ≤ q := Nat.findGreatest_spec (P := fun i => date a i ≤ q) (m := i) (by omega) i1
  have fm : m ≤ f := m1.trans (Nat.le_findGreatest (by omega) i1)
  have up : q < date a (f+1) := by
    by_contra! c
    have : f+1 ≤ ⌊q⌋₊ := by
      refine Nat.le_floor ?_
      refine le_trans ?_ c
      unfold date
      exact_mod_cast (by omega : f+1 ≤ a+(f+1))
    have := Nat.le_findGreatest (P := fun i => date a i ≤ q) (n := ⌊q⌋₊+1) (by omega) c
    change f+1 ≤ f at this
    omega
  obtain ⟨i',b1,_,b2,b3⟩ := at_date (j := j) hf top
  have : i' = f := by
    have := date_lt.mp (b2.trans_lt up)
    omega
  subst this
  exact ⟨_,fm,hf,up,b3⟩

/-- A full row leaves no room for a present cell off its pitches, for two upper dwells. -/
theorem full_room (F : fullFor j z a n) {q q' : Time} (l : date a n ≤ q) (h : q < date a (n+1)) (u : q ≤ q') (v : q' ≤ q+2*j.s.high)
    {r : ℤ} (on : j.M.L.present (j.h r q')) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (near : |r-pt j z k| < (j.s.B:ℤ)) : r = pt j z k := by
  obtain ⟨D,F⟩ := F
  obtain ⟨m,m1,m2,_,e⟩ := at_floor (j := j) (l.trans u)
  have mt : m ≤ n+2*highN j.s := by
    have : date a m < date a (n+1+2*highN j.s) := by
      refine (m2.trans v).trans_lt ?_
      rw [date_add a (n+1),Nat.cast_mul,high_cast]
      push_cast
      exact add_lt_add_left h _
    have := date_lt.mp this
    omega
  rw [e] at on
  exact present_apart on (live_present (mixed_live (F m m1 mt k k0 kQ))) near

/-- **`east`, from the state of the rows beyond.** x is the target, the sender stands left of it. -/
theorem east_of {m₀ N₁ : ℕ} (N1 : N₁ ≤ N) (C : ∀ z, x+(j.s.Q:ℤ)*j.s.B ≤ z → z < x+(j.s.Q:ℤ)*j.s.B+j.s.B → Clean j z a N)
    (T : ∀ z, x+(j.s.Q:ℤ)*j.s.B ≤ z → z < x+(j.s.Q:ℤ)*j.s.B+j.s.B → ∀ n, m₀ ≤ n → n ≤ N₁ → fullFor j z a n ∨ keptAt j z a n)
    (empty : ∀ i, m₀ ≤ i → i ≤ N₁ → ∀ z, |z-x| < (j.s.Q:ℤ)*j.s.B → bare j z (date a i))
    {y : ℤ} (y0 : x+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < x+(j.s.Q:ℤ)*j.s.B+2*j.s.B) {q : Time} (l : date a m₀ ≤ q) (h : q ≤ date a N₁)
    (see : glimpsed j.M j.h (x+(j.s.Q:ℤ)*j.s.B-j.s.B) true y q) : ¬announces (j.readControl y q) false := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := (stages j.s).1
  obtain ⟨i,i0,i1,i2,e⟩ := at_floor (j := j) l
  have iN : i ≤ N₁ := date_le.mp (i1.trans h)
  rw [read_same e]
  intro an
  obtain ⟨r,r0,rQ,c,ep,ad⟩ := claim_of an.1.2.1
  rcases eq_or_lt_of_le r0 with rz|r1
  · exact end_quiet (dir := false) an.1.2.1 (ad.trans rz.symm) an
  have rB : (j.s.B:ℤ) ≤ r*j.s.B := by nlinarith
  have rB' : r*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  by_cases near : y-r*j.s.B < x+(j.s.Q:ℤ)*j.s.B
  · exact empty i i0 iN _ (by rw [abs_lt]; constructor <;> linarith) r c
  push Not at near
  have r1 : r = 1 := by
    by_contra ne
    have : 2*(j.s.B:ℤ) ≤ r*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    linarith
  subst r1
  rw [one_mul] at near c ep
  rcases T (y-j.s.B) near (by linarith) i i0 iN with F|K
  · obtain ⟨q',q1,q2,s|⟨r,n,on,rx⟩⟩ := see
    · simp only [ite_true] at s
      change y < _+2*(j.s.B:ℤ) at s
      linarith
    · simp only [ite_true,Ten.nearSide] at n rx
      change r < _+(j.s.B:ℤ) at rx
      change r < y ∧ y < r+2*(j.s.B:ℤ) at n
      have p0 : pt j (y-j.s.B) 0 = y-j.s.B := by unfold pt; ring
      have := full_room F i1 i2 q1 q2 on le_rfl (by omega) (by rw [p0,abs_lt]; constructor <;> linarith)
      rw [p0] at this
      linarith
  · rw [← ep] at an
    exact (C _ near (by linarith)).kept_quiet (iN.trans N1) c (by simp [edge]) (by simp [edge]; omega) K an

/-- **The first half of `west`, from the state of the rows beyond.** x is the target, the sender stands right of it. -/
theorem west_of {m₀ N₁ : ℕ} (N1 : N₁ ≤ N) (C : ∀ z, x-(j.s.Q:ℤ)*j.s.B-j.s.B < z → z ≤ x-(j.s.Q:ℤ)*j.s.B → Clean j z a N)
    (T : ∀ z, x-(j.s.Q:ℤ)*j.s.B-j.s.B < z → z ≤ x-(j.s.Q:ℤ)*j.s.B → ∀ n, m₀ ≤ n → n ≤ N₁ → fullFor j z a n ∨ keptAt j z a n)
    (empty : ∀ i, m₀ ≤ i → i ≤ N₁ → ∀ z, |z-x| < (j.s.Q:ℤ)*j.s.B → bare j z (date a i))
    {y : ℤ} (y0 : x-3*j.s.B < y) (y1 : y ≤ x-j.s.B) {q : Time} (l : date a m₀ ≤ q) (h : q ≤ date a N₁)
    (see : glimpsed j.M j.h x false y q) : ¬announces (j.readControl y q) true := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := (stages j.s).1
  obtain ⟨i,i0,i1,i2,e⟩ := at_floor (j := j) l
  have iN : i ≤ N₁ := date_le.mp (i1.trans h)
  rw [read_same e]
  intro an
  obtain ⟨r,r0,rQ,c,ep,ad⟩ := claim_of an.1.2.1
  have eQ : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
  rcases eq_or_ne r ((j.s.Q:ℤ)-1) with rz|r1
  · exact end_quiet (dir := true) an.1.2.1 (ad.trans rz) an
  have rB : r*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-2)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have e2 : ((j.s.Q:ℤ)-2)*j.s.B = (j.s.Q:ℤ)*j.s.B-2*j.s.B := by ring
  have rB' : 0 ≤ r*(j.s.B:ℤ) := by positivity
  have big : 210*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast two) B0.le
  by_cases near : x-(j.s.Q:ℤ)*j.s.B < y-r*j.s.B
  · exact empty i i0 iN _ (by rw [abs_lt]; constructor <;> linarith) r c
  push Not at near
  have r2 : r = (j.s.Q:ℤ)-2 := by
    by_contra ne
    have : r*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-3)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
    have e3 : ((j.s.Q:ℤ)-3)*j.s.B = (j.s.Q:ℤ)*j.s.B-3*j.s.B := by ring
    linarith
  have low : x-(j.s.Q:ℤ)*j.s.B-j.s.B < y-r*j.s.B := by linarith
  rcases T _ low near i i0 iN with F|K
  · obtain ⟨q',q1,q2,s|⟨w,n,on,rx⟩⟩ := see
    · simp only [Bool.false_eq_true,ite_false] at s
      change x-2*(j.s.B:ℤ) < _ at s
      have := near
      rw [r2,e2] at this
      linarith
    · simp only [Bool.false_eq_true,ite_false,Ten.nearSide] at n rx
      change x-(j.s.B:ℤ) < w at rx
      change w-2*(j.s.B:ℤ) < y ∧ y < w at n
      have p0 : pt j (y-r*j.s.B) ((j.s.Q:ℤ)-1) = y+j.s.B := by unfold pt; rw [r2]; ring
      have yl : y ≤ x-2*j.s.B := by rw [r2,e2] at near; linarith
      have := full_room F i1 i2 q1 q2 on (k := (j.s.Q:ℤ)-1) (by omega) (by omega) (by rw [p0,abs_lt]; constructor <;> linarith)
      rw [p0] at this
      linarith
  · rw [← ep] at an
    exact (C _ low near).kept_quiet (iN.trans N1) c (by simp [edge]; omega) (by simp [edge]; omega) K an

end any

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o : ℤ} {lo : Time} {a N r₀ T : ℕ}

/-- The dates from the start of the window until every row beside the target is in order. -/
def tidyN (j : Stage (Assembly.receiver.design g) g.val) (r₀ : ℕ) : ℕ := r₀+convN j+shortN j+3000*(j.s.Q*highN j.s)

/-- **Late conversions near the target have a full arm.** -/
theorem Dryzone.turns (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (K : 4096 ≤ j.s.plan.K)
    (wide : 160000000000000000 ≤ j.s.Q)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀)
    {S : ℕ} (sup : ∀ n, T ≤ n → n ≤ S → Doom.supportedAt j o (date a n)) (o1 : z ≤ o+2*(j.s.next.B:ℤ)+j.s.B) (o2 : o ≤ z+2*(j.s.next.B:ℤ)+j.s.B)
    (l : x-(j.s.next.B:ℤ) ≤ z+j.s.B) (u : z ≤ x+(j.s.next.B:ℤ)+j.s.B) {h : ℕ} {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) (rp : ripeAt j z k (date a h))
    (h1 : T+r₀+convN j+2900*(j.s.Q*highN j.s) ≤ h) (hS : h ≤ S) (hN : h+600*(j.s.Q*highN j.s) ≤ N) : turning j z a h := by
  have B := wide_body j
  have two := (stages j.s).1
  have H := highN_pos j
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have C := D.clean (z := z) (by linarith [B.1]) (by linarith [B.1])
  have F := D.flanked (g := g) R4 R5 (r₀ := r₀) (by omega) back l u
  have bodies := D.bodies l u
  obtain ⟨m,m1,m2,w⟩ := supported_row (sup (h-2700*(j.s.Q*highN j.s)) (by omega) (by omega)) (by omega)
  have ng := no_germ_at bodies (by omega) k0 kQ rp (o := o) (i := 1) (by unfold pt; rw [← B.2.2]; linarith) (by unfold pt; rw [← B.2.2]; linarith)
    (whole.claims w (by omega) (by omega)) (by omega) (by omega)
  obtain ⟨h',rfl⟩ : ∃ h', h = r₀+h' := ⟨h-r₀,by omega⟩
  have e : date (a+r₀) h' = date a (r₀+h') := date_shift ..
  exact turning_shift (F.turning (C.part (n := N-r₀) (by omega)) K wide (by omega) (by omega) k0 kQ (by rw [e]; exact rp.1) (by rw [e]; exact rp.2.1)
    (by rw [e]; exact ng)) (by omega)

/-- **Each base up to one pitch beyond the body of the target is full, whole or retiring.** -/
theorem Dryzone.tidy (D : Dryzone j x a N lo) (R4 : ordered j) (R5 : lateSafe j) (LO : openLoose j) (K : 4096 ≤ j.s.plan.K)
    (wide : 160000000000000000 ≤ j.s.Q)
    (back : lo+2*j.s.high+attribSpan j.s+400*j.s.high ≤ date a r₀)
    {S : ℕ} (sup : ∀ n, T ≤ n → n ≤ S → Doom.supportedAt j o (date a n)) (o1 : z ≤ o+2*(j.s.next.B:ℤ)+j.s.B) (o2 : o ≤ z+2*(j.s.next.B:ℤ)+j.s.B)
    (l : x-(j.s.next.B:ℤ) ≤ z+j.s.B) (u : z ≤ x+(j.s.next.B:ℤ)+j.s.B)
    (alt : openN j+3000*(j.s.Q*highN j.s) ≤ T+r₀+convN j+shortN j ∨ ∀ i ≤ 3*highN j.s, bare j z (date a i)) :
    ∀ n, T+tidyN j r₀ ≤ n → n ≤ S → n+600*(j.s.Q*highN j.s) ≤ N → fullFor j z a n ∨ keptAt j z a n := by
  intro n n1 nS n2
  have B := wide_body j
  have two := (stages j.s).1
  have H := highN_pos j
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  unfold tidyN at n1
  have cv : convN j = bareN j+1000*(j.s.Q*highN j.s) := rfl
  have C := D.clean (z := z) (by linarith [B.1]) (by linarith [B.1])
  have A₀ := D.arms (z := z) (by linarith [B.1]) (by linarith [B.1])
  have cl : j.clearBand z lo (splitEnd j.s (date a N)) := D.band (by linarith [B.1]) (by linarith [B.1])
  have l' : lo+56000001*j.s.high ≤ date a 0 := by
    refine le_trans ?_ D.start
    gcongr
    norm_num
  exact C.tidy g A₀ K LO wide cl l' (fun h k k0 kQ rp h1 h2 h3 =>
    D.turns R4 R5 K wide back sup o1 o2 l u k0 kQ rp (by omega) (by omega) (by omega)) (by omega) (alt.imp (fun h => by omega) id) (by omega)

end
end Gacs.Paper.SteadyBirth
