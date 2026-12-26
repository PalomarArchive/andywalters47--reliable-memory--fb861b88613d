module

public import Cont.Rivalrow
public import Cont.Calmleft

/-! **No row just left of the target sends to the right**, on dry ground, when a base right of the target keeps bidding. The rival row stands at w
between x-2B' and x-B'; its own target u = w+B' overlaps x and is untouched. The proof of `Wideland.left` applies to u: the bases which overlap u
are bare, near x by `Wideland.gone`, and left of it as they overlap the full row w. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

/-- `Dryzone.clean` with the slack of the zone. -/
theorem Dryzone.clean_wide {p : Design} {d : ℝ} {j : Stage p d} {x z : ℤ} {a N : ℕ} {lo : Time} (D : Dryzone j x a N lo)
    (l : x-3*(j.s.next.B:ℤ) ≤ z+10*j.s.B) (h : z ≤ x+3*(j.s.next.B:ℤ)) : Clean j z a N := by
  have B := wide_body j
  refine clean_of_dry D.fund D.warm fun w b t t1 t2 => D.dry w ?_ ?_ t (D.soon t1) (strip_top t2) <;> · unfold box at b; omega

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o w : ℤ} {A lo : Time} {a N T r₀ F E : ℕ}

/-- **The bases which overlap the rival's target are bare**: near x they are untouched, and left of that they overlap the full row w. -/
theorem Wideland.rival_bare (S : Wideland j x A lo a N T r₀ F E)
    (w0 : x-2*(j.s.next.B:ℤ) < w) (w1 : w ≤ x-(j.s.next.B:ℤ)) {m i r m₁ N₁ N₂ : ℕ} (Z : Timing j T r₀ F E m i r m₁ N₁ N₂)
    (b : Stretch j w (date a m) (date a i) (j.s.Q/2)) {z : ℤ} (h : |z-(w+(j.s.next.B:ℤ))| < (j.s.next.B:ℤ)) :
    ∀ n, r+m₁ ≤ n → n ≤ i → bare j z (date a n) := by
  have B := wide_body j
  intro n n1 n2
  obtain ⟨hr,z2,_,z4,z5,_,_,z8,_,z10,mr,_⟩ := Z
  have a' := abs_lt.mp h
  rcases lt_or_ge (x-(j.s.next.B:ℤ)) z with c|c
  · have near : |z-x| < (j.s.next.B:ℤ) := by rw [abs_lt]; constructor <;> linarith
    exact S.empty z near n (by omega) (by omega)
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have ro := S.room
  have D₁ : Dryzone j x (a+r) N₁ lo := S.D.part (by omega)
  have stood : ∀ n, n ≤ N₁ → upright j w (date (a+r) n) := fun n nN => by
    have : date (a+r) n ∈ Set.Icc (date a m) (date a i) := by
      rw [e]; exact ⟨date_le.mpr (by omega),date_le.mpr (by omega)⟩
    exact whole.upright (whole_of_cohort (b.strip.rows _ this).cohort)
  have wz : w < z := by linarith
  have cn : 533*(j.s.Q*highN j.s)+highN j.s+Window.seekN j ≤ Ext.clearN j := by unfold Ext.clearN; omega
  have ex : earlyN j = (132*13200000001+2000)*(j.s.Q*highN j.s) := rfl
  have two := (stages j.s).1
  have HX : 210*highN j.s ≤ j.s.Q*highN j.s := Nat.mul_le_mul_right _ two
  have wu : warmup j = 50*highN j.s := rfl
  have := (D₁.clean (z := z) (by linarith [B.1]) (by linarith [B.1])).kept_out S.wide wz.ne' (by rw [← B.2.2]; linarith [B.1])
    (by rw [← B.2.2]; linarith) stood (by omega) (n-r) (by omega) (by omega)
  rwa [e,show r+(n-r) = n by omega] at this

/-- **`east` for the rival's sender.** -/
theorem Wideland.rival_east (S : Wideland j x A lo a N T r₀ F E) {l : Bool} (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j o l t)
    {u : ℤ} (near : |u-x| < (j.s.next.B:ℤ)) (o1 : x+(j.s.next.B:ℤ) = o ∧ u ≤ x) {m₀ N₁ : ℕ} (from₀ : F ≤ m₀) (to₀ : N₁+600*(j.s.Q*highN j.s) ≤ E)
    (clear : ∀ z, |z-u| < (j.s.next.B:ℤ) → ∀ n, m₀ ≤ n → n ≤ N₁ → bare j z (date a n))
    {y : ℤ} (y0 : u+(j.s.Q:ℤ)*j.s.B ≤ y) (y1 : y < u+(j.s.Q:ℤ)*j.s.B+2*j.s.B) {q : Time} (l : date a m₀ ≤ q) (h : q ≤ date a N₁)
    (see : glimpsed j.M j.h (u+(j.s.Q:ℤ)*j.s.B-j.s.B) true y q) : ¬announces (j.readControl y q) false := by
  have B := wide_body j
  have ro := S.room
  have od := S.order
  have a' := abs_lt.mp near
  refine east_of (m₀ := m₀) (N₁ := N₁) (N := E) (by omega)
    (fun z z1 z2 => S.due.clean (by rw [← B.2.2] at z1; linarith [B.1]) (by rw [← B.2.2] at z2; linarith [B.1]))
    (fun z z1 z2 n n1 n2 => ?_) (fun n n1 n2 z h => clear z (by rwa [B.2.2]) n n1 n2) y0 y1 l h see
  rw [← B.2.2] at z1 z2
  exact S.D.tidy S.R4 S.R5 S.LO S.K S.wide S.back (S.support bids) (z := z) (by linarith [B.1]) (by linarith [B.1])
    (by linarith [B.1]) (by linarith [B.1]) ((S.opened (z := z) (by linarith [B.1]) (by linarith [B.1])).imp (fun h => by omega) fun h i k => h _ (date_le.mpr k))
    n (by omega) (by omega) (by omega)

theorem Wideland.rival_inner (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    (w0 : x-2*(j.s.next.B:ℤ) < w) (w1 : w ≤ x-(j.s.next.B:ℤ)) {q m i : ℕ} (c : casts j w a true q m i)
    (low : F+earlyN j+4000*(j.s.Q*highN j.s) ≤ i) (high : i+7000000001000*(j.s.Q*highN j.s) ≤ E) : False := by
  have B := wide_body j
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  obtain ⟨o,ho⟩ : ∃ o, o = x+(j.s.next.B:ℤ) := ⟨_,rfl⟩
  obtain ⟨u,hu⟩ : ∃ u, u = w+(j.s.next.B:ℤ) := ⟨_,rfl⟩
  have xo : pt j w j.s.Q = u := by unfold pt; rw [← B.2.2,hu]
  have xo' : w+(j.s.Q:ℤ)*j.s.B = u := xo
  have ro := S.room
  have wu : warmup j = 50*highN j.s := rfl
  obtain ⟨⟨_,_,_,_,_,b,_,up⟩,_,flags⟩ := c
  rw [← low_cast,← date_add] at up
  obtain ⟨r,m₁,N₁,N₂,Z⟩ := S.timing_of low high (date_le.mp up)
  have bare' (z : ℤ) (h : |z-(w+(j.s.next.B:ℤ))| < (j.s.next.B:ℤ)) := S.rival_bare w0 w1 Z b h
  have early := S.young Z b (by linarith [B.1]) (by linarith [B.1]) true
  obtain ⟨hr,z2,z3,z4,z5,z6,z7,z8,z9,z10,mr,z12⟩ := Z
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have lom : lo ≤ date a m := (le_self_add.trans S.D.start).trans (date_le.mpr (Nat.zero_le _))
  have st : date a m+57000000*j.s.high ≤ date a r := by
    refine le_trans (le_of_eq ?_) (date_le.mpr mr)
    rw [date_add]; push_cast; rw [high_cast]
  have Y : Dryzone j x (a+r) N₂ (date a m) := S.D.later (by omega) lom st
  have E₁ : Dryzone j x (a+r) N₁ (date a m) := S.D.later (by omega) lom st
  have clear (z : ℤ) (h : |z-u| < (j.s.next.B:ℤ)) (n : ℕ) (n1 : r+m₁ ≤ n) (n2 : n ≤ i) : bare j z (date a n) := by
    rw [hu] at h
    exact bare' z h n n1 n2
  have near_u : |u-x| < (j.s.next.B:ℤ) := by rw [abs_lt]; constructor <;> linarith
  rw [← ho] at bids
  have look (y : ℤ) (q : Time) : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  obtain ⟨c,c1,c2,_,stand⟩ := left_sends S.init S.G (by rw [xo]; linarith [B.1]) (by rw [xo]; linarith [B.1])
    (by
      rw [e,show r+m₁ = T+(r+m₁-T) by omega,date_add]
      refine add_le_add S.from₀ ?_
      exact_mod_cast (show 533*(j.s.Q*highN j.s) ≤ r+m₁-T by omega))
    (by rw [e]; exact S.inside (by omega)) L cell b rfl flags
    (fun z z1 z2 => by
      rw [add_mul,← B.2.2] at z1
      rw [← B.2.2] at z2
      exact Y.clean_wide (by linarith [B.1]) (by linarith [B.1]))
    (le_trans (by gcongr; norm_num) (by rw [e]; exact st : date a m+57000000*j.s.high ≤ date (a+r) 0)) (N₁ := N₁) (by rw [e,← hr]) (by rw [e,← Nat.add_assoc,← hr]; exact date_lt.mpr (Nat.lt_succ_self _))
    (Y.rim (z := w) (by linarith [B.1]) (by linarith [B.1])) S.wide S.K (m₀ := m₁) (by omega) (by omega) (by omega) (by omega)
    early (E₁.far (z := w) (by linarith [B.1]) (by linarith [B.1]))
    (fun n n1 n2 => by rw [xo]; rw [e]; exact clear u (by simpa using (by linarith [B.1] : (0:ℤ) < j.s.next.B)) _ (by omega) (by omega))
    (fun n n1 n2 z' _ h => by rw [xo,← B.2.2] at h; rw [e]; exact clear z' h _ (by omega) (by omega))
    (fun y y1 y2 q q1 q2 _ see => by
      rw [look]
      have k1 : w+2*((j.s.Q:ℤ)*j.s.B) = u+(j.s.Q:ℤ)*j.s.B := by rw [← xo']; ring
      rw [k1] at y1 y2 see
      exact S.rival_east (o := o) bids near_u ⟨ho.symm,by linarith⟩ (by omega) (by omega) clear y1 y2 (by rw [← e]; exact q1) (by rw [hr,← e]; exact q2) see)
    (lo' := lo+2*j.s.high) (fun y yI t t1 t2 => S.D.row (z := pt j w j.s.Q) (by rw [xo]; linarith [B.1]) (by rw [xo]; linarith [B.1]) y yI t
      (le_self_add.trans_lt t1) (t2.trans (by rw [e]; exact date_le.mpr (by omega))))
    (S.back.trans (by rw [e]; exact date_le.mpr (by omega))) le_add_self
    (by
      have := ratio j.s
      have : 402*(j.s.Q*highN j.s) ≤ 403*(j.s.Q*lowN j.s) := by
        have := Nat.mul_le_mul_left j.s.Q this
        linarith
      omega) (S.R4 _ _ _ _) (by omega)
  rw [xo] at stand
  exact un u near_u c c1 (c2.trans (by rw [e]; exact S.inside (by omega))) stand

end
end Gacs.Paper.SteadyBirth
