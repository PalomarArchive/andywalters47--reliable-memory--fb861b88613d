module

public import Cont.Outer
public import Cont.Rightsend

/-! **A base right of the target which keeps bidding makes the target stand**, on dry ground. The cells two pitches beyond the target
are silent for two paces within each pause (`Wideland.quiet`), and the cells one pitch beyond it make no strong wish (`Wideland.westcalm`).
So `right_sends` applies (`Wideland.right`).

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3, and `Wideland` the rules R4 and R5. This says nothing about the
present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control Kept132
open Gacs.Paper.Frontier.Stage.Pending Gacs.Paper.Frontier.Stage.Ballot Gacs.Paper.Frontier.WorkBand Gacs.Paper.Frontier.WorkBand.Cycle
open scoped Classical ENNReal
noncomputable section

/-- Two rows which stand at one time less than one pitch apart are one row. -/
theorem upright_eq {p : Design} {d : ℝ} {j : Stage p d} {w w' : ℤ} {t : Time} (h : upright j w t) (h' : upright j w' t) (near : |w-w'| < (j.s.B:ℤ)) : w = w' := by
  have two := two_le j
  have a := live_present (claim_liveAt (h 0 le_rfl (by omega)))
  have b := live_present (claim_liveAt (h' 0 le_rfl (by omega)))
  have e (w : ℤ) : pt j w 0 = w := by unfold pt; ring
  rw [e] at a b
  exact present_apart a b near

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {x z o w y : ℤ} {A lo : Time} {a N T r₀ F E : ℕ}

/-- **The outer rival is silent for two paces within each pause.** -/
theorem Wideland.quiet (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    {m₀ N₁ : ℕ} (low : F+rivalN j+earlyN j+4000*(j.s.Q*highN j.s) ≤ m₀) (high : N₁+2*earlyN j+10000000002000*(j.s.Q*highN j.s) ≤ E)
    {b : Time} (l : date a m₀ ≤ b) (u : b+3*pace j.M 1+(pauseN j:Time) ≤ date a N₁) :
    ∃ b', b ≤ b' ∧ b' ≤ b+(pauseN j:Time) ∧ ∀ y, x-3*j.s.B < y → y ≤ x-2*j.s.B → ∀ q, b' ≤ q → q ≤ b'+2*pace j.M 1 →
      glimpsed j.M j.h x false y q → ¬growingTo (j.readControl y q) true := by
  have B := wide_body j
  have two := (stages j.s).1
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  by_cases quiet : ∀ y, x-3*j.s.B < y → y ≤ x-2*j.s.B → ∀ q, b ≤ q → q ≤ b+2*pace j.M 1 →
      glimpsed j.M j.h x false y q → ¬growingTo (j.readControl y q) true
  · exact ⟨b,le_rfl,le_self_add,quiet⟩
  push Not at quiet
  obtain ⟨y,y0,y1,q,bq,qb,_,ask⟩ := quiet
  have wp : pauseN j = 102010000533*(j.s.Q*highN j.s) := by
    change 102010000000*(j.s.Q*highN j.s)+533*(j.s.Q*highN j.s) = _
    ring
  -- two paces are short
  obtain ⟨p,hp,pH⟩ : ∃ p : ℕ, pace j.M 1 = (p:Time) ∧ 10*p ≤ j.s.Q*highN j.s := by
    refine ⟨(3*growDelay+1440+1)*highN j.s,?_,?_⟩
    · rw [Nat.cast_mul,high_cast]; rfl
    · have key : ∀ q, q ≤ 1400000000 → 10*(q*highN j.s) ≤ j.s.Q*highN j.s := fun q h => by
        have := Nat.mul_le_mul_right (highN j.s) h
        omega
      exact key _ (pace_small (c := 1) (by norm_num))
  have up : j.M.P.upper = ((highN j.s:ℕ):Time) := (high_cast j.s).symm
  rw [hp] at qb u ⊢
  have hu : date a m₀+((3*p+pauseN j:ℕ):Time) ≤ date a N₁ := by
    refine le_trans ?_ u
    push_cast
    rw [← add_assoc]
    gcongr
  rw [← date_add] at hu
  have hu := date_le.mp hu
  obtain ⟨n,n0,n1,n2,same⟩ := at_floor (j := j) (a := a) (q := q) (l.trans bq)
  rw [read_same same] at ask
  have hn : n ≤ m₀+(n-m₀) := by omega
  -- the bound on n
  have cap : ∀ {e : ℕ} {k : ℕ}, date a k ≤ b+(e:Time) → k+3*p+pauseN j ≤ N₁+e := fun {e k} h => by
    have h1 : date a k+((3*p+pauseN j:ℕ):Time) ≤ date a N₁+(e:Time) := by
      calc _ ≤ b+(e:Time)+((3*p+pauseN j:ℕ):Time) := by gcongr
        _ = b+3*(p:Time)+(pauseN j:Time)+(e:Time) := by push_cast; ring
        _ ≤ _ := by gcongr
    rw [← date_add,← date_add] at h1
    have := date_le.mp h1
    omega
  have hn2 := cap (e := 2*p) (k := n) (n1.trans (by push_cast; exact qb))
  obtain ⟨gr,_,m,i,cs,long⟩ := S.outer_ask L cell bids un y0 y1 (n := n) (by omega) (by omega) ask
  obtain ⟨w,hw⟩ : ∃ w, w = y-2*(j.s.next.B:ℤ)+2*j.s.B := ⟨_,rfl⟩
  rw [← hw] at cs
  have wy : w+2*(j.s.next.B:ℤ)-2*j.s.B = y := by rw [hw]; ring
  have wy' : w+2*(j.s.next.B:ℤ)-j.s.B = y+j.s.B := by rw [hw]; ring
  have H := S.hushed L cell bids (by rw [hw]; linarith) (by rw [hw]; linarith) (by omega) (by omega) cs long (by rw [wy]; exact gr)
  rw [wy,wy'] at H
  obtain ⟨⟨_,mn,ni,_,_,st,_⟩,_⟩ := cs
  obtain ⟨n',hn'⟩ : ∃ n', n' = n+(Window.seekN j+5490*(j.s.Q*highN j.s)) := ⟨_,rfl⟩
  have b1 : b ≤ date a n' := bq.trans (n2.le.trans (date_le.mpr (by omega)))
  refine ⟨date a n',b1,?_,?_⟩
  · calc date a n' = date a n+((Window.seekN j+5490*(j.s.Q*highN j.s):ℕ):Time) := by rw [hn',date_add]
      _ ≤ b+2*(p:Time)+((Window.seekN j+5490*(j.s.Q*highN j.s):ℕ):Time) := by gcongr; exact n1.trans qb
      _ = b+((2*p+(Window.seekN j+5490*(j.s.Q*highN j.s)):ℕ):Time) := by push_cast; ring
      _ ≤ _ := by gcongr; omega
  intro y' y0' y1' q' l' u' see ask'
  have near : ∀ {v : Time} {e : ℕ}, date a n' ≤ v → v ≤ date a n'+(e:Time) → ∃ k, n' ≤ k ∧ k ≤ n'+e ∧ date a k ≤ v ∧ ∀ y, j.h y v = j.h y (date a k) :=
    fun {v e} h1 h2 => by
      obtain ⟨k,k0,k1,_,sm⟩ := at_floor (j := j) (a := a) (q := v) h1
      exact ⟨k,k0,date_le.mp (k1.trans (by rw [date_add]; exact h2)),k1,sm⟩
  obtain ⟨k,k0,k1,_,sm⟩ := near (e := 2*p) l' (by push_cast; exact u')
  rw [read_same sm] at ask'
  obtain ⟨gr',ag',m',i',cs',long'⟩ := S.outer_ask L cell bids un y0' y1' (n := k) (by omega) (by omega) ask'
  obtain ⟨⟨_,mk,ki,_,_,st',_⟩,_⟩ := cs'
  have ew := upright_eq (whole.upright (whole_of_cohort (st.strip.rows (date a k) ⟨date_le.mpr (by omega),date_le.mpr (by omega)⟩).cohort))
    (whole.upright (whole_of_cohort (st'.strip.rows (date a k) ⟨date_le.mpr mk,date_le.mpr ki⟩).cohort)) (by rw [hw,abs_lt]; constructor <;> linarith)
  have ey : y' = y := by rw [hw] at ew; linarith
  subst ey
  rcases H with H|H
  · obtain ⟨q'',l'',u'',s⟩ := see
    obtain ⟨k',k0',k1',_,sm'⟩ := near (v := q'') (e := 2*p+2*highN j.s) (l'.trans l'') (u''.trans (by
      rw [up]; push_cast; rw [← add_assoc]; gcongr))
    have on := H k' (by omega) (by omega)
    rw [← sm'] at on
    rcases s with s|⟨r,s0,s1,s2⟩
    · simp only [Bool.false_eq_true,ite_false] at s
      change x-2*(j.s.B:ℤ) < y' at s
      linarith
    · unfold Ten.nearSide at s0
      simp only [Bool.false_eq_true,ite_false] at s0 s2
      change r-2*(j.s.B:ℤ) < y' ∧ y' < r at s0
      change x-(j.s.B:ℤ) < r at s2
      have er : r = y'+j.s.B := present_apart s1 on (by rw [abs_lt]; constructor <;> linarith)
      linarith
  · exact absurd (H k (by omega) (by omega) gr') (by omega)

/-- **What the right sender asks of the cells beyond the target.** -/
theorem Wideland.westcalm (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t)
    {r m₁ N₁ : ℕ} (low : F+rivalN j+earlyN j+4000*(j.s.Q*highN j.s) ≤ r+m₁) (high : r+N₁+2*earlyN j+10000000002000*(j.s.Q*highN j.s) ≤ E) :
    Westcalm L (x+(j.s.next.B:ℤ)) (a+r) m₁ N₁ := by
  have B := wide_body j
  have qB := B.2.2
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  have ro := S.room
  have wu : warmup j = 50*highN j.s := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have look (y : ℤ) (q : Time) : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  have e1 : x+(j.s.next.B:ℤ)-((j.s.Q:ℤ)+1)*j.s.B = x-j.s.B := by rw [add_mul,← qB]; ring
  have e2 : x+(j.s.next.B:ℤ)-((j.s.Q:ℤ)+2)*j.s.B = x-2*j.s.B := by rw [add_mul,← qB]; ring
  have e3 : x+(j.s.next.B:ℤ)-((j.s.Q:ℤ)+3)*j.s.B = x-3*j.s.B := by rw [add_mul,← qB]; ring
  have e0 : x+(j.s.next.B:ℤ)-(j.s.Q:ℤ)*j.s.B = x := by rw [← qB]; ring
  have members : ∀ y, x-3*j.s.B < y → y ≤ x-j.s.B → ∀ q, date a (r+m₁) ≤ q → q ≤ date a (r+N₁) → glimpsed j.M j.h x false y q →
      ¬announces (j.readControl y q) true := fun y y0 y1 q l u see => by
    refine west_of (m₀ := r+m₁) (N₁ := r+N₁) (N := E) (by omega)
      (fun z z1 z2 => S.due.clean (by rw [← qB] at z1; linarith [B.1]) (by rw [← qB] at z2; linarith [B.1]))
      (fun z z1 z2 n n1 n2 => ?_) (fun n n1 n2 z h => ?_) y0 y1 l u see
    · rw [← qB] at z1 z2
      exact S.D.tidy S.R4 S.R5 S.LO S.K S.wide S.back (S.support bids) (z := z) (by linarith [B.1]) (by linarith [B.1])
        (by linarith [B.1]) (by linarith [B.1]) ((S.opened (z := z) (by linarith [B.1]) (by linarith [B.1])).imp (fun h => by omega) fun h i k => h _ (date_le.mpr k))
        n (by omega) (by omega) (by omega)
    · rw [← qB] at h
      have a' := abs_lt.mp h
      exact S.empty z h n (by omega) (by omega)
  refine ⟨fun y y0 y1 q l u _ => ?_,fun y y0 y1 q l u _ see => ?_,fun b l u => ?_⟩
  · rw [e2] at y0
    rw [e1] at y1
    rw [e] at l u
    rw [look]
    refine ⟨members y (by linarith [B.1]) y1 q l u ⟨q,le_rfl,le_self_add,.inl (by simp only [Bool.false_eq_true,ite_false]; exact y0)⟩,?_⟩
    obtain ⟨n,n0,n1,_,sm⟩ := at_floor (j := j) (a := a) (q := q) l
    have nN := date_le.mp (n1.trans u)
    rw [read_same sm]
    exact S.nearby L cell bids un y0 y1 (n := n) (by omega) (by omega)
  · rw [e3] at y0
    rw [e2] at y1
    rw [e] at l u
    rw [e0] at see
    rw [look]
    exact members y y0 (by linarith [B.1]) q l u see
  · rw [e] at l u
    obtain ⟨b',b1,b2,H⟩ := S.quiet L cell bids un low high l u
    refine ⟨b',b1,b2,fun y y0 y1 q l u _ see => ?_⟩
    rw [e3] at y0
    rw [e2] at y1
    rw [e0] at see
    rw [look]
    exact H y y0 y1 q l u see

/-- **A base right of the target which keeps bidding makes a base near the target stand.** -/
theorem Wideland.right (S : Wideland j x A lo a N T r₀ F E) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (bids : ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → bidsAt j (x+(j.s.next.B:ℤ)) true t) {m i : ℕ}
    (b : Stretch j (x+(j.s.next.B:ℤ)) (date a m) (date a i) (j.s.Q/2))
    (flags : ∀ t ∈ Set.Icc (date a m) (date a i), ∀ k < j.s.Q, j.s.process < Ballot.ageAt j (Nineteen.place j.s (x+(j.s.next.B:ℤ)) k) t →
      (j.cell (j.h (Nineteen.place j.s (x+(j.s.next.B:ℤ)) k) t)).2.core.val.growing false = true)
    (Mi : F+rivalN j+2*earlyN j+8000*(j.s.Q*highN j.s) ≤ i) (iE : i+2*earlyN j+10000000002000*(j.s.Q*highN j.s) ≤ E) (mi : m+2*highN j.s+lowN j.s.next ≤ i)
    (un : ∀ z, |z-x| < (j.s.next.B:ℤ) → ∀ t, A ≤ t → t ≤ A+2*j.s.next.high → ¬standing j.r j.h z t) : False := by
  have B := wide_body j
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8,s9⟩ := S.sizes
  obtain ⟨o,ho⟩ : ∃ o, o = x+(j.s.next.B:ℤ) := ⟨_,rfl⟩
  have xo : pt j o (-(j.s.Q:ℤ)) = x := by unfold pt; rw [ho,B.2.2]; ring
  have ro := S.room
  have cs := clear_size S.D.fund (by omega)
  have rp := S.ripe
  have ra := ratio j.s.next
  have wu : warmup j = 50*highN j.s := rfl
  have fl : fallN j = endN j+3*highN j.s+Window.seekN j := rfl
  have od := S.order
  have lg := S.long
  have ti : tidyN j r₀ = r₀+(bareN j+1000*(j.s.Q*highN j.s))+shortN j+3000*(j.s.Q*highN j.s) := rfl
  have fr : rivalN j = bareN j+earlyN j+4000*(j.s.Q*highN j.s) := rfl
  rw [← ho] at b flags
  obtain ⟨r,m₁,N₁,N₂,Z⟩ := S.timing_of (m := m) (i := i) (by omega) (by omega) mi
  have early := S.young Z b (by rw [ho]; linarith [B.1]) (by rw [ho]; linarith [B.1]) false
  obtain ⟨hr,z2,z3,z4,z5,z6,z7,z8,z9,z10,mr,z12⟩ := Z
  have e (n : ℕ) : date (a+r) n = date a (r+n) := date_shift ..
  have lom : lo ≤ date a m := (le_self_add.trans S.D.start).trans (date_le.mpr (Nat.zero_le _))
  have st : date a m+57000000*j.s.high ≤ date a r := by
    refine le_trans (le_of_eq ?_) (date_le.mpr mr)
    rw [date_add]; push_cast; rw [high_cast]
  have Y : Dryzone j x (a+r) N₂ (date a m) := S.D.later (by omega) lom st
  have gone (z : ℤ) (h : |z-x| < (j.s.next.B:ℤ)) (n : ℕ) (n1 : m₁ ≤ n) (n2 : n ≤ N₁) : bare j z (date (a+r) n) := by
    have a' := abs_lt.mp h
    rw [e]
    exact S.empty z h (r+n) (by omega) (by omega)
  have west := S.westcalm L cell bids un (r := r) (m₁ := m₁) (N₁ := N₁) (by omega) (by omega)
  rw [← ho] at west
  obtain ⟨c,c1,c2,_,stand⟩ := right_sends S.init S.G (by rw [xo]; linarith [B.1]) (by rw [xo]; linarith [B.1])
    (by
      rw [e,show r+m₁ = T+(r+m₁-T) by omega,date_add]
      refine add_le_add S.from₀ ?_
      exact_mod_cast (show 533*(j.s.Q*highN j.s) ≤ r+m₁-T by omega))
    (by rw [e]; exact S.inside (by omega)) L cell b rfl flags
    (Y.landRight (z := o) (by rw [ho]; linarith [B.1]) (by rw [ho]))
    (le_trans (by gcongr; norm_num) (by rw [e]; exact st : date a m+57000000*j.s.high ≤ date (a+r) 0)) (N₁ := N₁) (by rw [e,← hr]) (by rw [e,← Nat.add_assoc,← hr]; exact date_lt.mpr (Nat.lt_succ_self _))
    (Y.rim (z := o) (by rw [ho]; linarith [B.1]) (by rw [ho]; linarith [B.1])) S.wide S.K (m₀ := m₁) (by omega) (by omega) (by omega) (by omega)
    early
    (fun n n1 n2 => by rw [xo]; exact gone x (by simpa using (by linarith [B.1] : (0:ℤ) < j.s.next.B)) n n1 n2)
    (fun n n1 n2 z' _ h => by rw [xo,← B.2.2] at h; exact gone z' h n n1 n2)
    (fun y y1 y2 q q1 q2 => by
      rw [e] at q1 q2
      obtain ⟨n,n0,n1,_,sm⟩ := at_floor (j := j) (a := a) (q := q) q1
      have nN := date_le.mp (n1.trans q2)
      have h := S.still L cell bids un (y := y) (by rw [ho,add_mul,← B.2.2] at y1; linarith) (by rw [ho] at y2; exact y2) (n := n) (by omega) (by omega)
      unfold Meek Stage.data at h ⊢
      rw [sm]
      exact h)
    west (u := 0) (tame_right S.R5) (by omega)
    (lo' := lo+2*j.s.high) (fun y yI t t1 t2 => S.D.row (z := pt j o (-(j.s.Q:ℤ))) (by rw [xo]; linarith [B.1]) (by rw [xo]; linarith [B.1]) y yI t
      (le_self_add.trans_lt t1) (t2.trans (by rw [e]; exact date_le.mpr (by omega))))
    (S.back.trans (by rw [e]; exact date_le.mpr (by omega))) le_add_self
    (by
      have := ratio j.s
      have : 402*(j.s.Q*highN j.s) ≤ 403*(j.s.Q*lowN j.s) := by
        have := Nat.mul_le_mul_left j.s.Q this
        linarith
      omega) (S.R4 _ _ _ _) (by omega)
  rw [xo] at stand
  exact un x (by simpa using (by linarith [B.1] : (0:ℤ) < j.s.next.B)) c c1 (c2.trans (by rw [e]; exact S.inside (by omega))) stand

end
end Gacs.Paper.SteadyBirth
