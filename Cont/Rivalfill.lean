module

public import Cont.Rivalland
public import Cont.Seatbare

/-! **The last pitch of the rival's arm fills**, and stays filled up to the last growth age of the row, once the bases which overlap the target's body are bare
(`Rivalsite.fills`).

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o y z : ℤ} {a N n m₀ N₁ n₂ : ℕ} {a₁ a₂ t b T₂ lo : Time}

namespace Rivalsite
variable (S : Rivalsite j o a N m₀ N₁ lo)
include S

omit S in
theorem pitch_last (Q2 : 2 ≤ j.s.Q) : pitchAt j.M (rootAt j o) true (j.s.Q-1) = o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B := by
  obtain ⟨m,hm⟩ : ∃ m, j.s.Q-1 = m+1 := ⟨j.s.Q-2,by omega⟩
  have : (m:ℤ) = (j.s.Q:ℤ)-2 := by omega
  rw [hm,pitch_eq,this]; ring

/-- **The land around the last pitch**, from the date n₂ on, when all bases which reach it are bare. -/
theorem last_land (L : Law j.s j.M) (cell : L.cell = j.cell) (mn : m₀ ≤ n₂) (lead : date a n₂+4*j.s.high ≤ a₂) (tN : t ≤ date a N₁)
    (E : ∀ z, o < z → z ≤ o+2*((j.s.Q:ℤ)*j.s.B)+j.s.B → ∀ n, n₂ ≤ n → n ≤ N₁ → bare j z (date a n)) :
    Land' L j.h (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) true 1 a₂ t := by
  have two := (stages j.s).1
  have B := wide_body j
  have rt := rootAt_eq (j := j) (o := o)
  have nn : date a N₁ ≤ date a N := date_le.mpr S.bases.le
  have m2 : date a m₀ ≤ date a n₂ := date_le.mpr mn
  have z0 : date a 0 ≤ date a n₂ := date_le.mpr (Nat.zero_le _)
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at' Stage.data; rw [cell]
  have look (y : ℤ) (q : Time) : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  have warm : j.M.P.upper < date a n₂ := S.warm.trans_le m2
  have inz : ∀ {y}, zone j.M.B (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) true 1 y →
      o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B < y ∧ y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B := by
    intro y g
    simp only [zone,ite_true,mb] at g
    exact ⟨g.1,by push_cast at g; linarith [g.2]⟩
  have clear : ∀ y, (y = o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B ∨ zone j.M.B (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) true 1 y) →
      ∀ q, date a n₂ ≤ q → q ≤ t → guard j.M j.h y q true := by
    rintro y g q l u
    have h : o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B ≤ y ∧ y < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B := by
      rcases g with rfl|g
      · exact ⟨le_rfl,by linarith [B.1]⟩
      · exact ⟨(inz g).1.le,(inz g).2⟩
    exact S.safe (by rw [rt]; linarith [B.1,B.2.1,B.2.2]) h.2 q (z0.trans l) (u.trans (tN.trans nn))
  -- a member at y, at pitch r of its row
  have member_off : ∀ {y q}, date a n₂ ≤ q → q ≤ t → o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B < y → ∀ r : ℤ, 0 ≤ r → r < j.s.Q →
      y-r*j.s.B ≤ o+2*((j.s.Q:ℤ)*j.s.B)+j.s.B → ¬claim j (y-r*j.s.B) r q := by
    intro y q l u y0 r r0 rQ hi c
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l (u.trans tN)
    have rB : r*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B.1.le
    have eQ : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
    refine E _ (by linarith [B.1,B.2.1,B.2.2]) hi i i0 i1 r ?_
    unfold claim member Stage.markAt at c ⊢
    rwa [show j.A.h (pt j (y-r*j.s.B) r) q = j.A.h (pt j (y-r*j.s.B) r) (date a i) from eq _] at c
  refine Land'.of_kinds (a₀ := date a n₂) j.ok.2 j.ground.regular (limits j.s).2.2.2.2 j.fills.vacancy
    (by have := j.fills.rule; rwa [show (fun v => Control.raw (L.cell v)) = j.issuer.fields by rw [cell]; rfl])
    (by rw [up]; exact lead) clear (fun y g q l u => by
      have g' := abs_le.mp (show |y-(o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B)| ≤ (j.s.B:ℤ) from g)
      exact S.safe (by rw [rt]; linarith [B.1,B.2.1,B.2.2,g'.1]) (by linarith [B.1,g'.2]) q (z0.trans l) (u.trans (tN.trans nn)))
    (fun y g q l u on => ?_)
    (fun y g q l u b => stage_source L cell (warm.trans_le (le_self_add.trans (lead.trans l.le)))
      (clear y (.inr (inner_zone (inner1_inner g))) q (le_self_add.trans (lead.trans l.le)) u) b)
    (fun y g σ l u b => by
      rw [data_eq]
      exact stage_word (warm.trans l) (clear y (.inr g) σ l.le u) b)
    (fun y g q l u _ germ wk => ?_)
    (fun h => Bool.noConfusion h)
    (fun y g ng q l u on _ => ⟨fun an => ?_,fun h => Bool.noConfusion h⟩)
  · simp only [landIn,ite_true,mb] at g
    push_cast at g
    rw [data_eq]
    obtain ⟨i,i0,i1,_,eq⟩ := at_date l (u.trans tN)
    have same : j.data y q = j.data y (date a i) := by unfold Stage.data; rw [eq]
    cases h : (j.data y q).kind with
    | member =>
      obtain ⟨r,r0,rQ,c,_,_⟩ := claim_of (j := j) (y := y) (t := q) h
      have rB : 0 ≤ r*(j.s.B:ℤ) := mul_nonneg r0 B.1.le
      exact (member_off l u g.1 r r0 rQ (by linarith [B.1,g.2]) c).elim
    | growth D =>
      cases D
      · left; unfold mild; decide
      · right
        rw [same] at h
        obtain ⟨m,_,_,ym,_,_⟩ := S.arm_own (by linarith [B.1,B.2.1,B.2.2,g.1]) (by linarith [g.2]) (mn.trans i0) (i1.trans S.bases.le) (.inr h)
        refine ⟨⟨(m:ℤ)-(j.s.Q-1),?_⟩,rfl⟩
        rw [ym,rt,mb]; ring
    | vac => left; unfold mild; decide
    | latent => left; unfold mild; decide
    | germ => left; unfold mild; decide
    | channel D => left; cases D <;> (unfold mild; decide)
  · rw [data_eq] at germ ⊢
    have g' := zone1_zone g
    have c := clear y (.inr g')
    have m := germ_mute (j := j) warm (le_trans (by gcongr; exact le_mul_of_one_le_left zero_le (by norm_num)) (lead.trans l))
      (fun τ l' u' => c τ l' (u'.trans u)) germ (by rw [← cell]; exact wk)
    have cut := S.own.fund.fit.2
    have cs : shrinkAges = 10200000000 := rfl
    rw [cs] at cut
    omega
  · rw [look] at an
    have h := inz g
    have far : o+2*((j.s.Q:ℤ)*j.s.B) ≤ y := by
      by_contra! c
      refine ng ?_
      simp only [landIn,ite_true,mb]
      push_cast
      exact ⟨h.1,by linarith⟩
    obtain ⟨r,r0,rQ,c,_,ad⟩ := claim_of (j := j) (y := y) (t := q) an.1.2.1
    rcases eq_or_lt_of_le r0 with rz|r1
    · exact end_quiet (dir := false) an.1.2.1 (ad.trans rz.symm) an
    · have rB : (1:ℤ)*j.s.B ≤ r*j.s.B := mul_le_mul_of_nonneg_right (by omega) B.1.le
      exact member_off l u h.1 r r0 rQ (by linarith [h.2]) c

/-- **Pitch Q fills.** Pitch Q-1 leads from b to t, and from n₂ on all bases near pitch Q are bare. -/
theorem fills (L : Law j.s j.M) (cell : L.cell = j.cell) (m2 : m₀ ≤ n₂) (a0 : date a m₀+2*j.s.high ≤ a₁) (ab : a₁ ≤ b) (tN : t ≤ date a N₁)
    (Le : Leads' L j.h (rootAt j o) true (endAddr j.s true) a₁ (j.s.Q-1) b t)
    (E : ∀ z, o < z → z ≤ o+2*((j.s.Q:ℤ)*j.s.B)+j.s.B → ∀ n, n₂ ≤ n → n ≤ N₁ → bare j z (date a n))
    (bT : b ≤ T₂) (lead : date a n₂+4*j.s.high ≤ T₂) (long : T₂+((3*growDelay+1440:ℕ):Time)*j.s.high+j.s.high ≤ t)
    (idle : ∀ q, a₁ ≤ q → q ≤ a₁+j.s.high → (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) q).kind ≠ .growth true)
    (off : ∀ y, o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B ≤ y → y < o+2*((j.s.Q:ℤ)*j.s.B) → ∀ q, T₂ ≤ q → q ≤ t → ¬shielded (j.data y q)) :
    ∀ q, T₂+((3*growDelay+1440:ℕ):Time)*j.s.high+j.s.high ≤ q → q ≤ t →
      j.M.L.present (j.h (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) q) ∧ (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) q).kind = .growth true ∧
        siblings (j.data (o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B) q).core.val (j.data (pitchAt j.M (rootAt j o) true (j.s.Q-1)) q).core.val false := by
  have two := (stages j.s).1
  have B := wide_body j
  have rt := rootAt_eq (j := j) (o := o)
  have nn : date a N₁ ≤ date a N := date_le.mpr S.bases.le
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at' Stage.data; rw [cell]
  have up : j.M.P.upper = j.s.high := rfl
  have pl := pitch_last (j := j) (o := o) (by omega)
  obtain ⟨x,hx⟩ : ∃ x, x = o+2*((j.s.Q:ℤ)*j.s.B)-j.s.B := ⟨_,rfl⟩
  have gx : giver j.M x true = pitchAt j.M (rootAt j o) true (j.s.Q-1) := by
    rw [pl,hx]
    unfold giver Ten.shift
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    change _-(j.s.B:ℤ) = _
    ring
  have xl : x = o+(j.s.Q:ℤ)*j.s.B+((j.s.Q:ℤ)-1)*j.s.B := by rw [hx]; ring
  have xp : pitchAt j.M (rootAt j o) true (j.s.Q-1+1) = x := by rw [pitch_eq,xl]; push_cast [Nat.cast_sub (show 1 ≤ j.s.Q by omega)]; ring
  have x0 : rootAt j o ≤ x := by rw [rt,hx]; linarith [B.1,B.2.1,B.2.2]
  have x1 : x < o+2*((j.s.Q:ℤ)*j.s.B)+2*j.s.B := by rw [hx]; linarith [B.1]
  have m0 : date a m₀ ≤ a₁ := le_self_add.trans a0
  have z0 : date a 0 ≤ date a m₀ := date_le.mpr (Nat.zero_le _)
  have bt : T₂ ≤ t := le_self_add.trans (le_self_add.trans long)
  have guard₁ : ∀ τ, a₁ ≤ τ → τ ≤ t → guard j.M j.h x τ true := fun τ l u => S.safe x0 x1 τ (z0.trans (m0.trans l)) (u.trans (tN.trans nn))
  have guard₀ : ∀ τ, a₁ ≤ τ → τ ≤ t → guard j.M j.h (giver j.M x true) τ true := fun τ l u => by
    rw [gx,pl]
    exact S.safe (by rw [rt]; linarith [B.1,B.2.1,B.2.2]) (by linarith [B.1]) τ (z0.trans (m0.trans l)) (u.trans (tN.trans nn))
  have new : ∀ τ, a₁ < τ → τ ≤ t → Ten.birth j.M.L j.h x τ → (L.at' j.h x τ).kind = .latent := fun τ l u b =>
    (S.birth_word L cell x0 x1 (m0.trans l.le) (u.trans (tN.trans nn)) b).1.1
  have fits' : ∀ τ, b ≤ τ → τ ≤ t → j.M.L.present (j.h x τ) → SteadyBirth.fits (L.look j.h x τ) true := fun τ l u on => by
    have := Le.fits τ l u
    rw [xp] at this
    exact this on
  have out : ∀ τ, b ≤ τ → τ ≤ t → if true then center j.s ≤ (L.at' j.h (giver j.M x true) τ).core.val.addr.val
      else (L.at' j.h (giver j.M x true) τ).core.val.addr.val ≤ center j.s := fun τ l u => by
    rw [gx,Le.addr τ l u]
    exact (span_end j.s true).out _
  rw [← hx] at idle off ⊢
  -- from one growth cell on the pitch stays filled
  have keep : ∀ {d a'}, Landed L j.h x true a' d t → ∀ q, d ≤ q → q ≤ t → j.M.L.present (j.h x q) ∧ (j.data x q).kind = .growth true ∧
      siblings (j.data x q).core.val (j.data (pitchAt j.M (rootAt j o) true (j.s.Q-1)) q).core.val false := by
    intro d a' Ld q l u
    have h := Ld.tie.link Ld.knot l u
    rw [gx,data_eq,data_eq] at h
    exact h
  by_cases some : ∃ q₁, a₁ ≤ q₁ ∧ q₁ ≤ T₂+j.s.high ∧ (j.data x q₁).kind = .growth true
  · obtain ⟨q₁,q1,q2,g⟩ := some
    have q1t : q₁ ≤ t := q2.trans (le_trans (by gcongr; exact le_self_add) long)
    obtain ⟨d,bd,dq,Ld⟩ := L.landed (x := x) (k := true) (a := a₁) (b := b) (t := t) j.ok.2 j.ground.regular (limits j.s).2.2.2.2 ab guard₁ guard₀ new
      (fun τ l u => by rw [data_eq]; exact idle τ l u) (by rw [gx]; exact fun τ l _ c => Le.early τ l c) (by rw [gx]; exact Le.ready) fits'
      (by rw [gx]; exact Le.still) (by rw [gx]; exact Le.body) out
      (fun τ l u sm => by
        have on : j.M.L.present (j.h x τ) := by
          refine (L.present _).mpr fun h => ?_
          have h' : (L.at' j.h x τ).kind = .vac := h
          rcases sm with c|c
          · exact Kind.noConfusion (c.symm.trans h')
          · exact Kind.noConfusion (c.1.symm.trans h')
        rw [data_eq] at sm
        rw [xl] at sm on ⊢
        exact S.bases.open L cell (l := (j.s.Q:ℤ)-1) (by omega) (by omega) S.warm (a0.trans (ab.trans l)) (u.trans tN)
          (fun y y0 y1 q l u => S.safe (by rw [rt]; linarith [B.1]) (by linarith [B.1]) q (z0.trans l) (u.trans nn)) on sm)
      q1 q1t (by rw [data_eq]; exact g)
    exact fun q l u => keep Ld q (dq.trans (q2.trans (le_trans (by gcongr; exact le_self_add) l))) u
  · push Not at some
    have F := S.last_land L cell m2 lead tN E
    have P0 : pitchAt j.M (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) true 0 = pitchAt j.M (rootAt j o) true (j.s.Q-1) := by
      rw [pl]; unfold pitchAt; simp
    have P1 : pitchAt j.M (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) true (0+1) = x := by
      rw [hx]; unfold pitchAt; simp only [ite_true]
      change _+((0+1:ℕ):ℤ)*(j.s.B:ℤ) = _
      push_cast; ring
    have Se : Sends L j.h (o+2*((j.s.Q:ℤ)*j.s.B)-2*j.s.B) true 0 T₂ t := by
      refine ⟨fun q l u => by rw [P0]; exact Le.ready q (bT.trans l) u,fun q l u v on made => ?_,fun q l u on => ?_⟩
      · rw [P0] at made; exact Le.wish q (bT.trans l) u v on made
      · rw [P1] at on ⊢; exact fits' q (bT.trans l) u on
    have K := F.flank (m := 0) le_rfl le_rfl Se
    rw [P1] at K
    have aT : a₁ ≤ T₂ := ab.trans bT
    obtain ⟨d,_,dT,Ld⟩ := K.reach' le_rfl (fun τ l u => guard₁ τ (aT.trans l) u) (fun τ l u => new τ (aT.trans_lt l) u)
      (fun τ l u => by rw [data_eq]; exact some τ (aT.trans l) u) (fun τ l u => absurd u (not_lt.mpr l))
      (by rw [gx]; exact Le.still.part bT le_rfl) (by rw [gx]; exact fun τ l u => Le.body τ (bT.trans l) u)
      (fun τ l u => out τ (bT.trans l) u) le_rfl
      (fun y g q l u _ => by
        rw [data_eq]
        have r : x ≤ y ∧ y < x+j.s.B := by
          rcases g with rfl|g
          · exact ⟨le_rfl,by linarith [B.1]⟩
          · simp only [Seventeen.strip,ite_true] at g
            exact ⟨g.1.le,g.2⟩
        exact off y r.1 (by have := r.2; rw [hx] at this; linarith) q l (u.trans (le_self_add.trans long)))
      (le_self_add.trans long)
    exact fun q l u => keep Ld q (dT.trans (le_self_add.trans l)) u

end Rivalsite
end
end Gacs.Paper.SteadyBirth
