module

public import Cont.Rightpart
public import Cont.Holes

/-! **The arm of a right sender with a rival beyond the target.** As `right_arm`, but the cells y with x-3B < y ≤ x-2B may ask for growth to the
right, except in one interval of two paces within a time W after the arm has reached pitch Q-1. Only the last step of the arm sees such a cell.

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

section look
open Ten (Input Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x : ℤ} {k : Bool} {q : Time}

/-- The outer side is open if no cell in sight there shows a strong wish. -/
theorem openTo_of (H : ∀ r, Ten.nearSide M.B x k r → seenLetter M.L (h r q) → mild k ((z.at' h r q).wish (!k))) : openTo z h x k q := by
  rcases port_place M h x q k with c|⟨r,n,see,c⟩
  · left
    have c' : (z.look h x q).side k = Control.vac s := by
      change z.cell ((ports M.L (Ten.neighborhood M.L M.B (atTime h q) x)).side k) = _
      rw [c,z.vacant]
    rw [c']; rfl
  · right
    have c' : (z.look h x q).side k = z.cell (h r q) := congrArg z.cell c
    rw [c']
    change mild k (if _ then Kind.latent else (z.cell (h r q)).2.wish (!k))
    split
    · unfold mild; cases k <;> decide
    · exact H r n see
end look

variable {p : Design} {d : ℝ} {j : Stage p d} {o y : ℤ} {a N m₀ m₁ n : ℕ} {t v₀ lo W : Time}

/-- **What a right sender asks of the cells beyond the target**, on the dates m₀ to N. The cells up to one body beyond the target cell make no strong
wish. The cells one body further out make no member offer in sight, and after each date they stop to ask for growth for two paces within a pause. -/
structure Westcalm (L : Law j.s j.M) (o : ℤ) (a m₀ N : ℕ) : Prop where
  near : ∀ y, o-((j.s.Q:ℤ)+2)*j.s.B < y → y ≤ o-((j.s.Q:ℤ)+1)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N →
    j.M.L.present (j.h y q) → ¬announces (L.look j.h y q) true ∧ ¬growingTo (L.look j.h y q) true
  outer : ∀ y, o-((j.s.Q:ℤ)+3)*j.s.B < y → y ≤ o-((j.s.Q:ℤ)+2)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N →
    j.M.L.present (j.h y q) → glimpsed j.M j.h (o-(j.s.Q:ℤ)*j.s.B) false y q → ¬announces (L.look j.h y q) true
  silent : ∀ b, date a m₀ ≤ b → b+3*pace j.M 1+(pauseN j:Time) ≤ date a N → ∃ b', b ≤ b' ∧ b' ≤ b+(pauseN j:Time) ∧
    ∀ y, o-((j.s.Q:ℤ)+3)*j.s.B < y → y ≤ o-((j.s.Q:ℤ)+2)*j.s.B → ∀ q, b' ≤ q → q ≤ b'+2*pace j.M 1 →
      j.M.L.present (j.h y q) → glimpsed j.M j.h (o-(j.s.Q:ℤ)*j.s.B) false y q → ¬growingTo (L.look j.h y q) true

theorem Rightsite.arm (S : Rightsite j o a N m₀ n lo) (L : Law j.s j.M) (cell : L.cell = j.cell) (gap : m₀+4*highN j.s ≤ m₁)
    (west : ∀ y, o-((j.s.Q:ℤ)+2)*j.s.B < y → y ≤ o-((j.s.Q:ℤ)+1)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n →
      j.M.L.present (j.h y q) → ¬announces (L.look j.h y q) true ∧ ¬growingTo (L.look j.h y q) true)
    (outer : ∀ y, o-((j.s.Q:ℤ)+3)*j.s.B < y → y ≤ o-((j.s.Q:ℤ)+2)*j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a n →
      j.M.L.present (j.h y q) → glimpsed j.M j.h (o-(j.s.Q:ℤ)*j.s.B) false y q → ¬announces (L.look j.h y q) true)
    (idle : ∀ k : ℕ, 1 ≤ k → k ≤ j.s.Q → ∀ q, date a m₁ ≤ q → q ≤ date a m₁+j.s.high →
      (j.data (o-k*j.s.B) q).kind ≠ .growth false)
    (av : date a m₁ ≤ v₀) (before : ∀ q, date a m₁ ≤ q → q < v₀ → (Control.actor (j.cell (j.h o q))).wish false ≠ .growth false)
    (ready : ∀ q, v₀ ≤ q → q ≤ date a n → Ready (j.cell (j.h o q)) false)
    (word : ∀ q, v₀ ≤ q → q ≤ date a n → ∀ d, Control.Follows (seenAt j o (endIx j.s false) q) d → d.wish false = .growth false)
    (handed : ∀ q, v₀ ≤ q → q ≤ date a n → j.M.L.present (j.h (o-j.s.B) q) → SteadyBirth.fits (L.look j.h (o-j.s.B) q) false)
    (cool : ∃ w, ∀ q, v₀ ≤ q → q ≤ date a n → (j.data o q).core.val.frozen.val = 0 ∧ (j.data o q).core.val.dominant = w)
    (room : v₀+((j.s.Q+3:ℕ):Time)*pace j.M 1+W ≤ date a n)
    (silent : ∀ b, v₀ ≤ b → b ≤ v₀+(j.s.Q:Time)*pace j.M 1 → ∃ b', b ≤ b' ∧ b' ≤ b+W ∧
      ∀ y, o-((j.s.Q:ℤ)+3)*j.s.B < y → y ≤ o-((j.s.Q:ℤ)+2)*j.s.B → ∀ q, b' ≤ q → q ≤ b'+2*pace j.M 1 →
        j.M.L.present (j.h y q) → glimpsed j.M j.h (o-(j.s.Q:ℤ)*j.s.B) false y q → ¬growingTo (L.look j.h y q) true) :
    ∃ b, v₀ ≤ b ∧ b ≤ v₀+((j.s.Q+2:ℕ):Time)*pace j.M 1+W ∧ ∀ q, b ≤ q → q ≤ date a n → ∀ k, k < j.s.Q →
      j.M.L.present (j.h (o-((k+1:ℕ):ℤ)*j.s.B) q) ∧ (j.data (o-((k+1:ℕ):ℤ)*j.s.B) q).kind = .growth false ∧
        siblings (j.data (o-((k+1:ℕ):ℤ)*j.s.B) q).core.val (j.data (o-(k:ℤ)*j.s.B) q).core.val true := by
  have two := two_le j
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have data_eq : ∀ y q, L.at' j.h y q = j.data y q := fun y q => by unfold Law.at'; rw [cell]
  have mb : (j.M.B:ℤ) = j.s.B := rfl
  have up : j.M.P.upper = j.s.high := rfl
  have pa : ∀ m : ℕ, pitchAt j.M o false m = o-(m:ℤ)*j.s.B := fun m => rfl
  have e1 : ((j.s.Q:ℤ)+1)*j.s.B = (j.s.Q:ℤ)*j.s.B+j.s.B := by ring
  have e2 : ((j.s.Q:ℤ)+2)*j.s.B = (j.s.Q:ℤ)*j.s.B+2*j.s.B := by ring
  have e3 : ((j.s.Q:ℤ)+3)*j.s.B = (j.s.Q:ℤ)*j.s.B+3*j.s.B := by ring
  have QB : 2*(j.s.B:ℤ) ≤ (j.s.Q:ℤ)*j.s.B := mul_le_mul_of_nonneg_right (by exact_mod_cast two) B0.le
  obtain ⟨q₀,hq⟩ : ∃ q₀, j.s.Q = q₀+1 := ⟨j.s.Q-1,by omega⟩
  have qz : (q₀:ℤ) = (j.s.Q:ℤ)-1 := by omega
  have mm : date a m₀ ≤ date a m₁ := date_le.mpr (by omega)
  have lead4 : date a m₀+4*j.M.P.upper ≤ date a m₁ := by
    have h := date_le (a := a).mpr gap
    rw [date_add] at h
    refine le_trans (le_of_eq ?_) h
    rw [up,← high_cast]; push_cast; ring
  have lead2 : date a m₀+2*j.M.P.upper ≤ date a m₁ := le_trans (by gcongr; norm_num) lead4
  have F : Land' L j.h o false q₀ (date a m₁) (date a n) := S.land L cell (by omega) le_rfl le_rfl lead4 fun y y0 y1 q l u on _ => by
    rw [qz,show (j.s.Q:ℤ)-1+3 = (j.s.Q:ℤ)+2 by ring] at y0
    rw [qz,show (j.s.Q:ℤ)-1+1 = (j.s.Q:ℤ) by ring] at y1
    rcases le_or_gt y (o-((j.s.Q:ℤ)+1)*j.s.B) with c|c
    · exact west y y0 c q l u on
    · refine S.soft L cell ?_ l u on
      simp only [landIn,Bool.false_eq_true,ite_false,mb]
      exact ⟨c,by linarith⟩
  have G := S.ground L cell (N' := q₀) (t₁ := date a n) (by omega) lead2 le_rfl idle
  have R0 : pitchAt j.M o false 0 = o := by rw [pa]; push_cast; ring
  have R1 : pitchAt j.M o false (0+1) = o-j.s.B := by rw [pa]; push_cast; ring
  have p0 : pt j o 0 = o := by unfold pt; ring
  have nN := S.nN
  have root : Leads' L j.h o false (endAddr j.s false) (date a m₁) 0 v₀ (date a n) := by
    have claimed : ∀ q, date a m₁ ≤ q → q ≤ date a n → claim j o 0 q := fun q l u => by
      obtain ⟨i,i0,i1,_,eq⟩ := at_date l u
      have c := S.st i (by omega) 0 le_rfl (by omega)
      unfold claim member Stage.markAt at c ⊢
      rw [show j.A.h (pt j o 0) q = j.A.h (pt j o 0) (date a i) from eq _]
      exact c
    have pl := left_place (j := j) (o := o)
    refine {
      ready := fun q l u => by rw [R0,cell]; exact ready q l u
      wish := fun q l u v on made => by
        rw [R0] at made
        rw [pl] at made
        rw [cell]
        exact word q l u _ (j.physical _ _ _ made)
      fits := fun q l u on => by rw [R1] at on ⊢; exact handed q l u on
      body := fun q l u g => by
        rw [R0,data_eq] at g
        have c := (claimed q (av.trans l) u).1
        rw [p0] at c
        exact Kind.noConfusion (g.symm.trans c)
      still := cool.imp fun w f q l u _ => by rw [R0,data_eq]; exact f q l u
      addr := fun q l u => by
        rw [R0,data_eq]
        have c := (claimed q (av.trans l) u).2
        rw [p0] at c
        have ea : endAddr j.s false = 0 := rfl
        rw [ea]
        push_cast
        rw [zero_mul,add_zero]
        exact c
      early := fun q l u _ => by rw [R0,cell]; exact before q l u
      chain := fun k h => absurd h (Nat.not_lt_zero _) }
  have H₀ : Hole L j.h o false q₀ 0 0 (date a m₁) (date a n) := fun _ _ _ _ _ _ => yields_left _
  have pp : (0:Time) ≤ pace j.M 1 := zero_le
  obtain ⟨b,vb,bm,Lb⟩ := F.along G le_rfl av root H₀ q₀ le_rfl (by omega) (by
    rw [add_zero,add_zero]
    refine le_trans ?_ (le_self_add.trans room)
    gcongr <;> omega)
  have bu : b ≤ v₀+(j.s.Q:Time)*pace j.M 1 := by
    rcases bm with c|⟨_,c⟩
    · refine c.trans ?_
      gcongr; omega
    · rw [add_zero,← hq] at c; exact c
  obtain ⟨b',bb,bw,sil⟩ := silent b vb bu
  -- the interval of the last step
  have top : b'+2*pace j.M 1 ≤ v₀+((j.s.Q+2:ℕ):Time)*pace j.M 1+W := by
    calc b'+2*pace j.M 1 ≤ v₀+(j.s.Q:Time)*pace j.M 1+W+2*pace j.M 1 := by gcongr; exact bw.trans (by gcongr)
      _ = _ := by push_cast; ring
  have t₂n : b'+2*pace j.M 1 ≤ date a n := top.trans (le_trans (by gcongr; norm_num) room)
  have ab := av.trans vb
  have step4 : b'+4*j.M.P.upper+((3*growDelay+1440:ℕ):Time)*j.M.P.upper ≤ b'+2*pace j.M 1 := by
    have : 4*j.M.P.upper+((3*growDelay+1440:ℕ):Time)*j.M.P.upper ≤ 2*pace j.M 1 := by
      unfold pace
      generalize growDelay = G
      calc _ = ((3*G+1444:ℕ):Time)*j.M.P.upper := by push_cast; ring
        _ ≤ ((2*(3*G+1440+1):ℕ):Time)*j.M.P.upper := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) zero_le
        _ = _ := by push_cast; ring
    rw [add_assoc]; gcongr
  have F₂ : Land' L j.h o false j.s.Q (b'+4*j.M.P.upper) (b'+2*pace j.M 1) :=
    S.land L cell le_rfl ((mm.trans ab).trans bb) t₂n le_rfl fun y y0 y1 q l u on see => by
      have l' := ((mm.trans ab).trans bb).trans l
      have u' := u.trans t₂n
      rcases le_or_gt y (o-((j.s.Q:ℤ)+2)*j.s.B) with c|c
      · exact ⟨outer y y0 c q l' u' on see,sil y y0 c q l u on see⟩
      · exact west y c y1 q l' u' on
  have bs : b ≤ b'+4*j.M.P.upper := bb.trans le_self_add
  have Fl := F₂.flank (m := q₀) (b := b'+4*j.M.P.upper) (by omega) le_rfl
    ⟨fun q l u => Lb.ready q (bs.trans l) (u.trans t₂n),fun q l u => Lb.wish q (bs.trans l) (u.trans t₂n),
      fun q l u => Lb.fits q (bs.trans l) (u.trans t₂n)⟩
  obtain ⟨p',q₁,bp,pq,qe,g,_⟩ := Fl.step (fun _ _ _ _ _ => yields_left _) step4
  have q₁t := qe.trans step4
  have e := pitch_giver (M := j.M) (o := o) (k := false) q₀
  have px : pitchAt j.M o false (q₀+1) = o-(j.s.Q:ℤ)*j.s.B := by rw [pa,← hq]
  have pu : pitchAt j.M o false q₀ = o-(j.s.Q:ℤ)*j.s.B+j.s.B := by rw [pa,qz]; ring
  have warm0 : date a m₀ < date a m₁ := lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (by norm_num) (j.M.P.pos.trans_le j.M.P.ordered))) lead2
  have lin : landIn j.M.B o false j.s.Q (o-(j.s.Q:ℤ)*j.s.B) := by
    simp only [landIn,Bool.false_eq_true,ite_false,mb]; constructor <;> linarith
  obtain ⟨d,bd,dq,Ld⟩ := L.landed (h := j.h) (x := pitchAt j.M o false (q₀+1)) (k := false) (a := date a m₁) (b := b) (t := date a n) (q₁ := q₁)
    j.ok.2 j.ground.regular (limits j.s).2.2.2.2 ab
    (fun τ l u => by rw [px]; exact S.safe _ (by linarith) (by linarith) τ (mm.trans l) u)
    (fun τ l u => by rw [e,pu]; exact S.safe _ (by linarith) (by linarith) τ (mm.trans l) u)
    (fun τ l u bi => by rw [px] at bi ⊢; exact (S.word L cell le_rfl (inner_zone lin) (mm.trans_lt l) u bi).1.1)
    (fun τ l u => by rw [data_eq,pa,← hq]; exact idle j.s.Q (by omega) le_rfl τ l u)
    (by rw [e]; exact fun τ l _ c => Lb.early τ l c) (by rw [e]; exact fun τ l u => Lb.ready τ l u)
    (fun τ l u on => Lb.fits τ l u on) (by rw [e]; exact Lb.still) (by rw [e]; exact Lb.body)
    (by rw [e]; intro τ l u; rw [Lb.addr τ l u]; exact G.span.out q₀)
    (fun τ l u _ => by
      refine openTo_of fun r nr see => ?_
      rw [px] at nr
      simp only [Ten.nearSide,Bool.false_eq_true,ite_false] at nr
      rw [mb] at nr
      have zr : zone j.M.B o false j.s.Q r := by
        simp only [zone,Bool.false_eq_true,ite_false,mb]; constructor <;> linarith [nr.1,nr.2]
      have zl := Rightsite.zone_le (N' := j.s.Q) le_rfl zr
      refine L.wishes_at (a₀ := date a m₀) (a := date a m₁) (t := date a n) j.ok.2 j.ground.regular lead2
        (fun τ l u => S.safe r zl.1 zl.2.le τ l u) (fun σ l u bi => ?_) (fun e' l' u' on' => ?_) (ab.trans l) u see.1
      · rw [(S.word L cell le_rfl zr l u bi).2.2.1 (!false)]; unfold mild; decide
      · have : ¬announces (L.look j.h r e') true ∧ ¬growingTo (L.look j.h r e') true := by
          rcases le_or_gt r (o-((j.s.Q:ℤ)+1)*j.s.B) with c|c
          · exact west r (by linarith [nr.1]) c e' l'.le u' on'
          · refine S.soft L cell ?_ l'.le u' on'
            simp only [landIn,Bool.false_eq_true,ite_false,mb]
            exact ⟨c,zl.2⟩
        exact ⟨this.1,fun _ => this.2⟩)
    ((ab.trans bs).trans (bp.trans pq)) (q₁t.trans t₂n) g
  refine ⟨d,vb.trans bd.le,(dq.trans q₁t).trans top,fun q l u k kQ => ?_⟩
  have key : ∀ k, k < q₀+1 → j.M.L.present (j.h (pitchAt j.M o false (k+1)) q) ∧ (L.at' j.h (pitchAt j.M o false (k+1)) q).kind = .growth false ∧
      siblings (L.at' j.h (pitchAt j.M o false (k+1)) q).core.val (L.at' j.h (pitchAt j.M o false k) q).core.val (!false) := by
    intro k kq
    by_cases km : k < q₀
    · exact Lb.chain k km q (bd.le.trans l) u
    · have ke : k = q₀ := by omega
      subst ke
      have lk := Ld.tie.link Ld.knot l u
      rw [e] at lk
      exact lk
  have := key k (by omega)
  rw [data_eq,data_eq,pa,pa] at this
  exact this

end
end Gacs.Paper.SteadyBirth
