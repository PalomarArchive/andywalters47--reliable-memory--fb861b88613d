module

public import Chan.Yield
public import Chan.Front
public import Cont.Newborn

/-! **One pitch of a growth arm under the candidate law.** Beside a steady sender with a calm far side the next base is occupied
within 2·growDelay + 1170 periods. Whatever stands there at the start is pressed out and may be followed by at most one rival. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Chan
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control Gap15
open Ten (Input Rob)
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {M : Rob S D} {z : Law s M} {h : History ℤ S} {x y : ℤ} {a b e o v t : Time} {k : Bool}

/-- What the blockers in the strip read and how they are born. -/
structure Pressing (z : Law s M) (h : History ℤ S) (x : ℤ) (k : Bool) (a t : Time) : Prop extends Stand z h x k a t where
  bare : barren M h x k a t
  strip : ∀ y, Seventeen.site x M.B k y → ∀ q, a ≤ q → q ≤ t → guard M h y q true
  served : ∀ y, Seventeen.site x M.B k y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) →
    settled ((z.at' h (giver M x k) q).req k) → Served (z.look h y q) (!k)
  new : ∀ y, Seventeen.site x M.B k y → ∀ q, a ≤ q → q ≤ t → Ten.birth M.L h y q → firstRead (z.at' h y q)
  src : ∀ y, Seventeen.site x M.B k y → ∀ q, a ≤ q → q ≤ t → M.L.present (h y q) → ∀ j, gOrder (z.look h y q) j →
    ((z.look h y q).side j).2.core.val.age.val+48 < s.U

namespace Pressing
variable (w : Pressing z h x k a t)
include w

theorem asks {q : Time} (l : a+612*M.P.upper ≤ q) (u : q ≤ t) :
    settled ((z.at' h (giver M x k) q).req k) := by
  have y : Ten.shift (giver M x k) k M.B = x := by cases k <;> simp [giver,Ten.shift]
  have run : IntervalChecks M h (giver M x k) a q :=
    ⟨w.pass,w.legal.right,w.legal.finite,fun _ p₀ p₁ => (w.donor _ p₀ (p₁.trans u)).1,fun _ p₀ p₁ => w.clear _ p₀ (p₁.trans u)⟩
  exact z.announced (j := k) run (fun q f g => z.apart (by rw [y]; exact w.bare q f (g.trans u))) (fun q p₀ p₁ => w.wish q p₀ (p₁.trans u)) l

/-- Each blocker leaves in time. -/
theorem goes (g : Seventeen.site x M.B k y) (l : a+612*M.P.upper ≤ b)
    (r : b+((growDelay+269:ℕ):Time)*M.P.upper ≤ t) : ∃ q, b ≤ q ∧ q ≤ b+((growDelay+269:ℕ):Time)*M.P.upper ∧ ¬M.L.present (h y q) := by
  by_contra! stay
  have ab : a ≤ b := le_self_add.trans l
  exact z.must_leaveC (b := b) (t := b+((growDelay+269:ℕ):Time)*M.P.upper) (k := k) (y := y)
    ⟨w.pass,w.legal.right,w.legal.finite,stay,fun q p₀ p₁ => w.strip y g q (ab.trans p₀) (p₁.trans r)⟩
    (fun q p₀ p₁ => w.served y g q (ab.trans p₀) (p₁.trans r) (stay q p₀ p₁) (w.asks (l.trans p₀) (p₁.trans r))) le_rfl

/-- The next blocker, and its whole life: born at b, in sight on [o,e), asleep on [e,v), gone at v. The arm then wins. -/
theorem second (g : Seventeen.site x M.B k y) (l : a+612*M.P.upper ≤ b)
    (birth : Ten.birth M.L h y b) (sw : switch h y b) (there : M.L.present (h y b))
    (r : b+((growDelay+269:ℕ):Time)*M.P.upper+7*M.P.upper ≤ t) : False := by
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  have ab : a ≤ b := le_self_add.trans l
  have room := le_self_add.trans r
  have big : (5:Time) ≤ ((growDelay+269:ℕ):Time) := by exact_mod_cast (by decide : 5 ≤ growDelay+269)
  have ratio := w.ratio
  have two : b+2*M.P.upper ≤ t :=
    (add_le_add_right (mul_le_mul_of_nonneg_right ((by norm_num : (2:Time) ≤ 5).trans big) zero_le) _).trans room
  obtain ⟨o,bo,ob,so,yo,same⟩ := z.wakens w.pass w.legal (fun q p₀ p₁ => w.strip y g q (ab.trans p₀) p₁) there sw
    (w.new y g b ab (le_self_add.trans two) birth) two (fun q p₀ p₁ p₂ => w.src y g q (ab.trans p₀.le) p₁ p₂)
  have ao := ab.trans bo.le
  obtain ⟨m,bm,mt,off⟩ := w.goes g l room
  have om : o ≤ m := by
    by_contra! q
    exact off (same m bm q ▸ there)
  have lo : (z.at' h y o).kind.live := yo.1.1
  obtain ⟨e,oe,em,_,dark,lit⟩ := firstExit w.legal.right w.legal.finite (P := fun v => (z.cell v).2.kind.live) om lo
    (fun q => off ((z.present _).mpr q.1))
  have mt' := mt.trans room
  have et := em.trans mt'
  have clean : ∀ q, a ≤ q → q ≤ t → guard M h y q true := w.strip y g
  have long := z.shows w.pass w.legal oe (fun q p₀ p₁ => clean q (ao.trans p₀) (p₁.trans et)) so yo lit dark
  obtain ⟨lat,dy,_⟩ := z.falls w.pass w.legal oe (clean e (ao.trans oe.le) et) lit dark
  have ask : ∀ q, b ≤ q → q ≤ t → settled ((z.at' h (giver M x k) q).req k) := fun q p₀ p₁ => w.asks (l.trans p₀) p₁
  have wide : o+8*M.P.upper < e := by
    refine lt_of_le_of_lt (add_le_add_right ?_ _) long
    calc
      8*M.P.upper = 4*(2*M.P.upper) := by ring
      _ ≤ 4*(3*M.P.lower) := mul_le_mul_of_nonneg_left ratio zero_le
      _ ≤ 48*M.P.lower := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have here : M.L.present (h y e) := (z.present _).mpr (by change (z.at' h y e).kind ≠ _; rw [lat]; decide)
  -- it is gone two periods after it fell asleep
  have eu : e+2*M.P.upper ≤ t := by
    refine le_trans ?_ r
    calc
      _ ≤ b+((growDelay+269:ℕ):Time)*M.P.upper+2*M.P.upper := add_le_add_left (em.trans mt) _
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have onLit : ∀ q, o ≤ q → q < e → M.L.present (h y q) := fun q p₀ p₁ => (z.present _).mpr (lit q p₀ p₁).1
  obtain ⟨m',em',mt'',off'⟩ : ∃ q, e ≤ q ∧ q ≤ e+2*M.P.upper ∧ ¬M.L.present (h y q) := by
    by_contra! stay
    have all : ∀ q, o ≤ q → q ≤ e+2*M.P.upper → M.L.present (h y q) := fun q p₀ p₁ =>
      (lt_or_ge q e).elim (onLit q p₀) (fun p₂ => stay q p₂ p₁)
    exact z.napC (o := o) (t := e+2*M.P.upper) (k := k)
      ⟨w.pass,w.legal.right,w.legal.finite,all,fun q p₀ p₁ => clean q (ao.trans p₀) (p₁.trans eu)⟩
      (fun q p₀ p₁ => w.served y g q (ao.trans p₀) (p₁.trans eu) (all q p₀ p₁) (ask q (bo.le.trans p₀) (p₁.trans eu)))
      ((add_le_add_right (le_mul_of_one_le_left' (by norm_num)) _).trans wide.le) lat dy le_rfl
  obtain ⟨v,ev,vm,_,gone,stood⟩ := firstExit w.legal.right w.legal.finite (P := M.L.present) em' here off'
  have ve : v ≤ e+2*M.P.upper := vm.trans mt''
  have o₁ : o ≤ o+4*M.P.upper := le_self_add
  have vt : v+5*M.P.upper ≤ t := by
    refine le_trans ?_ r
    calc
      _ ≤ e+2*M.P.upper+5*M.P.upper := add_le_add_left ve _
      _ = e+7*M.P.upper := by ring
      _ ≤ _ := add_le_add_left (em.trans mt) _
  exact w.toStand.won (o := o+4*M.P.upper) (fun q p r => w.bare q p (r.trans vt)) g (l.trans (bo.le.trans (oe.le.trans ev.le))) vt (ao.trans o₁)
    (by
      refine lt_of_le_of_lt ?_ wide
      calc
        o+4*M.P.upper+3*M.P.upper = o+7*M.P.upper := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) ev.le ve
    (fun q p₀ p₁ => (z.live_iff _).mp (lit q (o₁.trans p₀) p₁))
    (fun q p₀ p₁ => by
      have qt := p₁.le.trans et
      refine z.claim_showsC (b := o) (k := k)
        ⟨w.pass,w.legal.right,w.legal.finite,fun u i j => onLit u i (j.trans_lt p₁),fun u i j => clean u (ao.trans i) (j.trans qt)⟩
        (fun u i j => w.served y g u (ao.trans i) (j.trans qt) (onLit u i (j.trans_lt p₁)) (ask u (bo.le.trans i) (j.trans qt)))
        (fun u i j => lit u i (j.trans_lt p₁)) p₀)
    (fun q p₀ p₁ => (lt_or_ge q e).elim (onLit q (o₁.trans p₀)) (fun p₂ => stood q p₂ p₁)) gone

/-- **One pitch.** -/
theorem fills (long : a+((2*growDelay+1170:ℕ):Time)*M.P.upper ≤ t) : False := by
  have pos : 0 < M.P.upper := M.P.pos.trans_le M.P.ordered
  let G : Time := ((growDelay+269:ℕ):Time)*M.P.upper
  have sum : a+612*M.P.upper+5*M.P.upper+G+5*M.P.upper+G+7*M.P.upper ≤ t := by
    refine le_trans ?_ long
    have e : a+612*M.P.upper+5*M.P.upper+G+5*M.P.upper+G+7*M.P.upper = a+((2*growDelay+1167:ℕ):Time)*M.P.upper := by
      dsimp only [G]; push_cast; ring
    rw [e]
    refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ zero_le) _
    exact_mod_cast (by omega : 2*growDelay+1167 ≤ 2*growDelay+1170)
  have p₅ : a+612*M.P.upper+5*M.P.upper+G+5*M.P.upper+G ≤ t := le_self_add.trans sum
  have p₄ : a+612*M.P.upper+5*M.P.upper+G+5*M.P.upper ≤ t := le_self_add.trans p₅
  have p₃ : a+612*M.P.upper+5*M.P.upper+G ≤ t := le_self_add.trans p₄
  have p₂ : a+612*M.P.upper+5*M.P.upper ≤ t := le_self_add.trans p₃
  obtain ⟨c,ac,ct,y,g,on⟩ := w.toStand.attempt w.bare le_rfl p₂
  obtain ⟨m,cm,mt,off⟩ := w.goes g ac ((add_le_add_left ct _).trans p₃)
  obtain ⟨v,cv,vm,_,gone,stood⟩ := firstExit w.legal.right w.legal.finite (P := M.L.present) cm on off
  have vb : v ≤ a+612*M.P.upper+5*M.P.upper+G := vm.trans (mt.trans (add_le_add_left ct _))
  obtain ⟨q,vq,qv,y',g',on'⟩ := w.toStand.attempt w.bare (ac.trans cv.le) ((add_le_add_left vb _).trans p₄)
  obtain ⟨b,vb',bq,birth⟩ := next_site w.legal g g' cv vq stood gone on'
  have bt : b ≤ a+612*M.P.upper+5*M.P.upper+G+5*M.P.upper := bq.trans (qv.trans (add_le_add_left vb _))
  obtain ⟨d,v₀,q₀,nq⟩ := id birth
  exact w.second g' (ac.trans (cv.le.trans vb')) birth (Or.inr ⟨v₀,q₀,fun q => nq (q ▸ d)⟩) d
    ((add_le_add_left (add_le_add_left bt _) _).trans sum)

end Pressing
end
end Gacs.Paper.SteadyBirth.Chan
