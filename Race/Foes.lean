module

public import Race.Loosen
public import Race.Boxes

/-! §21.11. The growth of an arm in a whole stage. A step fails only if a foe stands near the end of the arm: a cell of another
home which does not lose. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
noncomputable section

namespace Pressure
open Control Trio
open Ten (Input)
variable {g : Goal} {e : Round g} {c : ℤ} {i k l m : Address e.j.s} {r D : Bool} {a b s t u T : Time} {L : Life e} {S v w : ℕ}

/-- A cell of another home than that around c which does not lose to a bidder of size w. -/
def Foe (e : Round g) (c y : ℤ) (s : Time) (w : ℕ) : Prop :=
  Strong e y s w ∧ ¬∃ l : Address e.j.s, y = body e.j c l.val ∧ here e c l s

/-- §21.11. With no foe near its end, the places beside the arm are open. -/
theorem Life.opens (seed : Seeded) (cap : s + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (ok : L.sound s) (pos : 1 ≤ w) (wq : w ≤ 5*e.j.s.Q)
    (old : 10000*w ≤ L.age s) (small : dist e.j i ≤ w) (mid : |body e.j L.c i.val - e.x| ≤ 65*big (installed g).plan e.j.n)
    (no : ∀ x, |x - body e.j L.c i.val| ≤ 6*(e.j.s.B:ℤ) → ¬Foe e L.c x s w) (arm : onArm D i) (st : stands L.round L.c i s)
    (alone : ∀ l : Address e.j.s, onArm D l → dist e.j l = dist e.j i + 1 → ¬stands L.round L.c l s) {y : ℤ}
    (site : Seventeen.site (pitch e (body e.j L.c i.val) (!D)) e.j.s.B D y) (on : e.j.present y s) :
    Loose e y (body e.j L.c i.val) (!D) w s := by
  have B := unitB e
  have capS := le_self_add.trans cap
  have core := (L.core seed (L.after seed capS ok st) capS ok).mark
  have lng := L.long seed (L.after seed capS ok st) capS core (by omega)
  have back : pitch e (body e.j L.c i.val) (!D) = body e.j L.c i.val + sign D*e.j.s.B := by
    cases D <;> simp [pitch,Ten.shift,sign] ; ring
  have ys : if D then body e.j L.c i.val + e.j.s.B ≤ y ∧ y < body e.j L.c i.val + 2*e.j.s.B
      else body e.j L.c i.val - 2*e.j.s.B < y ∧ y ≤ body e.j L.c i.val - e.j.s.B := by
    rw [back] at site
    unfold Seventeen.site Seventeen.strip at site
    cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at site ⊢ <;> omega
  have reach (x : ℤ) (hx : x = y ∨ Ten.nearSide e.j.s.B y (!!D) x) : if D then body e.j L.c i.val + e.j.s.B ≤ x ∧
      x < body e.j L.c i.val + 4*e.j.s.B else body e.j L.c i.val - 4*e.j.s.B < x ∧ x ≤ body e.j L.c i.val - e.j.s.B := by
    rw [Bool.not_not] at hx
    unfold Ten.nearSide at hx
    cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hx ys ⊢ <;> omega
  -- the home itself has nothing there
  have none (l : Address e.j.s) (h : if D then body e.j L.c i.val + e.j.s.B ≤ body e.j L.c l.val ∧
      body e.j L.c l.val < body e.j L.c i.val + 4*e.j.s.B else body e.j L.c i.val - 4*e.j.s.B < body e.j L.c l.val ∧
        body e.j L.c l.val ≤ body e.j L.c i.val - e.j.s.B) : ¬here e L.c l s := by
    intro there
    have eq : body e.j L.c l.val = body e.j L.c i.val + (l.val-i.val)*e.j.s.B := by unfold body; ring
    rw [eq] at h
    have far : if D then i.val + 1 ≤ l.val ∧ l.val < i.val + 4 else i.val - 4 < l.val ∧ l.val ≤ i.val - 1 := by
      cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> constructor <;> nlinarith [B.1]
    have armL : onArm D l := by
      unfold onArm at arm ⊢
      cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm far ⊢ <;> omega
    have dl : dist e.j i + 1 ≤ dist e.j l ∧ dist e.j l ≤ dist e.j i + 3 := by
      unfold onArm at arm; unfold dist
      cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at arm far <;> omega
    have stL : stands L.round L.c l s := by
      refine L.stand l there (le_trans (add_le_add_right ?_ _) lng)
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      exact_mod_cast (by omega : 4096*dist e.j l ≤ 65*L.age s)
    obtain ⟨n,hn⟩ : ∃ n : Address e.j.s, n.val = i.val + sign D := by
      refine ⟨⟨i.val+sign D,?_⟩,rfl⟩
      have p := i.property
      have q := l.property
      rw [Set.mem_Ico] at p q ⊢
      cases D <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] at far ⊢ <;> omega
    obtain ⟨armN,farN⟩ := next_arm hn arm
    exact alone n armN farN (filled (e:=L.round) (k:=n) seed capS ok stL armL armN (by change dist e.j n ≤ dist e.j l; omega))
  have calm (x : ℤ) (hx : x = y ∨ Ten.nearSide e.j.s.B y (!!D) x) : ¬Strong e x s w := by
    intro strong
    have h := reach x hx
    refine no x (by rw [abs_le]; cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h <;> omega) ⟨strong,?_⟩
    rintro ⟨l,rfl,there⟩
    exact none l h there
  refine loosen seed cap pos wq mid (by rw [abs_le]; cases D <;> simp only [Bool.false_eq_true,ite_false,ite_true] at ys <;> omega) on
    (fun germ => ?_) calm
  rcases site with rfl|strip
  · intro eq
    have l1 : (e.j.data (body e.j L.c i.val) s).sprout.addr.val = i.val := st.2.1
    rw [l1] at eq
    let l : Address e.j.s := (e.j.data (pitch e (body e.j L.c i.val) (!D)) s).sprout.addr
    have hl : l.val = i.val + sign D := by
      change i.val = l.val + sign (!D) at eq
      cases D <;> simp [sign] at eq ⊢ <;> omega
    have place : pitch e (body e.j L.c i.val) (!D) = body e.j L.c l.val := by rw [back,hl]; unfold body; ring
    refine none l ?_ ?_
    · rw [←place]; exact reach _ (.inl rfl)
    · unfold here markedAt
      rw [←place]
      exact ⟨germ,rfl⟩
  · exact offgrid seed cap pos ok st old arm strip mid (calm y (.inl rfl)) germ

/-- A step without a foe near by is free. -/
theorem Season.free {a b : Time} (F : Season L S v w a b) (seed : Seeded) {p : Time} {j : ℕ} (ap : a ≤ p) (pos : 1 ≤ w) (wq : w ≤ 5*e.j.s.Q)
    (top : p+(j+1:ℕ)*((2+stride:ℕ)*e.j.s.high) ≤ b) (cap : b + 12288*(e.j.s.Q:Time)*e.j.s.high ≤ e.stop) (old : 10000*w ≤ L.age p)
    (mid : |L.c - e.x| ≤ 62*big (installed g).plan e.j.n)
    (no : ∀ s ∈ Set.Icc (p+(j:Time)*((2+stride:ℕ)*e.j.s.high)) (p+(j+1:ℕ)*((2+stride:ℕ)*e.j.s.high)), ∀ x,
      |x - L.c| ≤ ((armOf e w+6:ℕ):ℤ)*e.j.s.B → ¬Foe e L.c x s w) : L.free D w p j := by
  intro s hs i arm st alone y site on
  have B := unitB e
  have ps : p ≤ s := le_self_add.trans hs.1
  have sb := hs.2.trans top
  have small := (F.cell seed ⟨ap.trans ps,sb⟩ st).1
  have far : |body e.j L.c i.val - L.c| ≤ (armOf e w:ℤ)*e.j.s.B := by
    have : body e.j L.c i.val - L.c = (i.val-center e.j.s)*e.j.s.B := by unfold body; ring
    rw [this,abs_mul,abs_of_pos B.1]
    refine mul_le_mul_of_nonneg_right ?_ B.1.le
    have small := dist_arm small
    unfold dist at small
    rw [abs_le]; omega
  have wide : 2*|body e.j L.c i.val - L.c| ≤ 6*big (installed g).plan e.j.n := by
    have h : body e.j L.c i.val - L.c = (i.val-center e.j.s)*e.j.s.B := by unfold body; ring
    have bigQ : (big (installed g).plan e.j.n:ℤ) = (e.j.s.Q:ℤ)*e.j.s.B := by exact_mod_cast (limits e.j.s).1
    have pi' := i.property
    rw [Set.mem_Ico] at pi'
    rw [h,abs_mul,abs_of_pos B.1,bigQ,←mul_assoc,←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ B.1.le
    rw [Int.abs_eq_natAbs]
    unfold center; omega
  refine Life.opens seed ((add_le_add_left sb _).trans cap) (F.ok.earlier sb) pos wq (old.trans (F.ages seed ap ps sb)) small ?_ (fun x hx => no s hs x ?_)
    arm st alone site on
  · have wide : |body e.j L.c i.val - L.c| ≤ 3*big (installed g).plan e.j.n := by omega
    rw [abs_le] at wide mid ⊢; omega
  · push_cast
    rw [abs_le] at far hx ⊢
    constructor <;> nlinarith

end Pressure
end
end Gacs.Paper.Frontier.Time19.Chase
#print axioms Gacs.Paper.Frontier.Time19.Chase.Pressure.Season.free
