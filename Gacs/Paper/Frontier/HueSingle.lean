module

public import Gacs.Paper.Frontier.HueHook
public import Gacs.Paper.Frontier.HueSameRow

/-! §21.12. Between two dates at which the front cell hangs on rows of one date with homes close to each other the front stays on one grid. -/

@[expose] public section

namespace Gacs.Paper.Frontier.HueFilm
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus Cradle.Splice Control FirstHue
open scoped Classical ENNReal Control
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

section run
variable {p : Design} {δ : ℝ} {r : Stage p δ}
variable {σ : ℤ} {J M : Bool} {lo hi lo' hi' : ℤ} {n : ℕ} {T : ℕ → Time} (R : Run r σ J M lo hi lo' hi' n T)
include R

/-- `Trace.order` seen from the side σ. -/
theorem Run.sorted {on off : ℤ → Time → Prop} (h₁ : ∀ x v, on x v → r.present x v) (h₂ : ∀ x v, off x v → r.present x v)
    (apart : ∀ x v, on x v → ¬off x v) {x y z w : ℤ} {v u : Time} (X : Trace on r.M.B x v z u) (Y : Trace off r.M.B y v w u)
    (lt : σ*x < σ*y) : σ*z < σ*w := by
  have w0 := R.width
  have legal (v : Time) (a b : ℤ) (ha : on a v ∨ off a v) (hb : on b v ∨ off b v) (ab : a < b) : a+(r.M.B:ℤ) ≤ b :=
    r.ground.regular.legal v _ _ (ha.elim (h₁ _ _) (h₂ _ _)) (hb.elim (h₁ _ _) (h₂ _ _)) ab
  rcases R.pm with rfl|rfl
  · have := Trace.order w0 legal apart X Y (by linarith)
    linarith
  have := Trace.order w0 (fun v a b ha hb => legal v a b ha.symm hb.symm) (fun a v h k => apart a v k h) Y X (by linarith)
  linarith

/-- What stands at two dates in a row stands between them. -/
theorem Run.span {i : ℕ} (hin : i < n) {d : Bool} {z x : ℤ} (l : lo' ≤ z) (h : z ≤ hi') (near : |x-σ*z| ≤ 8*(r.M.B:ℤ))
    (a : Tinted r d x (T i)) (b : Tinted r d x (T (i+1))) : ∀ s ∈ Set.Icc (T i) (T (i+1)), Tinted r d x s := by
  intro s hs
  rcases hs.2.eq_or_lt with e|lt
  · exact e ▸ b
  unfold Tinted Stage.present at a ⊢
  rwa [R.still hin l h near hs.1 lt]

variable {m k : ℕ} {a e : ℤ} {q c : ℕ → ℤ} (X : R.film.Front m k a e q c) (kn : k ≤ n) (la : lo'+r.M.B ≤ a) (eh : e+8*r.M.B ≤ hi')
include X kn la eh

theorem Run.right_step {i : ℕ} (mi : m ≤ i) (ik : i < k) {x y : ℤ} (hx : c (i+1) ≤ σ*x)
    (Y : Trace (Tinted r M) r.M.B x (T (i+1)) y (T i)) : c i ≤ σ*y := by
  have w := R.width
  have hin : i < n := by omega
  have P := X.pair (i+1) (by omega) ik
  have lt := P.lt
  have cap := X.cap (i+1) (by omega) ik
  have floor := X.floor (i+1) (by omega) ik
  have l1 : lo' ≤ q (i+1) := by omega
  have l2 : q (i+1) ≤ hi' := by omega
  have le := (R.reel.lt i hin).le
  have good : R.film.good i (σ*y) := by
    change Tinted r M (σ*(σ*y)) (T i)
    rw [flip R.pm]; exact Y.last
  refine (X.link i mi ik).order _ good ?_
  have apart (x : ℤ) (v : Time) (a : Tinted r (!M) x v) (b : Tinted r M x v) : False := by
    have := a.2.symm.trans b.2
    cases M <;> exact Bool.noConfusion this
  have bad : Tinted r (!M) (σ*q (i+1)) (T (i+1)) := P.bad
  rcases R.film.badBorn i hin _ l1 l2 P.bad with old|⟨z,near,old,now⟩
  · have old' : Tinted r (!M) (σ*q (i+1)) (T i) := old
    have := R.sorted (fun _ _ h => h.1) (fun _ _ h => h.1) apart
      (.stay le (R.span hin l1 l2 (by simp [w.le]) old' bad)) Y (by rw [flip R.pm]; omega)
    rw [flip R.pm] at this
    exact this.le
  have old' : Tinted r (!M) (σ*z) (T i) := old
  have := R.sorted (fun _ _ h => h.1) (fun _ _ h => h.1) apart
    (.step le_rfl (fun s hs => by obtain rfl := le_antisymm hs.2 hs.1; exact bad)
      (by rcases R.pm with rfl|rfl <;> rcases near with e|e <;> rw [e] <;> [right;left;left;right] <;> ring)
      (.stay le (R.span (z:=q (i+1)) hin l1 l2 (R.near _ (by rw [flip R.pm]; rcases near with e|e <;> omega) (by rw [flip R.pm]; rcases near with e|e <;> omega)) old' now)))
    Y (by rw [flip R.pm]; omega)
  rw [flip R.pm] at this
  have := R.film.legal i hin.le _ _ (.inl old) (.inr good) this
  rcases near with e|e <;> omega

/-- The front lies left of every rope which ends right of it. -/
theorem Run.right {i : ℕ} (mi : m ≤ i) : ∀ l, i ≤ l → l ≤ k → ∀ x y, c l ≤ σ*x → Trace (Tinted r M) r.M.B x (T l) y (T i) → c i ≤ σ*y := by
  have w := R.width
  intro l il
  induction l, il using Nat.le_induction with
  | base =>
    intro ik x y hx Y
    have P := X.pair i mi ik
    have lt := P.lt
    have bad : Tinted r (!M) (σ*q i) (T i) := P.bad
    have := R.sorted (on:=Tinted r (!M)) (off:=Tinted r M) (fun _ _ h => h.1) (fun _ _ h => h.1) (fun x v a b => by
        have := a.2.symm.trans b.2
        cases M <;> exact Bool.noConfusion this)
      (.stay le_rfl fun s hs => by obtain rfl := le_antisymm hs.2 hs.1; exact bad) Y (by rw [flip R.pm]; omega)
    rw [flip R.pm] at this
    by_contra! no
    refine (P.clear _ this no).2 ?_
    change Tinted r M (σ*(σ*y)) (T i)
    rw [flip R.pm]; exact Y.last
  | succ l il ih =>
    intro lk x y hx Y
    obtain ⟨z,Y₁,Y₂⟩ := Y.cut (c:=T l) (R.reel.mono il (by omega)) (R.reel.lt l (by omega)).le
    exact ih (by omega) z y (R.right_step X kn la eh (by omega) lk hx Y₁) Y₂

end run

open Nineteen Twenty Lift21 SelfOrg WorkBand.Cycle.Shelter.Duet.FirstInk Cradle Cradle.Glass
variable {g : Goal} {R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val}
variable {σ : ℤ} {J M : Bool} {lo hi lo' hi' : ℤ} {n : ℕ} {T : ℕ → Time} (V : Run (lower R) σ J M lo hi lo' hi' n T)
variable {m k : ℕ} {a e : ℤ} {q c : ℕ → ℤ} (X : V.film.Front m k a e q c) (kn : k ≤ n) (la : lo'+(lower R).M.B ≤ a) (eh : e+8*(lower R).M.B ≤ hi')

/-- The front cell of date l hangs on a full row. -/
def Hung (R : Gacs.Paper.Frontier.Rise (Assembly.receiver.design g) g.val) (t : Time) (σ : ℤ) (M : Bool) (T : ℕ → Time) (c : ℕ → ℤ)
    (l i : ℕ) (o : ℤ) : Prop :=
  OnRow R t M (σ*c l) (T l) i o ∧ |σ*c l-o| ≤ 3*(((lower R).s.Q:ℤ)*(lower R).s.B)+(lower R).s.B

include X kn la eh in
/-- **No loss between two dates of one body.** -/
theorem hung_single (wide : e-a+20*((lower R).s.B:ℤ) ≤ ((lower R).s.Q:ℤ)*(lower R).s.B) {t : Time} {i₀ i l : ℕ} {o o' : ℤ}
    (home : |o-R.x| ≤ 5354*Lift21.big (Assembly.receiver.design g).plan R.n) (home' : |o'-R.x| ≤ 5354*Lift21.big (Assembly.receiver.design g).plan R.n)
    (date : byStart R (T n)) (mi : m < i) (lk : l ≤ k)
    (H : Hung R t σ M T c i i₀ o) (H' : Hung R t σ M T c l i₀ o') (close : 2*|o'-o| ≤ ((lower R).s.Q:ℤ)*(lower R).s.B) :
    ∀ s, i ≤ s → s ≤ l → OnRow R t M (σ*c s) (T s) i₀ o ∧ ((lower R).s.B:ℤ) ∣ c s-c i := by
  have w : (0:ℤ) < (lower R).s.B := V.width
  have mb : ((lower R).M.B:ℤ) = (lower R).s.B := rfl
  rw [mb] at la eh
  have grid : ((lower R).s.B:ℤ) ∣ o'-o := H.1.2.2.2.1.grid H'.1.2.2.2.1 (by
    have q0 : 0 < ((lower R).s.Q:ℤ) := by exact_mod_cast (show 0 < (lower R).s.Q by have := reach_modulus (lower R).s;omega)
    have := mul_pos q0 w
    have := abs_nonneg (o'-o)
    omega)
  have unit {z : ℤ} : ((lower R).s.B:ℤ) ∣ σ*z ↔ ((lower R).s.B:ℤ) ∣ z := by
    rcases V.pm with h|h
    · rw [h,one_mul]
    rw [h,neg_one_mul,dvd_neg]
  intro s is
  induction s, is using Nat.le_induction with
  | base => exact fun _ => ⟨H.1,by simp⟩
  | succ s is ih =>
    intro sl
    obtain ⟨⟨small,Hs,ds,row,dist,κ,hκ,Tr⟩,B⟩ := ih (by omega)
    have sn : s < n := by omega
    have le := (V.reel.lt s sn).le
    obtain ⟨l1,l2,_⟩ := V.range X la eh (show m ≤ s by omega) (by omega)
    have good0 : Tinted (lower R) M (σ*c s) (T s) := (X.pair s (by omega) (by omega)).good
    have good1 : Tinted (lower R) M (σ*c (s+1)) (T (s+1)) := (X.pair (s+1) (by omega) (by omega)).good
    have gs : ((lower R).s.B:ℤ) ∣ σ*c s-o := Tr.head.1.2
    have reach {s' : ℕ} (h1 : i ≤ s') (h2 : s' ≤ l) : |σ*c s'-o| ≤ 4*(((lower R).s.Q:ℤ)*(lower R).s.B) := by
      have a1 := X.floor s' (by omega) (by omega)
      have a2 := X.cap s' (by omega) (by omega)
      have a3 := (X.pair s' (by omega) (by omega)).lt
      have b1 := X.floor i mi (by omega)
      have b2 := X.cap i (by omega) (by omega)
      have b3 := (X.pair i (by omega) (by omega)).lt
      rw [mb] at a2 b2
      have h := H.2
      rw [abs_le] at h ⊢
      rcases V.pm with hσ|hσ <;> rw [hσ] at h ⊢ <;> constructor <;> omega
    have sit := reach is (by omega)
    have sit' := reach (show i ≤ s+1 by omega) sl
    by_cases g : V.film.good (s+1) (c s)
    · have stand : ∀ u ∈ Set.Icc (T s) (T (s+1)), Rope (lower R) M o (σ*c s) u := fun u hu =>
        ⟨⟨V.span sn l1 l2 (by simp) good0 g u hu,gs⟩,sit⟩
      have Tr' : Trace (Rope (lower R) M o) (lower R).s.B (σ*c s) (T (s+1)) (pitch (lower R) o κ) (rowDate (lower R) t i₀) :=
        (Trace.stay le stand).append Tr
      rcases V.steady X (show m ≤ s by omega) (by omega) g with h|⟨h,_⟩
      · rw [h]
        exact ⟨⟨small,Hs,ds.trans le,row,dist,κ,hκ,Tr'⟩,B⟩
      rw [mb] at h
      have d : σ*c (s+1) = σ*c s-σ*(lower R).s.B := by rw [h]; ring
      have gs' : ((lower R).s.B:ℤ) ∣ σ*c (s+1)-o := by
        rw [d,sub_right_comm]
        exact dvd_sub gs (Dvd.intro_left _ rfl)
      refine ⟨⟨small,Hs,ds.trans le,row,sit',κ,hκ,.step le_rfl (fun u hu => ?_) ?_ Tr'⟩,?_⟩
      · obtain rfl := le_antisymm hu.2 hu.1
        exact ⟨⟨good1,gs'⟩,sit'⟩
      · rcases V.pm with hσ|hσ <;> rw [hσ] at d ⊢
        · left; omega
        right; omega
      rw [h,sub_right_comm]
      exact dvd_sub B dvd_rfl
    exfalso
    obtain ⟨v,x,F,w1,w2,next⟩ := V.fall X kn la eh (show m ≤ s by omega) (by omega) g
    replace next := next.imp id (·.1)
    rw [mb] at w1 w2 next
    -- it is enough to have x on the grid
    have enough (h : ((lower R).s.B:ℤ) ∣ x-o) : False := by
      have h := dvd_sub h gs
      rw [sub_sub_sub_cancel_right,←unit,mul_sub,flip V.pm] at h
      obtain ⟨z,hz⟩ := h
      have a : 1 < z := by by_contra no; nlinarith
      nlinarith
    have dx := side_dist (lower R) F.near
    rw [mb] at dx
    have x1 : Tinted (lower R) M x (T (s+1)) :=
      ⟨F.stays _ F.early.le le_rfl,(V.keep l1 l2 (by rw [mb]; omega) F.early.le (V.reel.mono sn le_rfl) F.stays).trans F.ink⟩
    have x0 : Tinted (lower R) M x (T s) := by
      have lt := max_lt F.early (V.reel.lt s sn)
      have k := V.keep l1 l2 (by rw [mb]; omega) (le_max_left v (T s)) (lt.le.trans (V.reel.mono sn le_rfl)) (fun u a b => F.stays u a (b.trans lt.le))
      have st := V.still sn l1 l2 (x:=x) (by rw [mb]; omega) (le_max_right v (T s)) lt
      have on := F.stays _ (le_max_left v (T s)) lt.le
      refine ⟨?_,?_⟩
      · change (lower R).M.L.present _
        rw [←st]; exact on
      rw [←st]
      exact k.trans F.ink
    obtain ⟨y',Y',Y₁⟩ := H'.1.back (ds.trans le) (V.reel.mono sl (by omega))
    obtain ⟨y,Y,Y₂⟩ := Y'.back ds le
    have tint : ∀ x v, Rope (lower R) M o' x v → Tinted (lower R) M x v := fun _ _ h => h.1.1
    have right : c (s+1) ≤ σ*y' := V.right X kn la eh (show m ≤ s+1 by omega) l sl lk _ _ (by rw [flip V.pm]) (Y₁.mono tint)
    have gy' : ((lower R).s.B:ℤ) ∣ y'-o := by
      have := dvd_add Y₁.last.1.2 grid
      rwa [sub_add_sub_cancel] at this
    by_cases far : σ*x < σ*y'
    · by_cases gx : ((lower R).s.B:ℤ) ∣ x-o
      · exact enough gx
      have lt := V.sorted (on:=fun z u => Tinted (lower R) M z u ∧ ¬((lower R).s.B:ℤ) ∣ z-o) (off:=Rope (lower R) M o')
        (fun _ _ h => h.1.1) (fun _ _ h => h.1.1.1) (fun z u h1 h2 => h1.2 (by
          have := dvd_add h2.1.2 grid
          rwa [sub_add_sub_cancel] at this))
        (.stay le fun u hu => ⟨V.span sn l1 l2 (by rw [mb]; omega) x0 x1 u hu,gx⟩) Y₂ far
      refine enough (OnRow.inside V.init V.up home home' ((V.reel.mono sn.le le_rfl).trans date) ⟨small,Hs,ds,row,dist,κ,hκ,Tr⟩ Y close ?_ x0.1)
      have r1 : σ*(σ*c s) < σ*x := by rw [flip V.pm]; omega
      rcases V.pm with hσ|hσ
      · left; rw [hσ] at r1 lt ⊢; constructor <;> linarith
      right; rw [hσ] at r1 lt ⊢; constructor <;> linarith
    have on' : Tinted (lower R) M y' (T (s+1)) := tint _ _ Y₁.last
    have cases : σ*y' = σ*x ∨ σ*y' = σ*x-(lower R).s.B := by
      rcases (not_lt.mp far).eq_or_lt with h|h
      · exact .inl h
      have := V.legal on'.1 x1.1 h
      rw [mb] at this
      right; omega
    apply enough
    rcases cases with h|h
    · rw [←unit,mul_sub,h,←mul_sub,unit] at gy'; exact gy'
    have := dvd_add (unit.mpr gy') (dvd_refl ((lower R).s.B:ℤ))
    rw [mul_sub,h,show σ*x-(lower R).s.B-σ*o+(lower R).s.B = σ*(x-o) by ring,unit] at this
    exact this

#print axioms Run.right
#print axioms hung_single
end
end Gacs.Paper.Frontier.HueFilm
