module

public import Cont.Innerquiet
public import Cont.Beyond
public import Cont.Lasthop
public import Cont.Rivalless

/-! **The arm of a rival over a body which may hold a row.** The rival o sends to the right over the body of u = o+Q·B. The bases which overlap u are bare,
except those less than one pitch to the right of u; these are full, whole or retiring (`Dryzone.tidy`). Then the pitches 1 to Q-1 form a `Verge` and a
`Ground'`: no cell beyond a dormant or young arm cell makes a member offer to it (`inner_open`), since the row which would make it leaves no room for that arm
cell. So `Verge.prompt` applies.

WARNING, as in `Leftland`: `L : Law j.s j.M` contains the candidate rules R1-R3. This says nothing about the present machine. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {o u y z k : ℤ} {a N n m₀ N₁ : ℕ} {t a₁ lo : Time}

/-- As `full_room`: the cell at the pitch is a claim, or an arm cell past the growth ages. -/
theorem full_mixed (F : fullFor j z a n) {q q' : Time} (l : date a n ≤ q) (h : q < date a (n+1)) (u : q ≤ q') (v : q' ≤ q+2*j.s.high)
    (k0 : 0 ≤ k) (kQ : k < j.s.Q) : ∃ D, mixedAt j z D k q' := by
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
  refine ⟨D,?_⟩
  have f := F m m1 mt k k0 kQ
  have e' : j.A.h (pt j z k) q' = j.A.h (pt j z k) (date a m) := e _
  unfold mixedAt armAt claim member Stage.markAt atCell at f ⊢
  simp only [e'] at f ⊢
  exact f

/-- The bases near the target u of the rival, on the dates m₀ to N₁. -/
structure Rivalbases (j : Stage p d) (u : ℤ) (a N m₀ N₁ : ℕ) : Prop where
  le : N₁ ≤ N
  clean : ∀ z, u ≤ z → z < u+j.s.B → Clean j z a N
  tidy : ∀ z, u ≤ z → z < u+j.s.B → ∀ n, m₀ ≤ n → n ≤ N₁ → fullFor j z a n ∨ keptAt j z a n
  left : ∀ z, u-(j.s.Q:ℤ)*j.s.B < z → z < u → ∀ n, m₀ ≤ n → n ≤ N₁ → bare j z (date a n)
  right : ∀ z, u+j.s.B ≤ z → z ≤ u+(j.s.Q:ℤ)*j.s.B+j.s.B → ∀ n, m₀ ≤ n → n ≤ N₁ → bare j z (date a n)

/-- **No member offer from the right to a dormant or young arm cell** at pitch l of u. -/
theorem Rivalbases.offers (V : Rivalbases j u a N m₀ N₁) {l : ℤ} (l0 : 0 ≤ l) (lQ : l < j.s.Q) {q e : Time}
    (on : j.M.L.present (j.h (u+l*j.s.B) q))
    (small : (j.data (u+l*j.s.B) q).kind ≠ .member ∧ ((j.data (u+l*j.s.B) q).kind = .growth true → (j.data (u+l*j.s.B) q).core.val.age.val ≤ stopAt j.s) ∧
      (j.data (u+l*j.s.B) q).kind ≠ .growth false)
    (e0 : date a m₀ ≤ e) (eN : e ≤ date a N₁) (eq : e ≤ q) (qe : q ≤ e+2*j.s.high) (y0 : u+l*j.s.B < y) (y1 : y < u+l*j.s.B+2*j.s.B) :
    ¬announces (j.readControl y e) false := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := (stages j.s).1
  obtain ⟨i,i0,i1,i2,same⟩ := at_floor (j := j) e0
  have iN : i ≤ N₁ := date_le.mp (i1.trans eN)
  rw [read_same same]
  intro an
  obtain ⟨r,r0,rQ,c,ep,ad⟩ := claim_of an.1.2.1
  rcases eq_or_lt_of_le r0 with rz|r1
  · exact end_quiet (dir := false) an.1.2.1 (ad.trans rz.symm) an
  have rB : (1:ℤ)*j.s.B ≤ r*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have rB' : r*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have lB : l*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have lB' : 0 ≤ l*(j.s.B:ℤ) := by positivity
  have eQ : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
  rcases lt_or_ge (y-r*j.s.B) u with h1|h1
  · exact V.left _ (by linarith) h1 i i0 iN r c
  rcases le_or_gt (u+j.s.B) (y-r*j.s.B) with h2|h2
  · exact V.right _ h2 (by linarith) i i0 iN r c
  rcases V.tidy _ h1 h2 i i0 iN with F|K
  · have p0 : pt j (y-r*j.s.B) l = y-r*j.s.B+l*j.s.B := by unfold pt; ring
    have same' := full_room F i1 i2 eq qe on l0 lQ (by rw [p0,abs_lt]; constructor <;> linarith)
    obtain ⟨D,M⟩ := full_mixed F i1 i2 eq qe l0 lQ
    unfold mixedAt armAt claim member Stage.markAt atCell at M
    rw [← same'] at M
    rcases M with ⟨m1,_,m3⟩|⟨m1,_⟩
    · have m1' : (j.data (u+l*j.s.B) q).kind = .growth D := m1
      cases D
      · exact small.2.2 m1'
      · exact absurd (small.2.1 m1') (not_le.mpr m3)
    · exact small.1 m1
  · rw [← ep] at an
    exact (V.clean _ h1 h2).kept_quiet (iN.trans V.le) c (by simp [edge]; omega) (by simp [edge]; omega) K an

/-- **The outer side of a dormant or young arm cell is open.** -/
theorem Rivalbases.open (V : Rivalbases j u a N m₀ N₁) (L : Law j.s j.M) (cell : L.cell = j.cell) {l : ℤ} (l0 : 0 ≤ l) (lQ : l < j.s.Q) {q : Time}
    (warm : j.M.P.upper < date a m₀) (q0 : date a m₀+2*j.s.high ≤ q) (qN : q ≤ date a N₁)
    (safe : ∀ y, u ≤ y → y < u+(j.s.Q:ℤ)*j.s.B+j.s.B → ∀ q, date a m₀ ≤ q → q ≤ date a N₁ → guard j.M j.h y q true)
    (on : j.M.L.present (j.h (u+l*j.s.B) q))
    (small : (j.data (u+l*j.s.B) q).kind = .latent ∨
      ((j.data (u+l*j.s.B) q).kind = .growth true ∧ (j.data (u+l*j.s.B) q).core.val.age.val ≤ stopAt j.s)) :
    openTo L j.h (u+l*j.s.B) true q := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have up : j.M.P.upper = j.s.high := rfl
  have lB : l*(j.s.B:ℤ) ≤ ((j.s.Q:ℤ)-1)*j.s.B := mul_le_mul_of_nonneg_right (by omega) B0.le
  have lB' : 0 ≤ l*(j.s.B:ℤ) := by positivity
  have eQ : ((j.s.Q:ℤ)-1)*j.s.B = (j.s.Q:ℤ)*j.s.B-j.s.B := by ring
  have look (y : ℤ) (q : Time) : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  obtain ⟨b,hb⟩ : ∃ b, b+2*j.s.high = q := ⟨q-2*j.s.high,tsub_add_cancel_of_le (le_add_self.trans q0)⟩
  have b0 : date a m₀ ≤ b := by rw [← hb] at q0; exact le_of_add_le_add_right q0
  refine openTo_of fun r n see => ?_
  simp only [Ten.nearSide,ite_true] at n
  change _ < r ∧ r < _+2*(j.s.B:ℤ) at n
  have g : ∀ τ, b ≤ τ → τ ≤ q → guard j.M j.h r τ true := fun τ l u => safe r (by linarith) (by linarith) τ (b0.trans l) (u.trans qN)
  refine L.wishes_at (a₀ := b) (a := q) (t := q) j.ok.2 j.ground.regular (by rw [up,hb]) g (fun σ l u born => ?_)
    (fun e l u one => ⟨?_,fun h => Bool.noConfusion h⟩) le_rfl le_rfl see.1
  · have w := stage_word (warm.trans_le (b0.trans l.le)) (g σ l.le u) born
    have : (L.at' j.h r σ).wish (!true) = .latent := by unfold Law.at'; rw [cell]; exact w.2.2.1 _
    rw [this]; unfold mild; decide
  · rw [look]
    refine V.offers l0 lQ (q := q) on ?_ (b0.trans l.le) (u.trans qN) u (by rw [← hb]; gcongr) n.1 n.2
    rcases small with h|⟨h,h'⟩
    · rw [h]; exact ⟨fun h => Kind.noConfusion h,fun h => Kind.noConfusion h,fun h => Kind.noConfusion h⟩
    · rw [h]; exact ⟨fun h => Kind.noConfusion h,fun _ => h',fun h => by simp at h⟩

end
end Gacs.Paper.SteadyBirth
