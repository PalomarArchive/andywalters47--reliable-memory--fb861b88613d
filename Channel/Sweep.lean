module

public import Channel.Standing
public import Channel.Union

/-! §21.4. **Each short gap between two upper bodies is swept within three periods.** At some date every small cell which stands between
two present upper bodies has the color of an end cell of one of them. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open Gacs.Paper.Frontier.WorkBand Stage.Ballot
open scoped Classical ENNReal
noncomputable section

section any
variable {p : Design} {d : ℝ} {j : Stage p d} {e r y : ℤ} {K : ℕ} {q : Time}

def colorAt (j : Stage p d) (y : ℤ) (q : Time) := (j.data y q).core.val.color

/-- The cells of the right arm have the color of the end cell. -/
theorem coversLeft.color (c : coversLeft j e K q) : ∀ k ≤ K, colorAt j (rootAt j e+(k:ℤ)*j.s.B) q = colorAt j (rootAt j e) q := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    exact ((c k (by omega)).2.2.2.2.1 : colorAt j (rootAt j e+((k+1:ℕ):ℤ)*j.s.B) q = colorAt j (rootAt j e+(k:ℤ)*j.s.B) q).trans (ih (by omega))

theorem coversRight.color (c : coversRight j r K q) : ∀ k ≤ K, colorAt j (r-(k:ℤ)*j.s.B) q = colorAt j r q := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    exact ((c k (by omega)).2.2.2.2.1 : colorAt j (r-((k+1:ℕ):ℤ)*j.s.B) q = colorAt j (r-(k:ℤ)*j.s.B) q).trans (ih (by omega))

/-- A present cell on a covered strip is one of its cells. -/
theorem covered_cell {x : ℤ} (cells : ∀ k, k < K → j.M.L.present (j.h (x+(k:ℤ)*j.s.B) q)) (here : j.M.L.present (j.h y q))
    (y0 : x ≤ y) (y1 : y < x+(K:ℤ)*j.s.B) : ∃ k, k < K ∧ y = x+(k:ℤ)*j.s.B := by
  have B0 := (wide_body j).1
  have k0 : 0 ≤ (y-x)/(j.s.B:ℤ) := Int.ediv_nonneg (by omega) B0.le
  have kK : (y-x)/(j.s.B:ℤ) < K := Int.ediv_lt_of_lt_mul B0 (by omega)
  have split := Int.emod_add_mul_ediv (y-x) (j.s.B:ℤ)
  have r0 := Int.emod_nonneg (y-x) B0.ne'
  have r1 := Int.emod_lt_of_pos (y-x) B0
  have cast : ((((y-x)/(j.s.B:ℤ)).toNat:ℕ):ℤ) = (y-x)/(j.s.B:ℤ) := Int.toNat_of_nonneg k0
  refine ⟨((y-x)/(j.s.B:ℤ)).toNat,by omega,?_⟩
  have c := cells ((y-x)/(j.s.B:ℤ)).toNat (by omega)
  rw [cast] at c ⊢
  have e1 : (y-x)/(j.s.B:ℤ)*(j.s.B:ℤ) = (j.s.B:ℤ)*((y-x)/(j.s.B:ℤ)) := mul_comm _ _
  exact present_apart here c (by rw [abs_lt]; constructor <;> omega)

end any

variable (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} {e r : ℤ} {s : Time}

/-- **The sweep.** -/
theorem swept (de : sound j e s) (dr : sound j r s) (warm : 5*j.s.next.high ≤ s) (apart : e+(j.s.next.B:ℤ) ≤ r) (short : r < e+2*(j.s.next.B:ℤ))
    (one : ∀ q, s ≤ q → q ≤ s+3*j.s.next.high+j.s.next.low/8 → j.U.L.present (decoded j.r j.h e q))
    (two : ∀ q, s ≤ q → q ≤ s+3*j.s.next.high+j.s.next.low/8 → j.U.L.present (decoded j.r j.h r q)) :
    ∃ u v, s ≤ u ∧ u+fillT j ≤ v ∧ v ≤ s+3*j.s.next.high ∧ ∀ q, u ≤ q → q ≤ v → ∀ y, j.M.L.present (j.h y q) →
      e+(j.s.next.B:ℤ) ≤ y → y < r → ∃ y', j.M.L.present (j.h y' q) ∧ (e ≤ y' ∧ y' < e+(j.s.next.B:ℤ) ∨ r ≤ y' ∧ y' < r+(j.s.next.B:ℤ)) ∧
        colorAt j y q = colorAt j y' q := by
  obtain ⟨s₁,s₂⟩ := short_clear g j
  have M := machine j
  have H := highN_pos j
  have t2 := two_le j
  have ⟨v1,v2⟩ := vast M.fund M.R M.K
  have wb := wide_body j
  have rt := rootAt_eq (j := j) (o := e)
  obtain ⟨L,cell⟩ := M.law
  -- the strip
  obtain ⟨a,ha⟩ : ∃ a, a = ⌈s⌉₊ := ⟨_,rfl⟩
  have sa : s ≤ (a:Time) := by rw [ha]; exact Nat.le_ceil s
  have as : (a:Time) < s+1 := by rw [ha]; exact Nat.ceil_lt_add_one zero_le
  obtain ⟨X,eX⟩ : ∃ X, X = j.s.Q*highN j.s := ⟨_,rfl⟩
  have big : 2*turnV j+4000000000000000000*X ≤ 3*highN j.s.next := by
    have e1 := high_next j
    have e2 : turnV j = 132*(j.s.U*highN j.s)+10000000000000000*X := by unfold turnV; rw [eX]; ring
    have e3 : highN j.s*(132*j.s.U+j.s.plan.R*j.s.Q) = 132*(j.s.U*highN j.s)+j.s.plan.R*X := by rw [eX]; ring
    have e4 : 10000000000000000*X ≤ j.s.plan.R*X := Nat.mul_le_mul_right _ M.R
    have e5 : 2000000000000000000*X ≤ j.s.U*highN j.s := by
      have := Nat.mul_le_mul_right (highN j.s) (show 2000000000000000000*j.s.Q ≤ j.s.U by omega)
      rw [eX]; calc _ = 2000000000000000000*j.s.Q*highN j.s := by ring
        _ ≤ _ := this
    omega
  obtain ⟨N,hN⟩ : ∃ N, N = 43*highN j.s+2819*highN j.s+266*X+2*turnV j+3000000000000000000*X := ⟨_,rfl⟩
  have top : ((a+N+1500000000000*(j.s.Q*highN j.s):ℕ):Time) ≤ s+3*j.s.next.high := by
    rw [← eX] at s₁ ⊢
    have : N+1500000000000*X+1 ≤ 3*highN j.s.next := by omega
    have this' : ((N+1500000000000*X+1:ℕ):Time) ≤ ((3*highN j.s.next:ℕ):Time) := by exact_mod_cast this
    calc ((a+N+1500000000000*X:ℕ):Time) = (a:Time)+((N+1500000000000*X:ℕ):Time) := by push_cast; ring
      _ ≤ (s+1)+((N+1500000000000*X:ℕ):Time) := add_le_add as.le le_rfl
      _ = s+((N+1500000000000*X+1:ℕ):Time) := by push_cast; ring
      _ ≤ s+((3*highN j.s.next:ℕ):Time) := add_le_add le_rfl this'
      _ = _ := by push_cast; rw [high_cast]
  obtain ⟨De,We,we⟩ := standing g de warm one sa top
  obtain ⟨Dr,Wr,wr⟩ := standing g dr warm two sa top
  have l0 : ((a-57000000*highN j.s:ℕ):Time)+j.s.high < date a 0 := by
    refine lt_of_lt_of_le (add_lt_add_right ?_ _) De.start
    have h0 : 0 < j.s.high := by rw [← high_cast]; exact_mod_cast H
    exact lt_mul_of_one_lt_left h0 (by norm_num)
  have up {z : ℤ} (D : Dryzone j z a N ((a-57000000*highN j.s:ℕ):Time)) (W : Window j z a N) (w : ∀ i, i ≤ N → whole j z a i) :
      Upstand j z ((a-57000000*highN j.s:ℕ):Time) a (43*highN j.s) N :=
    ⟨D.clean (by omega) (by omega),D.arms (by omega) (by omega),W,
      D.rim (by omega) (by omega),l0,M.K,M.R,M.wide,le_rfl,fun i _ h => w i h⟩
  have E := up De We we
  have R := up Dr Wr wr
  have cl := clear_le M.fund
  have wu : warmup j = 50*highN j.s := rfl
  rw [← eX] at cl s₁
  have G : Gap j e r a N := {
    wide := M.wide
    fit := by omega
    apart := by rw [← wb.2.2]; exact apart
    short := by rw [← wb.2.2]; exact short
    clean := fun z l u => by
      rw [← wb.2.2] at l u
      rcases le_total z (e+3*(j.s.next.B:ℤ)) with c|c
      · exact De.clean (by omega) c
      · exact Dr.clean (by omega) (by omega)
    left := fun i h => (we i h).upright
    right := fun i h => (wr i h).upright }
  obtain ⟨K,hK⟩ : ∃ K : ℕ, (K:ℤ) = (r-(e+(j.s.Q:ℤ)*j.s.B))/(j.s.B:ℤ) :=
    ⟨((r-(e+(j.s.Q:ℤ)*j.s.B))/(j.s.B:ℤ)).toNat,Int.toNat_of_nonneg (Int.ediv_nonneg (by rw [← wb.2.2]; omega) wb.1.le)⟩
  have split := Int.emod_add_mul_ediv (r-(e+(j.s.Q:ℤ)*j.s.B)) (j.s.B:ℤ)
  have r0 := Int.emod_nonneg (r-(e+(j.s.Q:ℤ)*j.s.B)) wb.1.ne'
  have r1 := Int.emod_lt_of_pos (r-(e+(j.s.Q:ℤ)*j.s.B)) wb.1
  rw [← hK] at split
  have ec : (j.s.B:ℤ)*(K:ℤ) = (K:ℤ)*j.s.B := mul_comm _ _
  have ec' : ((K:ℤ)+1)*j.s.B = (K:ℤ)*j.s.B+j.s.B := by ring
  have inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r := by linarith
  have full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B := by rw [ec']; linarith
  have d0 : ((a-57000000*highN j.s:ℕ):Time) ≤ date a 0 := le_self_add.trans l0.le
  have e266 : j.s.Q*(266*highN j.s) = 266*X := by rw [eX]; ring
  obtain ⟨u,v,x1,x2,x3,cover⟩ := G.filled L cell E R inside full (De.band (by omega) (by omega)) d0 (Dr.band (by omega) (by omega)) d0
    (m := 43*highN j.s+2819*highN j.s+266*X) (by omega) (by omega) (by rw [← eX]; omega)
  have su : s ≤ u := sa.trans ((by unfold date; exact_mod_cast Nat.le_add_right a _ : (a:Time) ≤ date a _).trans x1)
  have vs : v ≤ s+3*j.s.next.high := by
    refine x3.trans (le_trans ?_ top)
    unfold date
    exact_mod_cast Nat.le_add_right (a+N) _
  refine ⟨u,v,su,x2,vs,fun q l h y here y0 y1 => ?_⟩
  -- the end cells stand
  obtain ⟨i,_,iN,_,eq⟩ := at_date (j := j) (m := 0) ((date_le.mpr (Nat.zero_le _)).trans (x1.trans l)) (h.trans x3)
  have stand {z : ℤ} (w : whole j z a i) {k : ℤ} (k0 : 0 ≤ k) (kQ : k < j.s.Q) : j.M.L.present (j.h (pt j z k) q) := by
    rw [eq]
    have c := (w.claims k0 kQ).1
    have live : (j.A.F (j.A.h (pt j z k) (date a i))).kind.live := by
      have m : (j.A.F (j.A.h (pt j z k) (date a i))).kind = .member := c
      rw [m]; trivial
    exact (j.ground.letters _ live).1
  have he := stand (we i iN) (k := (j.s.Q:ℤ)-1) (by omega) (by omega)
  have hr := stand (wr i iN) (k := 0) le_rfl (by omega)
  rw [show pt j r 0 = r by unfold pt; ring] at hr
  rw [show pt j e ((j.s.Q:ℤ)-1) = rootAt j e by rw [rt]; unfold pt; ring] at he
  have yr : y+(j.s.B:ℤ) ≤ r := by
    by_contra! no
    have := present_apart here hr (by rw [abs_lt]; constructor <;> omega)
    omega
  rw [wb.2.2] at y0
  rcases cover with cover|cover
  · obtain ⟨k,kK,ey⟩ := covered_cell (j := j) (x := e+(j.s.Q:ℤ)*j.s.B) (K := K) (fun k kK => by
        have := (cover q l h k kK).1
        rwa [show rootAt j e+((k+1:ℕ):ℤ)*j.s.B = e+(j.s.Q:ℤ)*j.s.B+(k:ℤ)*j.s.B by rw [rt]; push_cast; ring] at this) here y0 (by linarith)
    refine ⟨rootAt j e,he,.inl ⟨?_,?_⟩,?_⟩
    · rw [rt]; omega
    · rw [rt,wb.2.2]; omega
    · rw [← (cover q l h).color (k+1) (by omega),ey]
      congr 1
      rw [rt]; push_cast; ring
  · obtain ⟨k,kK,ey⟩ := covered_cell (j := j) (x := r-(K:ℤ)*j.s.B) (K := K) (fun k kK => by
        have := (cover q l h (K-1-k) (by omega)).1
        rwa [show r-((K-1-k+1:ℕ):ℤ)*j.s.B = r-(K:ℤ)*j.s.B+(k:ℤ)*j.s.B by
          rw [show K-1-k+1 = K-k by omega,Nat.cast_sub kK.le]; ring] at this) here (by
        by_contra! no
        rcases Nat.eq_zero_or_pos K with k0|k0
        · rw [k0] at full no
          push_cast at full no
          linarith
        have c := (cover q l h (K-1) (by omega)).1
        rw [show K-1+1 = K by omega] at c
        have := present_apart here c (by rw [abs_lt]; constructor <;> linarith)
        linarith) (by linarith)
    refine ⟨r,hr,.inr ⟨le_rfl,by omega⟩,?_⟩
    rw [← (cover q l h).color (K-k) (by omega),ey]
    congr 1
    rw [Nat.cast_sub kK.le]; ring

#print axioms swept
end
end Gacs.Paper.SteadyBirth
