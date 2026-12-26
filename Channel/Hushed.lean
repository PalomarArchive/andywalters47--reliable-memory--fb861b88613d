module

public import Channel.Noshield
public import Channel.Quiet
public import Cont.Beyond

/-! §21.4. **The cells beside a short gap make no offer into it**, except the growth offer of an end cell with the flag in its growth ages. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z e r y k : ℤ} {a N n m i w₀ K : ℕ} {lo : Time} {q : Time}

/-- The end cell on side D is in its growth ages and has the flag. -/
def ripeFlag (j : Stage p d) (z : ℤ) (a : ℕ) (D : Bool) (q : ℕ) : Prop :=
  growAt j.s < rowAge j z a (endAddr j.s D) q ∧ rowAge j z a (endAddr j.s D) q ≤ stopAt j.s ∧
    (j.data (pt j z (endAddr j.s D)) (date a q)).core.val.growing D = true

theorem Upstand.hushed (S : Upstand j z lo a w₀ N) (h : w₀ ≤ i) (iN : i ≤ N) (k0 : 0 ≤ k) (kQ : k < j.s.Q) (dir : Bool)
    (near : k = endAddr j.s dir ∨ (0 ≤ edge k dir ∧ edge k dir < (j.s.Q:ℤ)-1)) :
    ¬announces (j.readControl (pt j z k) (date a i)) dir ∧
      (growingTo (j.readControl (pt j z k) (date a i)) dir → k = endAddr j.s dir ∧ ripeFlag j z a dir i) := by
  have w := S.row i h iN
  have c : claim j z k (date a i) := w.claims k0 kQ
  have m : (j.readControl (pt j z k) (date a i)).center.2.kind = .member := c.1
  have ad : (j.readControl (pt j z k) (date a i)).center.2.core.val.addr.val = k := c.2
  refine ⟨?_,fun g => ?_⟩
  · rcases near with rfl|⟨e0,eQ⟩
    · exact end_quiet m ad
    · exact S.C.kept_quiet iN c e0 eQ (.inl w)
  · have ek : k = endAddr j.s dir := by
      rcases g.2.2.2.2.1 with ⟨x|x,_⟩|⟨x,_⟩
      · exact absurd ((show (j.readControl (pt j z k) (date a i)).center.2.kind = .channel dir from x).symm.trans m) (fun h => Kind.noConfusion h)
      · exact absurd ((show (j.readControl (pt j z k) (date a i)).center.2.kind = .growth dir from x).symm.trans m) (fun h => Kind.noConfusion h)
      · exact ad.symm.trans x
    subst ek
    exact ⟨rfl,g.1,g.2.1,g.2.2.1⟩

/-- The offers toward the gap from its right end. K is the number of whole pitches in the gap. -/
theorem Gap.east_quiet (G : Gap j e r a N) (S : Upstand j r lo a w₀ N) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B) (h : w₀ ≤ m) (nN : n ≤ N)
    (inside : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ y) (y1 : y < e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B+2*j.s.B) (in' : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r)
    (l : date a m ≤ q) (u : q ≤ date a n) (on : j.M.L.present (j.h y q)) :
    ¬announces (L.look j.h y q) false ∧ (growingTo (L.look j.h y q) false → ∃ i, m ≤ i ∧ i ≤ n ∧ date a i ≤ q ∧ ripeFlag j r a false i) := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := two_le j
  have look : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  have e1 : ((K:ℤ)+1)*j.s.B = (K:ℤ)*j.s.B+j.s.B := by ring
  rw [e1] at full
  obtain ⟨i,i0,i1,i2,same⟩ := at_date (j := j) l u
  rw [look,read_same same]
  rw [same] at on
  have live (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : j.M.L.present (j.h (pt j r k) (date a i)) :=
    (p.present j.n _).mpr fun v => Kind.noConfusion ((show Kind.member = _ from ((S.row i (by omega) (by omega)).claims k0 kQ).1.symm).trans v)
  have p0 : pt j r 0 = r := by unfold pt; ring
  have p1 : pt j r 1 = r+j.s.B := by unfold pt; ring
  have pick : y = r ∨ y = r+j.s.B := by
    rcases lt_trichotomy y r with q'|q'|q'
    · exfalso
      have := present_apart on (p0 ▸ live 0 le_rfl (by omega)) (by rw [abs_lt]; constructor <;> linarith)
      omega
    · exact .inl q'
    · right
      by_contra ne
      rcases lt_or_ge y (r+j.s.B) with b|b
      · have := present_apart on (p0 ▸ live 0 le_rfl (by omega)) (by rw [abs_lt]; constructor <;> linarith)
        omega
      · exact ne (present_apart on (p1 ▸ live 1 (by omega) (by omega)) (by rw [abs_lt]; constructor <;> linarith))
  rcases pick with rfl|rfl
  · have := S.hushed (i := i) (by omega) (by omega) (k := 0) le_rfl (by omega) false (.inl (by simp [endAddr]))
    rw [p0] at this
    exact ⟨this.1,fun g => ⟨i,i0,by omega,i2,(this.2 g).2⟩⟩
  · have := S.hushed (i := i) (by omega) (by omega) (k := 1) (by omega) (by omega) false (.inr (by simp [edge]; omega))
    rw [p1] at this
    exact ⟨this.1,fun g => absurd (this.2 g).1 (by simp [endAddr])⟩

/-- The offers toward the gap from its left end. -/
theorem Gap.west_quiet (_ : Gap j e r a N) (S : Upstand j e lo a w₀ N) (L : Law j.s j.M) (cell : L.cell = j.cell)
    (full : r < e+(j.s.Q:ℤ)*j.s.B+((K:ℤ)+1)*j.s.B) (h : w₀ ≤ m) (nN : n ≤ N) (in' : e+(j.s.Q:ℤ)*j.s.B+(K:ℤ)*j.s.B ≤ r)
    (y0 : r-((K:ℤ)+3)*j.s.B < y) (y1 : y ≤ r-((K:ℤ)+1)*j.s.B)
    (l : date a m ≤ q) (u : q ≤ date a n) (on : j.M.L.present (j.h y q)) :
    ¬announces (L.look j.h y q) true ∧ (growingTo (L.look j.h y q) true → ∃ i, m ≤ i ∧ i ≤ n ∧ date a i ≤ q ∧ ripeFlag j e a true i) := by
  have B0 : (0:ℤ) < j.s.B := by exact_mod_cast j.A.M.width
  have two := two_le j
  have Q3 := (stages j.s).1
  have look : L.look j.h y q = j.readControl y q := by unfold Law.look; rw [cell]; rfl
  have e1 : ((K:ℤ)+1)*j.s.B = (K:ℤ)*j.s.B+j.s.B := by ring
  have e3 : ((K:ℤ)+3)*j.s.B = (K:ℤ)*j.s.B+3*j.s.B := by ring
  rw [e1] at full y1
  rw [e3] at y0
  obtain ⟨i,i0,i1,i2,same⟩ := at_date (j := j) l u
  rw [look,read_same same]
  rw [same] at on
  have live (k : ℤ) (k0 : 0 ≤ k) (kQ : k < j.s.Q) : j.M.L.present (j.h (pt j e k) (date a i)) :=
    (p.present j.n _).mpr fun v => Kind.noConfusion ((show Kind.member = _ from ((S.row i (by omega) (by omega)).claims k0 kQ).1.symm).trans v)
  have p0 : pt j e ((j.s.Q:ℤ)-1) = e+(j.s.Q:ℤ)*j.s.B-j.s.B := by unfold pt; ring
  have p1 : pt j e ((j.s.Q:ℤ)-2) = e+(j.s.Q:ℤ)*j.s.B-2*j.s.B := by unfold pt; ring
  have p2 : pt j e ((j.s.Q:ℤ)-3) = e+(j.s.Q:ℤ)*j.s.B-3*j.s.B := by unfold pt; ring
  have pick : y = pt j e ((j.s.Q:ℤ)-1) ∨ y = pt j e ((j.s.Q:ℤ)-2) ∨ y = pt j e ((j.s.Q:ℤ)-3) := by
    rcases le_or_gt (e+(j.s.Q:ℤ)*j.s.B-j.s.B) y with b|b
    · exact .inl (present_apart on (live _ (by omega) (by omega)) (by rw [p0,abs_lt]; constructor <;> linarith))
    rcases le_or_gt (e+(j.s.Q:ℤ)*j.s.B-2*j.s.B) y with b'|b'
    · exact .inr (.inl (present_apart on (live _ (by omega) (by omega)) (by rw [p1,abs_lt]; constructor <;> linarith)))
    · exact .inr (.inr (present_apart on (live _ (by omega) (by omega)) (by rw [p2,abs_lt]; constructor <;> linarith)))
  rcases pick with rfl|rfl|rfl
  · have := S.hushed (i := i) (by omega) (by omega) (k := (j.s.Q:ℤ)-1) (by omega) (by omega) true (.inl (by simp [endAddr]))
    exact ⟨this.1,fun g => ⟨i,i0,by omega,i2,(this.2 g).2⟩⟩
  · have := S.hushed (i := i) (by omega) (by omega) (k := (j.s.Q:ℤ)-2) (by omega) (by omega) true (.inr (by simp [edge]; omega))
    exact ⟨this.1,fun g => absurd (this.2 g).1 (by simp [endAddr])⟩
  · have := S.hushed (i := i) (by omega) (by omega) (k := (j.s.Q:ℤ)-3) (by omega) (by omega) true (.inr (by simp [edge]; omega))
    exact ⟨this.1,fun g => absurd (this.2 g).1 (by simp [endAddr])⟩

end
end Gacs.Paper.SteadyBirth
