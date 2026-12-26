module

public import Cont.Tintage

/-! **Ages around a hit.** A row whose claims are all young is hit on a few pitches. Then each claim is young, or it lies near the hit. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k c : ℤ} {a N n m u w u' w' b e s r A B M : ℕ} {t v : Time} {dir : Bool} {κ : ℕ → ℤ → Prop}

/-- **One call of a member**, as a statement on its read: it moves the age by one step at most. -/
theorem age_made (C : Gap15.producedAt j.A (pt j z k) (date a u) (date a w)) (c0 : claim j z k (date a u)) (c1 : claim j z k (date a w)) :
    nearly j.s.U 1 (rowAge j z a k w) (rowAge j z a k u) := by
  have f := j.physical (atTime j.A.h (date a u)) (pt j z k) _ C
  have m : (j.A.F (j.A.h (pt j z k) (date a u))).kind = .member := c0.1
  have m' : (j.A.F (j.A.h (pt j z k) (date a w))).kind = .member := c1.1
  have top : rowAge j z a k u < j.s.U := (j.A.F (j.A.h (pt j z k) (date a u))).age.isLt
  by_cases cold : (j.A.F (j.A.h (pt j z k) (date a u))).frozen.val = 0
  · have : rowAge j z a k w = rowAge j z a k u ∨ rowAge j z a k w = rowAge j z a k u+1 ∨
        (rowAge j z a k w = 0 ∧ rowAge j z a k u+1 = j.s.U) := by
      rcases Nat.lt_or_ge (rowAge j z a k u) (j.s.U-1) with low|high
      · exact (calm_owed f m m' cold (.inr low)).1.imp id .inl
      · have e : rowAge j z a k u = j.s.U-1 := by omega
        have eU : (p.lev j.n).U = j.s.U := rfl
        rcases last_step f m m' e cold with h|⟨h,_⟩
        · exact .inr (.inr ⟨h,by omega⟩)
        · exact .inl (h.trans e.symm)
    rcases this with h|h|⟨h,h'⟩
    · rw [h]; exact nearly.refl ..
    · exact ⟨1,0,by simp,by rw [h]; push_cast; ring⟩
    · exact ⟨1,-1,by simp,by rw [h]; push_cast; omega⟩
  · have live : (j.readControl (pt j z k) (date a u)).center.2.kind.live := by
      change (j.A.F (j.A.h (pt j z k) (date a u))).kind.live
      rw [m]; trivial
    have next : (j.data (pt j z k) (date a w)).kind.live := by
      change (j.A.F (j.A.h (pt j z k) (date a w))).kind.live
      rw [m']; trivial
    have eq := f.head next.1
    rcases (f.survivor live next).2 with ⟨_,e⟩|⟨fin,nt,_⟩
    swap
    · exact (cold (fin.2.2.2.1.resolve_right fun h => nt (.inl h.2.1))).elim
    rw [e] at eq
    have aa := congrArg Head.age eq
    change _ = ageOut _ at aa
    rw [ageOut,ite_eq_left ⟨m,cold⟩] at aa
    unfold rephase at aa
    have ac := adjust_cases (cells (j.readControl (pt j z k) (date a u))).center.age (j.readControl (pt j z k) (date a u)).center.2.raise
    split_ifs at aa with mv pm
    · have bb := congrArg Fin.val aa
      change rowAge j z a k w = _ at bb
      change if _ then (_ = rowAge j z a k u+1 ∨ (rowAge j z a k u+1 = j.s.U ∧ _)) else (_ = rowAge j z a k u ∨ (rowAge j z a k u = 0 ∧ _)) at ac
      rw [← bb] at ac
      split_ifs at ac
      · rcases ac with h|⟨h,h'⟩
        · exact ⟨1,0,by simp,by rw [h]; push_cast; ring⟩
        · exact ⟨1,-1,by simp,by rw [h']; push_cast; omega⟩
      · rcases ac with h|⟨h,h'⟩
        · exact ⟨-1,0,by simp,by omega⟩
        · have h' : rowAge j z a k w+1 = j.s.U := h'
          exact ⟨-1,1,by simp,by rw [h]; push_cast; omega⟩
    all_goals
      have bb := congrArg Fin.val aa
      change rowAge j z a k w = rowAge j z a k u at bb
      rw [bb]
      exact nearly.refl ..

/-- **A new claim at a tested site** has age 0 or the age of a claim beside it. -/
theorem Site.arrives (S : Site j (pt j z k) a N) (nN : n+1 ≤ N) (old : ¬claim j z k (date a n)) (new : claim j z k (date a (n+1)))
    (warm : highN j.s ≤ n+1) :
    rowAge j z a k (n+1) = 0 ∨ ∃ u dir, u+lagN j.s ≤ n+1 ∧ claim j z (mate k dir) (date a u) ∧
      rowAge j z a k (n+1) = rowAge j z a (mate k dir) u := by
  have ch : j.A.h (pt j z k) (date a (n+1)) ≠ j.A.h (pt j z k) (date a n) := fun e => old (by
    unfold claim member Stage.markAt at new ⊢; rw [← e]; exact new)
  have nl : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).kind.live := by
    rw [show (j.A.F (j.A.h (pt j z k) (date a (n+1)))).kind = .member from new.1]; trivial
  obtain ⟨u,r,same,lag⟩ := S.follows_lag nN ch nl
  obtain ⟨_,fl,fh,_,_⟩ := PhysicalRead.floor (c := a+(n+1)) r lag
  have row : ∀ y, j.A.h y u = j.A.h y ((⌊u⌋₊:ℕ):Time) := fun y => floor_state y u
  obtain ⟨q,hq⟩ : ∃ q, ⌊u⌋₊ = a+q := ⟨⌊u⌋₊-a,by omega⟩
  have f := j.physical (atTime j.A.h u) (pt j z k) _ r.called
  by_cases dark : member j.A (pt j z k) u
  · left
    have live : (j.A.F (j.A.h (pt j z k) u)).kind.live := by
      rw [show (j.A.F (j.A.h (pt j z k) u)).kind = .member from dark]; trivial
    have hd := f.head nl.1
    rcases (f.survivor live nl).2 with ⟨no,eq⟩|⟨e,_,eq⟩
    · refine (old ?_).elim
      rw [eq] at hd
      have := congrArg (fun q : Head _ => (q.addr:ℤ)) hd
      have cl : claim j z k u := ⟨dark,this.symm.trans new.2⟩
      unfold claim member Stage.markAt at cl ⊢
      rwa [same] at cl
    · rw [eq] at hd
      exact congrArg (fun q : Head _ => q.age.val) hd
  rcases made_zero r dark new with latent|zero
  swap
  · exact .inl zero
  right
  have inactive : ¬(atCell j.A ⟨pt j z k,u⟩).kind.live := by
    change ¬(j.A.F (j.A.h (pt j z k) u)).kind.live
    rw [latent]; decide
  have held : Gap15.holdsUntil j.A (pt j z k) u (date a (n+1)) := fun _ h => r.held _ h.1 h.2
  have m₀ : (atCell j.A ⟨pt j z k,date a (n+1)⟩).kind = .member := new.1
  obtain ⟨dir,g⟩ := ((j.table S.fund).inward r.called held inactive nl (Or.inr m₀)).resolve_left (by simp [m₀])
  obtain ⟨_,mem,_,addr⟩ := donor_of S.fund g new.1
  have cp := born_copy S.fund g new.1
  unfold member at mem
  rw [near_mate,row,hq] at mem addr cp
  refine ⟨q,dir,by omega,⟨mem,addr.trans ?_⟩,cp.1⟩
  have ck : (j.A.F (j.A.h (pt j z k) (date a (n+1)))).addr.val = k := new.2
  rw [ck]
  cases dir <;> simp only [mate,sign,Bool.false_eq_true,ite_false,ite_true]
  ring

/-- **A free threshold.** Among w+1 thresholds at distance 2M+2 one has none of the w given ages within M. -/
theorem free_threshold (f : ℤ → ℕ) (c : ℤ) (w M o : ℕ) :
    ∃ i ≤ w, ∀ k, c ≤ k → k < c+w → f k+M < o+i*(2*M+2) ∨ o+i*(2*M+2)+M < f k := by
  by_contra! bad
  have ex : ∀ i ∈ Finset.range (w+1), ∃ q ∈ Finset.range w, o+i*(2*M+2) ≤ f (c+q)+M ∧ f (c+q) ≤ o+i*(2*M+2)+M := by
    intro i hi
    obtain ⟨k,k1,k2,k3,k4⟩ := bad i (by have := Finset.mem_range.mp hi; omega)
    refine ⟨(k-c).toNat,Finset.mem_range.mpr (by omega),?_⟩
    rw [show c+(((k-c).toNat:ℕ):ℤ) = k by omega]
    exact ⟨k3,k4⟩
  choose! g g1 g2 using ex
  obtain ⟨x,hx,y,hy,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) g1
  have a := g2 x hx
  have b := g2 y hy
  rw [e] at a
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have := Nat.mul_le_mul_right (2*M+2) (show x+1 ≤ y from l)
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right (2*M+2) (show y+1 ≤ x from l)
    rw [Nat.succ_mul] at this
    omega

end
end Gacs.Paper.SteadyBirth
