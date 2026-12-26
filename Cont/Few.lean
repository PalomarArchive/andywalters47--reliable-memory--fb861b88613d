module

public import Cont.Settle
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Spaced retirements make few odd events, so between them the row becomes complete or empty. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Erosion
open scoped Classical
noncomputable section

/-- Dates at least P apart. -/
theorem spaced_card {s : Finset ℕ} {A P m : ℕ} (p0 : 0 < P) (gap : ∀ a ∈ s, ∀ b ∈ s, a < b → a+P ≤ b)
    (lo : ∀ a ∈ s, A ≤ a) (hi : ∀ a ∈ s, a < A+m*P) : s.card ≤ m := by
  have : s.card ≤ (Finset.range m).card := by
    refine Finset.card_le_card_of_injOn (fun a => (a-A)/P) (fun a ha => ?_) fun a ha b hb e => ?_
    · refine Finset.mem_coe.mpr (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul p0).mpr ?_))
      have := lo a ha; have := hi a ha; omega
    · have la := lo a ha; have lb := lo b hb
      have e : (a-A)/P = (b-A)/P := e
      have a1 := Nat.div_add_mod (a-A) P; have a2 := Nat.mod_lt (a-A) p0
      have b1 := Nat.div_add_mod (b-A) P; have b2 := Nat.mod_lt (b-A) p0
      rw [e] at a1
      rcases lt_trichotomy a b with q|q|q
      · have := gap a ha b hb q; omega
      · exact q
      · have := gap b hb a ha q; omega
  simpa using this

namespace Life
variable {Q : ℤ} {G L H M D N : ℕ} {l : Life Q G L H M D N} {i : ℤ} {n m : ℕ}

theorem kids_apart {n' : ℕ} (a : l.births i n m) {m' : ℕ} (b : l.births i n' m') (lt : n < n') : n+H < n' := by
  have po := l.pos
  have la := l.long a.1; have lb := l.long b.1
  have w : m ≤ n' := by
    by_contra! q
    have := uniq a.1 lt.le q b.1 le_rfl (by omega)
    omega
  by_contra! q
  exact (l.born b.1 b.2.1 b.2.2).2.1 m (by omega) w a.2.2

theorem strays_two (q : Finset ℕ) (p : ℕ → Prop) (v : ℕ) (kid : ∀ n, p n → ∃ m, l.births i n m)
    (h : ∀ n ∈ q, p n ∧ v ≤ n ∧ n ≤ v+2*H) : q.card ≤ 2 := by
  by_contra! c
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp c
  have far (x y) (hx : x ∈ q) (hy : y ∈ q) (lt : x < y) : x+H < y := by
    obtain ⟨_,s⟩ := kid x (h x hx).1; obtain ⟨_,t⟩ := kid y (h y hy).1
    exact kids_apart s t lt
  have a1 := h a ha; have b1 := h b hb; have c1 := h c hc
  have := far a b ha hb; have := far b a hb ha; have := far a c ha hc
  have := far c a hc ha; have := far b c hb hc; have := far c b hc hb
  omega

theorem stray_count (p : ℕ → Prop) (kid : ∀ n, p n → ∃ m, l.births i n m) {b : Bool}
    (lost : ∀ n, p n → ∃ v, l.ret b v ∧ v ≤ n ∧ n ≤ v+2*H)
    {R s : Finset ℕ} (all : ∀ n ∈ s, p n) (rs : ∀ n ∈ s, ∀ v, l.ret b v → v ≤ n → n ≤ v+2*H → v ∈ R) : s.card ≤ 2*R.card := by
  have sub : s ⊆ R.biUnion fun v => s.filter fun n => v ≤ n ∧ n ≤ v+2*H := fun n hn => by
    obtain ⟨v,a,b,c⟩ := lost n (all n hn)
    exact Finset.mem_biUnion.mpr ⟨v,rs n hn v a b c,Finset.mem_filter.mpr ⟨hn,b,c⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul R _ 2 fun v _ => ?_).trans
    (by change R.card*2 ≤ _; omega)))
  refine strays_two (l := l) (i := i) _ p v kid fun n hn => ?_
  have := Finset.mem_filter.mp hn
  exact ⟨all n this.1,this.2⟩

/-- The odd events of one special site between two dates. -/
def oddsum1 (l : Life Q G L H M D N) (b : Bool) (S K : ℕ) : ℕ := ((List.range K).map fun k => l.odd1 b (S+k+1)).sum

theorem oddsum_split {S K : ℕ} : l.oddsum S K = l.oddsum1 true S K+l.oddsum1 false S K := by
  unfold oddsum oddsum1
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [List.range_succ,List.map_append,List.sum_append]
    rw [ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,odds']; omega

/-- Six odd events for each retirement of one site. -/
theorem oddsum1_le {b : Bool} {S K : ℕ} {R : Finset ℕ} (rs : ∀ v, l.ret b v → S < v+2*H+1 → v ≤ S+K → v ∈ R) :
    l.oddsum1 b S K ≤ 6*R.card := by
  let c (p : ℕ → Prop) := (Finset.Ioc S (S+K)).filter p
  have sum : l.oddsum1 b S K = 2*(c (l.ret b)).card+((c (l.strayL b)).card+(c (l.strayR b)).card) := by
    change _ = 2*((Finset.Ioc S (S+K)).filter _).card+(((Finset.Ioc S (S+K)).filter _).card+((Finset.Ioc S (S+K)).filter _).card)
    clear rs
    unfold oddsum1
    induction K with
    | zero => simp
    | succ K ih =>
      have e : Finset.Ioc S (S+(K+1)) = insert (S+K+1) (Finset.Ioc S (S+K)) := by
        ext x; simp only [Finset.mem_insert,Finset.mem_Ioc]; omega
      have no (p : ℕ → Prop) : S+K+1 ∉ (Finset.Ioc S (S+K)).filter p := fun q => by
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp q).1).2; omega
      have one (p : ℕ → Prop) : ((insert (S+K+1) (Finset.Ioc S (S+K))).filter p).card =
          ((Finset.Ioc S (S+K)).filter p).card+(if p (S+K+1) then 1 else 0) := by
        rw [Finset.filter_insert]
        split
        · rw [Finset.card_insert_of_notMem (no p)]
        · rfl
      rw [List.range_succ,List.map_append,List.sum_append,ih,e,one,one,one]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,odd1]
      split_ifs <;> omega
  have mem {p : ℕ → Prop} {n} (h : n ∈ c p) : (S < n ∧ n ≤ S+K) ∧ p n := by
    have := Finset.mem_filter.mp h
    exact ⟨Finset.mem_Ioc.mp this.1,this.2⟩
  have r : (c (l.ret b)).card ≤ R.card :=
    Finset.card_le_card fun v hv => rs v (mem hv).2 (by have := (mem hv).1; omega) (mem hv).1.2
  have near {p : ℕ → Prop} : ∀ n ∈ c p, ∀ v, l.ret b v → v ≤ n → n ≤ v+2*H → v ∈ R := fun n hn v a b d =>
    rs v a (by have := (mem hn).1; omega) (by have := (mem hn).1; omega)
  have x := stray_count (l := l) (i := l.mid b+2) (l.strayL b) (fun n h => h.1.imp fun _ => And.left) (fun n h => h.2)
    (s := c (l.strayL b)) (R := R) (fun n hn => (mem hn).2) near
  have y := stray_count (l := l) (i := l.mid b-2) (l.strayR b) (fun n h => h.1.imp fun _ => And.left) (fun n h => h.2)
    (s := c (l.strayR b)) (R := R) (fun n hn => (mem hn).2) near
  omega

/-- Six odd events for each retirement. -/
theorem oddsum_le {S K : ℕ} {R : Bool → Finset ℕ} (rs : ∀ b v, l.ret b v → S < v+2*H+1 → v ≤ S+K → v ∈ R b) :
    l.oddsum S K ≤ 6*(R true).card+6*(R false).card := by
  have := oddsum1_le (l := l) (rs true); have := oddsum1_le (l := l) (rs false)
  rw [oddsum_split]; omega

/-- **Retirements at least P apart leave a date at which the row is complete or empty.** -/
theorem settles (q0 : 0 ≤ Q) {S K P m : ℕ} (s : 4*H ≤ S) (nN : S+K ≤ N) (p0 : 0 < P)
    (gap : ∀ b v v', S < v+2*H+1 → v' ≤ S+K → l.ret b v → l.ret b v' → v < v' → v+P ≤ v') (few : K+2*H+1 ≤ m*P)
    (late : (135*Q.toNat+181+4320*m)*(221*(M+4*H+2+(D+4*H+2))) < K) :
    ∃ n, S ≤ n ∧ n ≤ S+K ∧ (l.full n ∨ ∀ i, ¬l.here n i) := by
  let R (b : Bool) := (Finset.Icc (S-2*H) (S+K)).filter (l.ret b)
  have mem {b v} (h : v ∈ R b) : S-2*H ≤ v ∧ v ≤ S+K ∧ l.ret b v := by
    have := Finset.mem_filter.mp h
    have q := Finset.mem_Icc.mp this.1
    exact ⟨q.1,q.2,this.2⟩
  have cR (b) : (R b).card ≤ m := spaced_card (A := S-2*H) p0
    (fun a ha c hc lt => gap b a c (by have := (mem ha).1; omega) (mem hc).2.1 (mem ha).2.2 (mem hc).2.2 lt)
    (fun a ha => (mem ha).1) fun a ha => by have := (mem ha).2.1; omega
  have := oddsum_le (l := l) (S := S) (K := K) (R := R) fun b v a _ c =>
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,c⟩,a⟩
  have := cR true; have := cR false
  refine decided q0 s nN (lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) late)
  omega

end Life
end
end Gacs.Paper.SteadyBirth.Erosion
