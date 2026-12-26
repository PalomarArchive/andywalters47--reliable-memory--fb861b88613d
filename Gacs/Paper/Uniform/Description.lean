module

public import Gacs.Paper.Uniform.GrowthBill

/-! I → Design.frame. Count every scalar actually written
into the level parameter block, including the four powers of
two for the variable-width numeric formats. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Fabric
open Twelve Eleven Frontier
open Nine (digits text Rules)
noncomputable section

theorem count_shift {k N : ℕ} (h : k ≤ count N+3) :
    count (2^k) ≤ count N+4 := by
  apply (Nat.log2_lt (by positivity : (2:ℕ)^k ≠ 0)).mpr
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem limit {m n : ℕ} (e : m ≤ 6*n+1) : count (2^Nat.clog 2 m) ≤ count n+4 := by
  apply count_shift
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have l := count_lt n
  norm_num; omega

private theorem sizes (s : Level) :
    count (2^(Binary.address s).width) ≤ count s.U + 4 ∧
    count (2^(Binary.number s.U).width) ≤ count s.U + 4 ∧
    count (2^(Binary.number (5*s.Q+1)).width) ≤ count s.U + 4 ∧
    count (2^(Binary.number (s.U+5*s.plan.R*s.Q)).width) ≤ count s.U + 4 := by
  have r := scaled s
  have q : s.Q ≤ s.U :=
    (Nat.le_mul_of_pos_left _ (lengths s.plan s.n).2.1).trans r
  simp only [Binary.address,Binary.number,Binary.via]
  rw [mul_assoc 5]
  refine ⟨limit ?_,limit ?_,limit ?_,limit ?_⟩ <;> omega

def names (s : Level) (a : Upper.Sizes) : List ℕ :=
  let u := s.next
  let t := Binary.width u + a.utility
  let p := t + (a.bus s).portBits
  [Upper.total s a,Binary.width u,t,t+1,t+2,u.P,p,p+1,p+2,
   u.Q,u.U,u.plan.R,u.compute,u.process,u.growing,u.stop,Gap15.growAt u,Gap15.stopAt u,
   2^(Binary.address u).width,2^(Binary.number u.U).width,
   2^(Binary.number (5*u.Q+1)).width,
   2^(Binary.number (u.U+5*u.plan.R*u.Q)).width,Twenty.mailCount s,
   min u.Q (Binary.width u.next),min u.Q (Binary.head u.next).width,
   Template.edge s a 0,Template.edge s a 1,Template.edge s a 2,Template.edge s a 3,
   2^Bus.payloadBits s,2^Bus.payloadBits u,Template.upperSlots u,
   min u.Q (Bus.mk (s := u) 0 0 0).orderBits]

private theorem bound_names (s : Level) (a : Upper.Sizes) :
    ∀ i ∈ names s a, count i ≤ max (count (Upper.total s a)) (count s.next.U + 4) := by
  let N := max (count (Upper.total s a)) (count s.next.U + 4)
  have left : ∀ i, i ≤ Upper.total s a → count i ≤ N :=
    fun _ h => le_max_of_le_left (count_mono h)
  have right : ∀ i, i ≤ s.next.U → count i ≤ N :=
    fun _ h => le_max_of_le_right ((count_mono h).trans (by omega))
  have r := scaled s.next
  have q : s.next.Q ≤ s.next.U :=
    (Nat.le_mul_of_pos_left _ (lengths s.next.plan s.next.n).2.1).trans r
  have big : s.next.plan.R ≤ s.next.U :=
    (Nat.le_mul_of_pos_right _ (lengths s.next.plan s.next.n).2.2.2.1).trans r
  have pc := (population s.next).trans q
  have t := stages s.next
  have w : Binary.width s.next + a.utility + (a.bus s).portBits + 2 ≤ Upper.total s a := by
    change Binary.width s.next + a.utility + 3 + 2 ≤
      Binary.width s.next + a.utility + (3 + (2 + _ + _))
    omega
  have u : (a.bus s).portBits = 3 := rfl
  have m : Gap15.stopAt s.next ≤ s.next.U := Nat.sub_le _ _
  have g : Gap15.growAt s.next ≤ s.next.U := (Nat.sub_le _ _).trans m
  have upper : s.next.next.P ≤ s.next.Q := by
    apply Nat.le_of_dvd (by omega)
    exact ⟨_,(Eleven.integral_track s.plan (s.n+1)).1.symm⟩
  have smallP : count (2^Bus.payloadBits s) ≤ count s.next.U + 4 :=
    limit (by omega)
  have smallPstar : count (2^Bus.payloadBits s.next) ≤ count s.next.U + 4 :=
    limit (by omega)
  obtain ⟨b₁,b₂,b₃,b₄⟩ := sizes s.next
  simp only [names,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,
    and_true]
  exact ⟨left _ le_rfl,left _ (by omega),left _ (by omega),left _ (by omega),
    left _ (by omega),right _ pc,left _ (by omega),left _ (by omega),left _ w,
    right _ q,right _ le_rfl,right _ big,right _ (by omega),right _ (by omega),
    right _ (by omega),right _ (by omega),right _ g,right _ m,
    le_max_of_le_right b₁,le_max_of_le_right b₂,le_max_of_le_right b₃,le_max_of_le_right b₄,
    right _ ((boxes s).trans pc),right _ ((min_le_left _ _).trans q),
    right _ ((min_le_left _ _).trans q),left _ (by unfold Template.edge; omega),
    left _ (by unfold Template.edge; omega),left _ (by unfold Template.edge; omega),
    left _ (by unfold Template.edge; omega),
    le_max_of_le_right smallP,le_max_of_le_right smallPstar,
    right _ ((min_le_left _ _).trans q),right _ ((min_le_left _ _).trans q)⟩

private theorem list_price {m : ℕ} (l : List ℕ) (h : ∀ i ∈ l, count i ≤ m) :
    (Process.directory (l.map digits)).length ≤ l.length * (2*m+2) + 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.length_cons,Process.dir_size,count_digits,Nat.succ_mul l.length (2*m+2)]
    specialize ih (fun j e => h j (List.mem_cons_of_mem i e))
    have := h i List.mem_cons_self
    omega

def textRate (P : Rules) (A h : ℕ) :=
  (Nine.rules.write P).length + 66 * (multiplier A h + 5) + 2

theorem text_paid (P : Rules) (s : Level) (a : Upper.Sizes) (A : ℕ)
    (e : affordable A s a.utility) :
    (text P (Template.settings s a)).length + 1 ≤ textRate P A s.plan.h * (basis s + 1) := by
  have l := list_price (names s a) (bound_names s a)
  have z : (names s a).length = 33 := rfl
  rw [z] at l
  have q := linear s a A e
  have b : count (Upper.total s a) ≤ Upper.total s a := by
    have x : 0 < Upper.total s a := by
      unfold Upper.total Bus.count Bus.tail Bus.portBits; omega
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le x.ne')
  have v : count s.next.U ≤ basis s := Nat.le_add_left _ _
  have k : max (count (Upper.total s a)) (count s.next.U + 4) ≤
      multiplier A s.plan.h * (basis s+1) + 4*(basis s+1) := by omega
  rw [Nine.text_length,textRate]
  change (Nine.rules.write P).length + (Process.directory ((names s a).map digits)).length + 1 ≤ _
  nlinarith [Nat.zero_le ((Nine.rules.write P).length * basis s)]

end
end Gacs.Paper.Uniform.Fabric
