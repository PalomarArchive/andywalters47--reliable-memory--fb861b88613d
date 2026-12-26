module

public import Strong32.Trees

/-! Theorem 3.2 with one fixed rate matrix, step 5. The distances exist for every sequence of trusted
distances which grows like E^((j+1)²), and the number of trees stays below H^(21·2^j). -/

@[expose] public section

namespace Strong32

theorem sq_next (j : ℕ) : (j+2)^2 = (j+1)^2+(2*j+3) := by ring

def ladder (b : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => (3*(ladder b j).2+2*b j+2*(ladder b j).1+2+(ladder b j).2+3*b j+(ladder b j).1,
      3*(ladder b j).2+2*b j+2*(ladder b j).1+2)

/-- The scale made from the trusted distances b. Tiles clash up to distance one. -/
def scale (b : ℕ → ℕ) : Scale where
  w := 1
  r := b
  gap j := (ladder b (j+1)).2+(ladder b j).2+3*b j
  span j := (ladder b j).1
  rho j := (ladder b j).2
  span_zero := rfl
  span_step j := le_rfl
  rho_step j := le_rfl
  gap_wide j := by omega

/-- Side of all the boxes used at rank j. -/
def room (b : ℕ → ℕ) (j : ℕ) : ℕ := 2*((scale b).rho (j+1)+(scale b).rho j+3*b j+20)+1

theorem gap_room (b : ℕ → ℕ) (j : ℕ) : 2*(scale b).gap j+1 ≤ room b j := by
  change 2*((ladder b (j+1)).2+(ladder b j).2+3*b j)+1 ≤ 2*((ladder b (j+1)).2+(ladder b j).2+3*b j+20)+1
  omega

theorem rho_tall (b : ℕ → ℕ) (j : ℕ) : j ≤ (scale b).rho j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => have := (scale b).rho_step j; omega

section
variable {b : ℕ → ℕ} {E : ℕ} (hE : 1 ≤ E) (hb : ∀ j, b j ≤ E^((j+1)^2))
include hE hb

theorem ladder_le (j : ℕ) : (ladder b j).1+(ladder b j).2 ≤ (40*E)^((j+1)^2) := by
  induction j with
  | zero => simp [ladder]
  | succ j ih =>
    have e : E^((j+1)^2) ≤ (40*E)^((j+1)^2) := Nat.pow_le_pow_left (by omega) _
    have p : 1 ≤ (40*E)^((j+1)^2) := Nat.one_le_pow _ _ (by omega)
    have q : 40*(40*E)^((j+1)^2) ≤ (40*E)^((j+1+1)^2) := by
      calc _ ≤ (40*E)*(40*E)^((j+1)^2) := Nat.mul_le_mul_right _ (by omega)
        _ = (40*E)^((j+1)^2+1) := by rw [pow_succ _ ((j+1)^2),mul_comm]
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by rw [show j+1+1 = j+2 from rfl,sq_next]; omega)
    have := hb j
    simp only [ladder]
    omega

theorem room_le (j : ℕ) : (room b j)^2 ≤ (40000*(40*E)^2)^((j+2)^2) := by
  have a := ladder_le hE hb (j+1)
  have c := ladder_le hE hb j
  have e : E^((j+1)^2) ≤ (40*E)^((j+1)^2) := Nat.pow_le_pow_left (by omega) _
  have l : (40*E)^((j+1)^2) ≤ (40*E)^((j+2)^2) := Nat.pow_le_pow_right (by omega) (by rw [sq_next]; omega)
  have p : 1 ≤ (40*E)^((j+2)^2) := Nat.one_le_pow _ _ (by omega)
  have b' := hb j
  have h : room b j ≤ 200*(40*E)^((j+2)^2) := by
    change 2*((ladder b (j+1)).2+(ladder b j).2+3*b j+20)+1 ≤ _
    rw [show j+1+1 = j+2 from rfl] at a
    omega
  calc _ ≤ (200*(40*E)^((j+2)^2))^2 := Nat.pow_le_pow_left h 2
    _ = 40000*((40*E)^2)^((j+2)^2) := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm ((j+2)^2)]; norm_num
    _ ≤ 40000^((j+2)^2)*((40*E)^2)^((j+2)^2) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity) _)
    _ = _ := (mul_pow ..).symm

theorem many_le (j : ℕ) : many (scale b) j*(40000*(40*E)^2)^(j^2+6*j+11) ≤ (40000*(40*E)^2)^(11*2^j) := by
  induction j with
  | zero => simp [many]
  | succ j ih =>
    set H := 40000*(40*E)^2 with hH
    have H1 : 1 ≤ H := Nat.mul_pos (by norm_num) (pow_pos (by omega) _)
    have r := (Nat.pow_le_pow_left (gap_room b j) 2).trans (room_le hE hb j)
    rw [← hH] at r
    rw [many]
    have key : (many (scale b) j)^2*H^((j+2)^2)*H^((j+1)^2+6*(j+1)+11) ≤ H^(11*2^(j+1)) := by
      have := Nat.pow_le_pow_left ih 2
      rw [mul_pow,← pow_mul,← pow_mul] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by congr 1; rw [pow_succ 2]; ring)))
      rw [mul_assoc,← pow_add]
      congr 2; ring
    refine le_trans (le_of_eq_of_le ?_ (Nat.mul_le_mul_right ((many (scale b) j)^2*H^((j+1)^2+6*(j+1)+11)) r)) (le_of_eq_of_le ?_ key)
    · ring
    · ring

theorem funded_ladder : ∃ H : ℕ, 1 ≤ H ∧ ∀ j, (room b j)^4*many (scale b) j ≤ H^(21*2^j) := by
  refine ⟨40000*(40*E)^2,Nat.mul_pos (by norm_num) (pow_pos (by omega) _),fun j => ?_⟩
  have r := room_le hE hb j
  have m := many_le hE hb j
  set H := 40000*(40*E)^2 with hH
  have H1 : 1 ≤ H := Nat.mul_pos (by norm_num) (pow_pos (by omega) _)
  have m' : many (scale b) j ≤ H^(11*2^j) := (Nat.le_mul_of_pos_right _ (pow_pos H1 _)).trans m
  have q : 2*(j+2)^2 ≤ 10*2^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have ih := ih (room_le hE hb j) (many_le hE hb j)
        ((Nat.le_mul_of_pos_right _ (pow_pos H1 _)).trans (many_le hE hb j))
      rcases Nat.lt_or_ge j 2 with h|h
      · interval_cases j <;> norm_num
      · rw [pow_succ 2,sq_next]; have := sq_next j; nlinarith
  calc _ = ((room b j)^2)^2*many (scale b) j := by rw [← pow_mul]
    _ ≤ (H^((j+2)^2))^2*H^(11*2^j) := Nat.mul_le_mul (Nat.pow_le_pow_left r 2) m'
    _ = H^(2*(j+2)^2+11*2^j) := by rw [← pow_mul,← pow_add,mul_comm 2]
    _ ≤ _ := Nat.pow_le_pow_right H1 (by omega)
end

end Strong32
#print axioms Strong32.funded_ladder
