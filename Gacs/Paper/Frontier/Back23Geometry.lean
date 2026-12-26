module

public import Gacs.Paper.Frontier.Back23Pin

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Back23
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Access Stage Stage.Ballot
open WorkBand WorkBand.Cycle WorkBand.Cycle.MailTime
open WorkBand.Loading WorkBand.Loading.Post
open scoped Classical
noncomputable section
set_option maxRecDepth 4700
set_option maxHeartbeats 1200000
variable {g : Gacs.Paper.Frontier.Goal} {K : ℕ}
    {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)} {δ : ℝ} {j : Stage a.design δ}

variable {s : Level} {X x y m n : ℤ} {d l p : Bool}
  {e : j.Task} {q u v w : Time} {i : ℕ}


/-- The landing coordinates are above the entire outgoing range. -/
def rank (s : Level) (l : Bool) (a : ℤ) : ℕ :=
  if l then (a+2*(s.Q:ℤ)-1).toNat else (a-((s.Q:ℤ)-1)).toNat

def opposite (s : Level) (X : ℤ) (d : Bool) (o : ℤ) :=
  Ten.nearSide s.next.B X (!d) o ∧ (s.next.B:ℤ) ≤ |o-X|

def base (s : Level) (x z : ℤ) := x-z*(s.B:ℤ)

/-- Preserve a physical origin while following a lane. On the earlier, outgoing
lane it is the opposing origin already determined by the one crossing. -/
structure At (s : Level) (X : ℤ) (d l : Bool) (x z : ℤ) : Prop where
  valid : lane s l (coord s d z)
  home : if l then base s x z = X else opposite s X d (base s x z)

/-- Directed bounds are furnished by actual physical spacing, including equality at B. -/
def distance (s : Level) (x : ℤ) (d : Bool) (y : ℤ) :=
  if d then y+(s.B:ℤ) ≤ x ∧ x < y+2*s.B else x+(s.B:ℤ) ≤ y ∧ y < x+2*s.B

def link (s : Level) (x : ℤ) (d l : Bool) (a : ℤ) (y : ℤ) (p : Bool) (b : ℤ) :=
  (p = l ∧ b+1 = a ∧ y = Ten.shift x (!d) s.B) ∨
  (l = true ∧ p = false ∧ a ≤ 0 ∧ (a = 0 ∨ b = (s.Q:ℤ)-1))

theorem rank_lt {a : ℤ} (ok : lane s l a) : rank s l a < 3*s.Q := by
  have pos := (stages s).1
  cases l <;> simp [rank,lane] at * <;> omega

theorem link.drops {a b : ℤ} (step : link s x d l a y p b) (old : lane s p b) (new : lane s l a) :
    rank s p b < rank s l a := by
  rcases step with ⟨rfl,h,_⟩|⟨rfl,rfl,_⟩
  · cases p <;> simp [rank,lane] at old new ⊢ <;> omega
  · simp [rank,lane] at old new ⊢
    omega

theorem receiver (hi : i < s.Q) :
    At s X d true (Nineteen.place s X i) (i:ℤ) := by
  refine ⟨?_,?_⟩
  · cases d <;> simp [coord,Live.Mail.place,lane] <;> omega
  · simp [base,Nineteen.place]

theorem size : (s.next.B:ℤ) = (s.Q:ℤ)*s.B := by exact_mod_cast (limits s).1

theorem At.inside (A : At s X d l x m) : strip s X x := by
  have pos : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have pos' : (0:ℤ) < s.next.B := by exact_mod_cast (limits s.next).2.1
  have q := (stages s).1
  have raw : -(s.Q:ℤ) ≤ m ∧ m ≤ 2*(s.Q:ℤ) := by
    have ok := A.valid
    cases l <;> cases d <;> simp [coord,Live.Mail.place,lane] at ok <;> omega
  have low : -(s.next.B:ℤ) ≤ m*(s.B:ℤ) := by
    rw [size,←neg_mul]
    exact mul_le_mul_of_nonneg_right raw.1 pos.le
  have high : m*(s.B:ℤ) ≤ 2*(s.next.B:ℤ) := by
    rw [size,←mul_assoc]
    exact mul_le_mul_of_nonneg_right raw.2 pos.le
  have home := A.home
  unfold strip
  cases l
  · have ok := A.valid
    cases d
    · have neg : m ≤ 0 := by simp [coord,lane,Live.Mail.place] at ok; omega
      have := mul_nonpos_of_nonpos_of_nonneg neg pos.le
      simp [opposite,base,Ten.nearSide] at home
      omega
    · have nonneg : 0 ≤ m := by simp [coord,lane,Live.Mail.place] at ok; omega
      have := mul_nonneg nonneg pos.le
      simp [opposite,base,Ten.nearSide] at home
      omega
  · simp [base] at home
    omega

/-- The actual seam adds between Q and 2Q body widths between the two origins.
The upper bound uses the strict upper limit on peer distance. -/
theorem seam (home : base s x m = X) (span : distance s x d y)
    (low : (s.Q:ℤ)-1 ≤ coord s d n - coord s d m)
    (high : coord s d n - coord s d m ≤ 2*(s.Q:ℤ)-2) :
    opposite s X d (base s y n) := by
  have bp : (0:ℤ) < s.B := by exact_mod_cast (limits s).2.1
  have bp' : (0:ℤ) < s.next.B := by exact_mod_cast (limits s.next).2.1
  have left := mul_le_mul_of_nonneg_right low bp.le
  have right := mul_le_mul_of_nonneg_right high bp.le
  rw [sub_mul,one_mul,←size] at left
  rw [sub_mul (2*(s.Q:ℤ)) 2, mul_assoc,←size] at right
  unfold base at home
  cases d
  · simp only [coord,Live.Mail.place,Bool.false_eq_true,ite_false,distance] at left right span
    rw [show (s.Q:ℤ)-1-n-((s.Q:ℤ)-1-m) = m-n by ring,sub_mul] at left right
    simp only [opposite,Ten.nearSide,Bool.not_false,ite_true,base]
    rw [abs_of_pos (by omega)]
    omega
  · simp only [coord,Live.Mail.place,ite_true,distance] at left right span
    rw [sub_mul] at left right
    simp only [opposite,Ten.nearSide,Bool.not_true,Bool.false_eq_true,ite_false,base]
    rw [abs_of_neg (by omega)]
    omega

theorem At.earlier (A : At s X d l x m) (B : lane s p (coord s d n))
    (step : link s x d l (coord s d m) y p (coord s d n)) (span : distance s x d y) :
    At s X d p y n := by
  have ok := A.valid
  have h := A.home
  refine ⟨B,?_⟩
  rcases step with ⟨rfl,a,rfl⟩|⟨rfl,rfl,b,g⟩
  · have same : base s (Ten.shift x (!d) s.B) n = base s x m := by
      cases d
      · simp [coord,Live.Mail.place] at a
        rw [show n = m+1 by omega]
        simp [base,Ten.shift]
        ring
      · simp [coord,Live.Mail.place] at a
        rw [show m = n+1 by omega]
        simp [base,Ten.shift]
        ring
    rw [same]
    exact h
  · change opposite s X d _
    simp only [lane,Bool.false_eq_true,ite_true,ite_false] at B ok
    exact seam (d:=d) h span (by omega) (by omega)

theorem align (endAt : coord s d m = (s.Q:ℤ)-1) : m = Twelve.endAddr s d := by
  cases d <;> simp [coord,Live.Mail.place,Twelve.endAddr] at endAt ⊢ <;> omega

end
end Gacs.Paper.Frontier.Cradle.Glass.Back23
