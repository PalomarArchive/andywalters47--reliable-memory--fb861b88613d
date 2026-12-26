module

public import Gacs.Paper.S19.DirectWindows
public import Gacs.Paper.S20.Cluster

/-! §20.2. Inside every lookback ending in the paid direct test, one of two consecutive half-periods loses only a short end strip. -/

@[expose] public section

namespace Gacs.Paper.Nineteen
open MeasureTheory Eleven SelfOrg Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L A : Layer} {r : Reader s L A} {h : History ℤ L.S}
    {x y z : ℤ} {a b t u v : Time}

def halfRead (s : Level) : Time := s.Q*s.high

theorem two_halves (s : Level) : (lookback s:Time) = halfRead s+halfRead s := by
  unfold lookback halfRead Level.high
  push_cast
  ring

/-- No lower damage anywhere after the first fifteen upper
dwells of this half-interval, through its closed endpoint. -/
def secured (s : Level) (L : Layer) (h : History ℤ L.S) (x : ℤ) (b : Time) :=
  ∀ t, b+15*s.high < t → t ≤ b+halfRead s →
    ¬Ten.affects L.L s.next.B h x t false

/-- Failure on both half-intervals would produce two lower
faults strictly farther apart than a single island permits. -/
theorem secured_half
    (clean : Ten.clear A.L s.next.B s.next.high (decoded r h) x a false)
    (start : a < b+2*s.next.high)
    (room : b+lookback s ≤ a+3*s.next.high) :
    ∃ c ∈ ({b,b+halfRead s}:Set Time), secured s L h x c := by
  rw [two_halves,←add_assoc] at room
  by_cases w : secured s L h x b
  · exact ⟨b,Set.mem_insert _ _,w⟩
  refine ⟨b+halfRead s,Set.mem_insert_of_mem _ (Set.mem_singleton _),?_⟩
  unfold secured at w
  push Not at w
  obtain ⟨t,i,j,y,p,f⟩ := w
  rintro u k l ⟨z,q,g⟩
  have tl : b ≤ t := le_self_add.trans i.le
  have tu : t+15*s.high < u := (add_le_add_left j _).trans_lt k
  have ul : b ≤ u := tl.trans (le_self_add.trans tu.le)
  have prior : Ten.active s.next.high a t :=
    ⟨start.trans_le (add_le_add_left tl _), j.trans (le_self_add.trans room)⟩
  have after : Ten.active s.next.high a u :=
    ⟨start.trans_le (add_le_add_left ul _),l.trans room⟩
  have short := Twenty.brief r h clean ⟨z,q,after,g⟩ ⟨y,p,prior,f⟩
  unfold Twenty.narrow at short
  rw [abs_lt] at short
  rw [← NNReal.coe_lt_coe] at tu
  push_cast at tu
  linarith only [short.2,tu]

/-- Any chosen observation in this entire subinterval is
eligible. The last physical update may precede it by one H. -/
def middleRead (s : Level) (b t : Time) :=
  b+56000020*s.high ≤ t ∧ t+3*s.high ≤ b+halfRead s

theorem secured.window (q : secured s L h x b) (inside : middleRead s b t) :
    reserve s L h x t := by
  rintro v i k
  refine q v ?_ (k.trans inside.2)
  have z := inside.1.trans_lt i
  suffices j : b+15*s.high+56000001*s.high < v+56000001*s.high from
    lt_of_add_lt_add_right j
  rw [add_assoc,←add_mul]
  exact lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _) z

/-- At every funded level this half has positive duration
after paying all the margins. -/
theorem inside_duration (room : 400000000 ≤ s.plan.R) (b : Time) :
    b+56000020*s.high+3*s.high < b+halfRead s := by
  have q : 400000000 ≤ s.Q := room.trans (by
    exact Nat.le_self_pow (by omega : s.n+2 ≠ 0) _)
  rw [add_assoc,←add_mul,halfRead]
  apply add_lt_add_right
  exact mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by norm_num : (56000020:Time)+3 < 400000000) (by exact_mod_cast q))
    ((limits s).2.2.1.trans_le (limits s).2.2.2.1)

end
end Gacs.Paper.Nineteen
