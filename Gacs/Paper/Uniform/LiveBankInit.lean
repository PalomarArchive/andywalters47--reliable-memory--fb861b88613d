module

public import Gacs.Paper.Uniform.LivePassFreeze

/-! §18 → §19.5. Embed an arbitrary prescribed old information bit
in the actual cell word. No latch or courier evidence is encoded.
The work tape and both command counters start with zero code. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Systematic
open Twelve Template Access
open scoped Classical
noncomputable section

open Seventeen Desk Desk.Wave
open scoped Template.Eval

open Frontier
open Strong (Word)

def stash (s : Level) (z : Memory) :=
  Table.radix Access.Local * (2^Store.address s * (2^Store.address s * Store.store s z))

theorem stash_fits (s : Level) (z : Memory) :
    stash s z < 2^Access.utility s := by
  have low : Access.fixed + (Store.address s + (Store.address s + Store.size s)) ≤
      Access.utility s := by unfold Access.utility Store.reserve; omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) low)
  rw [pow_add,pow_add,pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (Store.fits s z) (by positivity)) (by positivity)) (Table.positive Access.Local)

def rackBits (b : Bool) : Memory :=
  {narrow := fun k => decide (k = 2) && b}

def furnish (s : Level) (z : Memory) (w : Twenty.Packets s (slots Access.fixed s).packet) :
    Word (Upper.aux s (slots Access.fixed s)) :=
  ((slots Access.fixed s).bus s).join
    (fun i => (stash s.next z).testBit i.val) w

/-- All packet contents are independent of the scalar read. -/
theorem scalar (s : Level) (z : Memory) (w : Twenty.Packets s (slots Access.fixed s).packet) :
    Nat.ofBits (((slots Access.fixed s).bus s).utilityOfAux (furnish s z w)) = stash s.next z := by
  unfold furnish Bus.utilityOfAux Bus.join
  simp only [Fin.append_left]
  rw [Nat.ofBits_testBit]
  exact Nat.mod_eq_of_lt (stash_fits s.next z)

theorem peel (s : Level) (z : Memory) :
    Table.high Access.Local (stash s z) / 2^Store.address s / 2^Store.address s = Store.store s z := by
  rw [Table.high,stash,Nat.mul_div_cancel_left _ (Table.positive _),
    Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel_left _ (by positivity)]

/-- A real tiled line. Its arrow into the upper word is located
at each physical address, with a fresh empty mailbox per cell. -/
def load (s : Level) (paint : Bool) (coins : ℕ → ℤ → Bool)
    (info : ℤ → Bool) (wide : ℤ → Twenty.Packets s (slots Access.fixed s).packet) : Seed s :=
  ⟨paint,fun x => furnish s (rackBits (info x)) (wide x),coins,none⟩

variable {p : Plan} {m : ℕ} (v : Literal p m) (s : Level) (paint : Bool)
  (coins : ℕ → ℤ → Bool) (info : ℤ → Bool) (wide : ℤ → Twenty.Packets s (slots Access.fixed s).packet)

theorem old (x i : ℤ) :
    let d := load s paint coins info wide
    let c := d.site v x 0 i
    d.memo v x 0 i = Store.load s.next (panel .center c) (Store.store s.next (rackBits (info (x+i)))) := by
  intro d c
  have a : Table.data .center c = stash s.next (rackBits (info (x+i))) :=
    scalar s _ (wide (x+i))
  have b : Access.inner .center c = Store.store s.next (rackBits (info (x+i))) := by
    rw [Access.inner,a]
    exact peel _ _
  exact congrArg (Store.load s.next (panel .center c)) b

theorem readsOld (x i : ℤ) :
    ((load s paint coins info wide).memo v x 0 i).narrow 2 = info (x+i) := by
  rw [old]
  have z := (Store.read_fields s.next
    (panel .center ((load s paint coins info wide).site v x 0 i)) (rackBits (info (x+i))))
  exact z.2.2.2 2 (by decide)

theorem empty {y : Wave.Triple s} (cost : Funded v (task y)) (mode : p.mode = .guarded) :
    EmptyMail v (load s paint coins info wide) := by
  refine ⟨⟨y,cost⟩,mode,rfl,?_,?_⟩
  · intro x _ i _ k l f
    rw [old,Store.stamp]
    · rfl
    intro w h
    cases h
  intro x _ i _
  rw [old,Store.heard_back]
  · rfl
  apply Store.valid_latch
  · intro k
    change 0 < s.next.U
    have := stages s.next
    omega
  intro k j h
  cases h


end
end Gacs.Paper.Uniform.Live.Systematic
