module

public import Gacs.Paper.S15.Purge

/-! Which timer belongs to the child?
14.20 delays the recipient's call. A right-hand
member at address 2 or 3 has the correct direction
for a leftward heal. Keep both printed wishes
Latent and Member, using the tie on the right in
(14.1). These are local inputs, not whole histories. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable (s : Level)

def node (i d : ℕ) (k : Kind) (h : Reach) (w : Kind) : Repair s :=
  {ancillary s with
    addr := edgeAddr s i, age := late s, kind := k,
    growing := fun _ => false, creating := fun j => !j,
    depth := fun _ => count d, healing := h, wish := fun _ => w}

def offeredRight (r b : Repair s) : Input (Repair s) :=
  ⟨r, fun j => if j then b else node s 0 1 .vac 0 .latent, id⟩

def awake (n : ℕ) (h : Reach) (w : Kind) :=
  node s n 1 .latent h w

def healedMember (n d : ℕ) (h : Reach) (w : Kind) :=
  node s n d .member h w

def readyHeal : Counter p₁ := ⟨1,by decide⟩

/-- The due timer used below occurs even
from a full counter after 131 consecutive
recipient calls. -/
theorem ready_phase : continuous p₁ 131 = readyHeal := by
  apply Fin.ext
  rw [countdown (by decide)]
  rfl

/-- For a member on the left of the
center at an interior address, Heal-passive
allows an immediate outgoing animation if the
recipient's timer is due. The donor has no
minimum age-since-animation test here. -/
theorem available {i n d : ℕ} {h : Reach} {w : Kind}
    (l : 1 < i) (b : i ≤ 3) (m : 1 < d) (k : h.val < healSpan)
    (g : w = .latent ∨ w = .member) :
    let u := offeredRight s (awake s n 0 .latent) (healedMember s i d h w)
    healAction u true readyHeal = .animate ∧
    (receiveNumber u true readyHeal).val = h.val+1 := by
  let u := offeredRight s (awake s n 0 .latent) (healedMember s i d h w)
  have z : (u.side true).kind = .member := rfl
  have f := (stages s).1
  have e : (u.side true).addr.val = i := Int.emod_eq_of_lt (by omega) (by omega)
  have t : ¬endCell false (u.side true).toHead := by
    unfold endCell index
    rw [e,Int.emod_eq_of_lt (by omega) (by omega)]
    simp [endAddr]; omega
  have j : acceptHeal u true := by
    refine ⟨k,⟨?_,?_⟩,rfl,z,?_,?_,?_,?_,rfl,Or.inl rfl⟩
    · simp [z,Kind.live]
    · simp [legitimate,z,Kind.extension,t]
    · exact fun y => Bool.noConfusion y.1
    · simp [towards,e,center]; omega
    · change stronger true w .latent
      rcases g with rfl|rfl <;> simp [stronger,Kind.strength]
    · change 1 < (count d).val
      simp [count,healSpan,delta]; omega
  have a : healAction u true readyHeal = .animate :=
    (heal_animates ..).mpr ⟨rfl,rfl,j,⟨rfl,rfl⟩,rfl⟩
  exact ⟨a,(healed_from _ _ a).2.2.1.symm⟩

end
end Gacs.Paper.Fifteen
