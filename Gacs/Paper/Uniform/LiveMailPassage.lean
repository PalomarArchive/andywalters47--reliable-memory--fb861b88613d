module

public import Gacs.Paper.Uniform.LiveMailBanks

/-! §19.4. Mail issues no payload read or write. When
the guard closes on two acceptable sides there is no
additional command on either captured bank. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Mail
open Twelve
noncomputable section

private theorem writeBlank (k l : Bool) (f : Field) (o : Orders) (m : Mutation) :
    (m.write k l f o).put = o.put ∧ (m.write k l f o).get = o.get := by
  cases m <;> exact ⟨rfl,rfl⟩

variable (s : Level) (i : Ten.Input Card)

theorem mailOnly (mode : Reading) :
    (send s mode i {}).put = none ∧ (send s mode i {}).get = none := by
  simp only [send,List.foldl,(writeBlank _ _ _ _ _).1,(writeBlank _ _ _ _ _).2]
  exact ⟨trivial,trivial⟩

variable (age : ℕ) (z : Latch) (offer : Bool → Offer) (o : Orders)

private theorem transferOne (x : ℕ) (r : Option Ref) :
    (transfer o x r).put = o.put ∧ (transfer o x r).get = o.get := by
  rcases r with _|⟨_|k,v⟩ <;> exact ⟨rfl,rfl⟩

private theorem lift (j : Bool) :
    (getSide s .guarded age z offer o j).put = o.put ∧
      (getSide s .guarded age z offer o j).get = o.get := by
  simp only [getSide,show (Reading.guarded == Reading.literal) = false by rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte]
  split_ifs <;> try exact ⟨rfl,rfl⟩
  simp only [(transferOne _ _ _).1,(transferOne _ _ _).2,and_self]

def route := getBoth s .guarded age z offer (send s .guarded i {})

theorem noCopy : (route s i age z offer).put = none ∧ (route s i age z offer).get = none := by
  simp only [route,getBoth,(lift _ _ _ _ _ _).1,(lift _ _ _ _ _ _).2]
  exact mailOnly _ _ _

theorem closed (done : z.receiving = false ∨ s.compute ≤ age) :
    getBoth s .guarded age z offer o = o := by
  rcases done with u|u <;> simp [getBoth,getSide,u]

theorem accepted (halt : stop s .guarded age z = true)
    (present : ∀ j, let q := candidate s .guarded age (z.port j)
      (q.age.isNone || mask s q) = false) :
    getBoth s .guarded age z offer o = o := by
  simp [getBoth,getSide,halt,show (Reading.guarded == .guarded) = true by rfl,present]

theorem sourceBank (k pay h : Bool) :
    code (route s i age z offer) (originSlot k pay) h = idle := by
  rw [route,leftAlone _ _ _ _ _ _ _ (by intro j;cases k <;> cases pay <;> cases j <;> decide)
    (by intro j;cases k <;> cases pay <;> cases j <;> decide)]
  exact spared _ _ _ _ (by cases k <;> cases pay <;> decide)

theorem linkCode (k l pay h : Bool) :
    code (route s i age z offer) (Slot.link k l pay) h =
      change (edit s .guarded i k l (field pay)) k (field pay) h idle := by
  rw [route,leftAlone _ _ _ _ _ _ _ (by intro j;unfold Slot.link Slot.retrieved;have := Bool.toNat_le j;omega)
    (by intro j;unfold Slot.link Slot.received;have := Bool.toNat_le j;omega)]
  exact sentLink _ _ _ _ _ _

end
end Gacs.Paper.Uniform.Live.Mail

