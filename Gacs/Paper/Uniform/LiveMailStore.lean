module

public import Gacs.Paper.Uniform.LiveCmdDigits

/-! §18.1 old register. Other letters need not satisfy any
protocol invariant for one new correctly sized stamp to
reach the next read. Likewise for the 19.4 latch. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live

private theorem Digits.project {α : Type} (d : Digits α) (x : Bool → α) (k : Bool) :
    d.pair.get (d.pair.put x) k = d.get (d.put (x k)) := by
  simp only [Digits.pair,Digits.via,Digits.components]
  cases k <;> rfl

namespace Store
variable (s : Twelve.Level) (a : Panel) (m : Memory)

theorem stamp (k land : Bool) (f : Field) (e : (header s).optional.ok (m.rack k land f)) :
    (load s a (store s m)).rack k land f = m.rack k land f := by
  rw [load,Nat.mod_eq_of_lt (fits s m)]
  simp only [store,format,Digits.components,strip,replace,rack,Digits.project,Digits.via]
  cases f <;> exact (header s).optional.read _ e

theorem heard_back (e : (latch s).ok m.latch) :
    (load s a (store s m)).latch = m.latch := by
  rw [load,Nat.mod_eq_of_lt (fits s m)]
  simp only [store,format,Digits.components,strip,replace,(latch s).read _ e]

theorem flag_back : (load s a (store s m)).fresh = m.fresh := by
  rw [load,Nat.mod_eq_of_lt (fits s m)]
  simp only [store,format,Digits.components,strip,replace,Digits.flag.read _ trivial]

theorem holds (j : ℕ) (h : j < s.U) : (number s).ok j :=
  h.trans_le (Nat.le_pow_clog (by decide) _)

theorem valid_stamp (x : Stamp) (o : x.origin < s.U) (b : x.target < s.U)
    (t : x.posted < s.U) : (header s).optional.ok (some x) := by
  intro a e
  cases e
  exact ⟨holds _ _ o,holds _ _ b,holds _ _ t,trivial,trivial⟩

theorem valid_latch (z : Latch) (small : ∀ k, (z.port k).atAge < s.U)
    (valid : ∀ k j, (z.port k).age = some j → j < s.U) :
    (latch s).ok z := by
  have g (k : Bool) : (heard s).ok (z.port k) :=
    ⟨fun t e => holds s _ (valid k t e),trivial,trivial,trivial,holds s _ (small k)⟩
  exact ⟨trivial,g false,g true⟩

end Store
end Gacs.Paper.Uniform.Live
