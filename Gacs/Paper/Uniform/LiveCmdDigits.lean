module

public import Gacs.Paper.Uniform.LiveStore

/-! §§19.5–7. Effect of truncating any *other* scalar register
while keeping the command, the two sample flags and the ribbon.
No validity assumption on stale letters, latches or headers. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live

theorem Digits.components {α β : Type} (a : Digits α) (b : Digits β) (x : α × β) :
    (a.both b).get ((a.both b).put x) = (a.get (a.put x.1),b.get (b.put x.2)) := by
  change (a.get ((a.put x.1 + 2^a.size * b.put x.2) % 2^a.size),
    b.get ((a.put x.1 + 2^a.size * b.put x.2) / 2^a.size)) = _
  rw [Bus.low_digit (a.fits _),Bus.high_digit (a.fits _)]

namespace Store
variable (s : Twelve.Level) (a : Panel) (m : Memory)

/-- Registers whose values have an assigned width in the physical bank. -/
def clipped (s : Twelve.Level) (m : Memory) : Votes :=
  { m.votes with
    joined := m.votes.joined % 2^wide s
    broadcast := m.votes.broadcast % 2^wide s
    order := m.votes.order % 2^wide s }

theorem read_fields :
    let n := load s a (store s m)
    n.votes = {clipped s m with localBits := a} ∧
    n.retained = m.retained ∧ n.drawn = m.drawn ∧
    ∀ k < Ribbon.count, n.narrow k = m.narrow k := by
  have b (n : ℕ) (f : Fin n → Bool) :
      (Digits.flag.array n).get ((Digits.flag.array n).put f) = f :=
    (Digits.flag.array n).read _ (fun _ => trivial)
  have c (x : Bool) : Digits.flag.get (Digits.flag.put x) = x := Digits.flag.read _ trivial
  have d (x : ℕ) : (order s).get ((order s).put x) = x % 2^wide s := Nat.mod_mod _ _
  rw [load,Nat.mod_eq_of_lt (fits s m)]
  simp only [store,format,Digits.components,
    strip,b,c,d,replace,clipped]
  refine ⟨trivial,trivial,trivial,fun k h => ?_⟩
  rw [dite_eq_left h]

theorem bounded (x : ℕ) :
    let v := (load s a x).votes
    v.joined < 2^wide s ∧ v.broadcast < 2^wide s ∧ v.order < 2^wide s := by
  have e := (format s).valid (x%2^size s)
  exact ⟨e.2.2.2.2.2.1,e.2.2.2.2.2.2.1,e.2.2.2.2.2.2.2.1⟩

end Store
end Gacs.Paper.Uniform.Live
