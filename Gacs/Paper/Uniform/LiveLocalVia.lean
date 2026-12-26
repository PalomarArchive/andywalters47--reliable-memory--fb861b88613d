module

public import Gacs.Paper.Uniform.LiveLocalSchedule

/-! §18.5, p.177. Use the printed disjoint end window
when a wide and a narrow interval overlap. The temporary
track is low Slot.buffer. Its addresses and both directions
come from the actual Copy.route choice. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy
open Twelve Seventeen Frontier Template Access Twenty
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i j : ℤ} {t n : ℕ}


variable {Q d₀ d₁ d₂ : ℕ} {c : Copy} {w : Location}

def buffer := Place.bank (low Slot.buffer)

def temp (Q : ℕ) (c : Copy) : Location :=
  let wide := if c.src.place.w == 1 then c.dst else c.src
  ⟨if c.length ≤ wide.start then 0 else Q-c.length,buffer⟩

def outLeg (Q : ℕ) (c : Copy) := Copy.mk c.src (temp Q c) c.length
def inLeg (Q : ℕ) (c : Copy) := Copy.mk (temp Q c) c.dst c.length

structure Ready (s : Level) (c : Copy) : Prop extends Ordinary s c where
  short : 3*c.length ≤ s.next.Q
  srcFree : c.src.place ≠ buffer
  dstFree : c.dst.place ≠ buffer

theorem fitsBuffer (s : Level) : Allocated s buffer := by change 58 < 60;decide

theorem buffer_width : buffer.w = 1 := rfl

theorem route (c : Copy) (p : c.direct = false) (Q : ℕ) :
    c.route Q false = some (outLeg Q c) ∧ c.route Q true = some (inLeg Q c) := by
  simp only [Copy.route,p,Bool.false_eq_true,↓reduceIte]
  exact ⟨rfl,rfl⟩

private theorem space (g : 3*c.length ≤ Q) : Extent c.length Q (temp Q c) := by
  refine ⟨by change 0 < 1;decide,one_dvd _,?_⟩
  change _ + c.length/1 ≤ Q
  rw [Nat.div_one]
  unfold temp
  dsimp only
  split <;> split <;> omega

theorem parts (g : Ready s c) :
    Ordinary s (outLeg s.next.Q c) ∧ Ordinary s (inLeg s.next.Q c) :=
  ⟨⟨g.left,space g.short,Or.inr rfl,g.positive,
    ⟨g.wired.source,fitsBuffer s,g.srcFree⟩⟩,
   ⟨space g.short,g.right,Or.inl rfl,g.positive,
    ⟨fitsBuffer s,g.wired.sink,Ne.symm g.dstFree⟩⟩⟩

private theorem spare (n Q start w : ℕ) (g : 3*n ≤ Q) :
    let a := if n ≤ start then 0 else Q-n
    start + n/w ≤ a ∨ a + n ≤ start := by
  have := Nat.div_le_self n w
  dsimp only
  split <;> omega

theorem directParts (g : Ready s c) :
    (outLeg s.next.Q c).direct = true ∧ (inLeg s.next.Q c).direct = true := by
  by_cases q : c.src.place.w = 1
  · constructor
    · simp [Copy.direct,outLeg,q,temp,buffer_width]
    have a := spare c.length s.next.Q c.dst.start c.dst.place.w g.short
    have b : (inLeg s.next.Q c).disjoint = true := by
      rw [Copy.disjoint,decide_eq_true_eq]
      simpa [inLeg,temp,q,Copy.out,Copy.into,buffer_width] using a.symm
    simp [Copy.direct,b]
  have w := g.narrow.resolve_left q
  constructor
  · have a := spare c.length s.next.Q c.src.start c.src.place.w g.short
    have b : (outLeg s.next.Q c).disjoint = true := by
      rw [Copy.disjoint,decide_eq_true_eq]
      simpa [outLeg,temp,q,Copy.out,Copy.into,buffer_width] using a
    simp [Copy.direct,b]
  simp [Copy.direct,inLeg,w,temp,buffer_width]

end
end Gacs.Paper.Uniform.Live.Desk.Wave.LocalCopy

