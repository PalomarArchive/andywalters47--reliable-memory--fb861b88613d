module

public import Gacs.Paper.Uniform.LiveBandPayload

/-! §19.3. The complete systematic subword is determined by the actual lower field positions, with the same permutation for every read and the same coefficients as the installed code. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity.Bands
open Twelve Seventeen Frontier Template Access Twenty Desk Desk.Wave
open Desk.Wave.LocalCopy Systematic Systematic.Repair Systematic.ReadBack
open scoped Classical Template.Eval
noncomputable section
variable {p : Plan} {m : ℕ} {v : Literal p m} {s : Level} {d : Seed s}
    {x i : ℤ} {t n N a b c k j z r : ℕ} {y : Wave.Triple s}


open Strong (Word)
open RS

def Front (s : Level) (V : Stripes.ArrayAt (Fabric.width s)) (w : Body s) :=
  ∀ i, i < Live.columns s → ∀ j, j < s.P → ∀ b : s.P*i+j < Fabric.span s,
    V i (.field j) = Fabric.read s w ⟨_,b⟩

def image (s : Level) (r : ℕ) (V : Stripes.ArrayAt (Fabric.width s)) :=
  Stripes.payload s.P (Height.half s) (Height.count s) (Height.degree s r) V

def encoded (s : Level) (ok : Height.Scale s.plan r) :=
  Stripes.code (Height.degree s r) (Stripes.payloadPlace (Height.long s ok) (Fabric.width s))
    (Height.room s ok)

variable (ok : Height.Scale s.plan r) {V : Stripes.ArrayAt (Fabric.width s)} {w : Body s}

theorem slot (x : ℕ) (b : x < Live.columns s) (u : j < s.P) :
    s.P*x+j < Fabric.span s :=
  (Nat.add_lt_add_left u _).trans_le (by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ b)

theorem information (v : Front s V w) (h : Axis s) (y : Fin (Height.count s)) :
    Stripes.lane (Stripes.payloadPlace (Height.long s ok) (Fabric.width s))
      (image s r V) h (Fin.castAdd 8 y) = Stripes.stripe (put s ok w y) h := by
  funext k
  let g := Stripes.payloadPlace (Height.long s ok) (Fabric.width s) h (Fin.castAdd 8 y)
  have fit : Stripes.first s.P (g.val+1) ≤ Height.half s := by
    rw [Height.length s ok,← Stripes.total s.P (Height.count s) (Height.long s ok)]
    exact Stripes.monotone ((by decide : 2 ≤ 9).trans (Height.few s)) g.isLt
  have l : Layout.key h < s.P := (Stripes.dimension h).2.1.isLt
  have clear : ¬(8*Layout.key h ≤ g.val ∧ g.val < 8*Layout.key h+8) :=
    Layout.datum (Height.long s ok) h y
  let i := Stripes.half (Height.half s) (Layout.side h)
    (Stripes.data s.P g.val (Layout.key h) k.val)
  have col : i < Live.columns s := by
    rw [Height.twice s ok]
    have loc := Stripes.data_place l clear (k.isLt.trans_eq (Height.width s ok))
    exact (Stripes.within loc.1 loc.2 fit (Layout.side h)).1
  have u : k.val%s.P < s.P := Nat.mod_lt _ (Height.pos _)
  have b := slot i col u
  have read := congrFun (v _ col _ u b) (Layout.base h)
  rw [Stripes.lane,image,Stripes.payload,Stripes.stripe_bundle,put,Height.fromLow,Layout.dataWord,
    Stripes.stripe_bundle]
  change Stripes.symbol (Height.half s) V g.val h k.val =
    (if t : Layout.dataAt s.P 0 (Height.half s) (Layout.side h) g.val (Layout.key h) k.val <
      Fabric.span s then Fabric.read s w ⟨_,t⟩ else fun _ => false) (Layout.base h)
  unfold Stripes.symbol
  dsimp only
  unfold Layout.key at clear
  rw [Stripes.contact,ite_eq_right clear,Layout.dataAt,Nat.zero_add]
  change _ = (if t : s.P*i+k.val%s.P < Fabric.span s then
    Fabric.read s w ⟨_,t⟩ else fun _ => false) (Layout.base h)
  rw [dite_eq_left b]
  exact read

theorem determined (v : Front s V w) {z : Height.Payload s r}
    (given : image s r V = (encoded s ok).encode z) :
    image s r V = canonical s ok w := by
  have : z = put s ok w := by
    funext i
    apply Stripes.equal
    intro j
    have q := congrFun (Stripes.systematic (Height.degree s r)
      (Stripes.payloadPlace (Height.long s ok) (Fabric.width s)) (Height.room s ok) z j) i
    unfold encoded at given
    rw [← given] at q
    exact q.symm.trans (information ok v j i)
  rw [given,this]
  rfl


theorem assembled (v : Front s V w)
    (high : ∀ e : Label s r, V e.col (.redun e.branch) e.bit = e.value ok w) :
    image s r V = canonical s ok w := by
  funext g
  apply Stripes.equal
  intro h
  by_cases tag : 8*Layout.key h ≤ g.val ∧ g.val < 8*Layout.key h+8
  · funext k
    let e : Label s r := ⟨g,h,k,tag⟩
    exact (e.payload V).trans (high e)
  let E := Stripes.payloadPlace (Height.long s ok) (Fabric.width s)
  have len : 8*Layout.key h+8 ≤ Height.count s := by
    have b : Layout.key h < s.P := (Stripes.dimension h).2.1.isLt
    have := Height.long s ok;omega
  have l : ((E h).symm g).val < Height.count s :=
    Nat.lt_of_not_ge (fun u => tag ((Stripes.missing len g).mp u))
  let i : Fin (Height.count s) := ⟨_,l⟩
  have m : g = E h (Fin.castAdd 8 i) := ((E h).apply_symm_apply g).symm
  rw [m]
  exact (information ok v h i).trans
    (congrFun (Stripes.systematic (Height.degree s r) E (Height.room s ok)
      (put s ok w) h) i).symm

end
end Gacs.Paper.Uniform.Live.Parity.Bands

