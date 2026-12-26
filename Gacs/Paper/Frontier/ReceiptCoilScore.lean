module

public import Gacs.Paper.Frontier.ReceiptCoilCount

/-! §18.1. Local cost for an in-flight predecessor even at the cyclic turn. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.MailTime
open MeasureTheory Eleven Twelve Thirteen Nineteen Twenty
open scoped Classical
noncomputable section

open Twelve
open Gacs.Paper.Uniform.Live.Mail.Drain
namespace Coil
open Spool.Mark ClearLine
set_option maxRecDepth 3200
set_option maxHeartbeats 700000

variable {d q i : ℤ} {a b c : Mark} {x : Lane} {r : ℤ → Mark} {p : Token}

theorem Chart.headOnly (h : Chart d q x r) (on : inside d q i)
    (write : Writes d q i r c) (was : r i = ink p) (stop : i = q+p.home)
    (ne : c ≠ ink p) : label c = q-1 := by
  have start := h.start
  have size := h.size
  have ok := h.valid on
  rw [was] at ok
  have lo := ok.1
  have older : d < i := by omega
  have rel := h.back on older
  have l := write.east older
  rw [was] at rel l
  rcases l.2.2.resolve_left ne with ⟨edge,⟨a,rfl,eq|⟨_,bad⟩⟩|⟨y,hy,rfl⟩⟩
  · have ⟨no,cross⟩ := edge a eq
    rw [eq] at rel
    simp only [label]
    rcases rel with rfl|n|w
    · contradiction
    · omega
    exact w.1
  · contradiction
  cases Spool.Mark.ink.inj hy
  simp [label,turn,stop,min_def]
  omega

theorem westGap (wide : d+2 ≤ q) (far : i+2 < 2*q)
    (ok : legal d q i a) (ok' : legal d q (i+1) b)
    (rel : fits d q i a b) (west : West d q i a b c)
    (edge : ∀ p, a=ink p → i=q+p.home → c≠ink p → label c=q-1) :
    gap d q c b = gap d q c a + gap d q a b := by
  rcases west.2.2 with rfl|m
  · rw [gap_self,zero_add]
  have start := limits ok
  have right := limits ok'
  have new := limits west.1
  cases a with
  | hollow n =>
    obtain ⟨p,rfl,h,bk|⟨z,rfl,endAt⟩⟩ := m
    · subst b
      simp [gap,label,h]
    simp only [gap,label] at start right new ⊢
    split_ifs <;> omega
  | ink p =>
    rcases m with rfl|stop
    · rw [gap_self,add_zero]
    by_cases eq : c = ink p
    · rw [eq,gap_self,zero_add]
    have last := edge p rfl stop eq
    cases b with
    | hollow n =>
      simp only [fits,legal,label] at rel ok' start
      omega
    | ink z =>
      have endAt := ok'.2.coming
      have sync : z.home = p.home + 1 := by
        rcases rel with rfl|yes|e
        · omega
        · exact yes
        omega
      cases c <;> simp only [gap,label] at last start right ⊢ <;> split_ifs <;> omega

theorem Chart.fillAt (h : Chart d q x r) (on : inside d q i)
    (write : Writes d q i r c) (was : r i = hollow i) (out : c = ink p) :
    p.home = i := by
  have ok := h.valid on
  rw [was] at ok
  have size := h.size
  have pos := h.start
  have before : i < q := ok.2.2.1
  have west := write.west (by omega)
  rw [was,out] at west
  rcases west.2.2 with bad|⟨z,eq,l,_⟩
  · contradiction
  cases Spool.Mark.ink.inj eq
  exact l


end Coil

end
end Gacs.Paper.Frontier.WorkBand.Cycle.MailTime

