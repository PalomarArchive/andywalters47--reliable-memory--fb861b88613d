module

public import Gacs.Paper.S17.Tone
public import Gacs.Paper.S17.Show

/-! Lemma 14.7 → 17.2. Put the visible germ and the actual
read of its issuing creator on a common physical interval.
A different site in that same overlapping strip needs no read
since the earlier parent excludes it outright. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Rob)
variable {s : Level} {S D : Type} {M : Rob S D} {h : History ℤ S} {x y : ℤ}
    {a t b : Time} {j : Bool} {p : Portal s M}

/-- Continuous initial occupation, and actual visibility
throughout the last two periods, follow from the local rule. -/
theorem shows_germ (w : Fresh p h x a t)
    (live : ∀ z, (p.station z).kind = .germ → z ∉ M.L.latent)
    (l : a ≤ b) (k : b ≤ t) (d : b ≤ a+4*M.P.upper) :
    M.L.present (h x b) ∧ (a+2*M.P.upper ≤ b → seenLetter M.L (h x b)) := by
  have up₀ : ∀ u, a ≤ u → u ≤ b → M.L.present (h x u) := by
    intro u i r
    obtain ⟨v,e,o,q,g⟩ := latest w.r w.f x u
    have av := g _ i w.onset
    rw [q,p.visible]
    rcases av.eq_or_lt with y|y
    · rw [← y,w.new.1]; simp
    rw [stays_germ w _ y (e.trans (r.trans k)) (e.trans (r.trans d)) o]; simp
  refine ⟨up₀ b l le_rfl,fun c => ⟨up₀ b l le_rfl,live _ ?_⟩⟩
  have z : a+M.P.upper ≤ b := (add_le_add_right
    (show M.P.upper ≤ 2*M.P.upper by rw [two_mul]; exact le_self_add) _).trans c
  obtain ⟨v,e,o,q,g⟩ := latest w.r w.f x b
  obtain ⟨u,d₀,d₁,d₂⟩ := last_switch w.pass
    (show up M h x b from fun _ i f => up₀ _ (le_of_add_le_add_right (z.trans f)) i)
    (fun _ i f => w.d _ (le_of_add_le_add_right (z.trans f.le)) (i.trans k))
    (le_add_self.trans z)
  have av := (lt_of_add_lt_add_right (z.trans_lt d₁)).trans_le (g _ d₀ d₂)
  rw [q]
  exact stays_germ w _ av (e.trans k) (e.trans d) o

/-- A visible adjacent body is indeed seen by a clean read
in this history. The guard clears every site between them. -/
theorem observesSide (z : Issuer s M) (legal : separated M.L.vacancy M.B (atTime h b))
    (d : guard M h x b true) (m : M.L.present (h x b))
    (u : seenLetter M.L (h (Ten.shift x j M.B) b)) (fit : M.L.fits (h x b) (h (Ten.shift x j M.B) b)) :
    (view M.L z.fields M.B (atTime h b) x).adjacent j = true := by
  have n : Ten.neighbor M.L M.B (atTime h b) x j (Ten.shift x j M.B) := by
    refine ⟨m,u.1,?_,?_⟩
    · have size := M.width
      cases j <;> simp [Ten.shift,Ten.nearSide] <;> omega
    intro y r e
    have pos := M.P.pos.trans_le M.P.ordered
    apply d b le_rfl le_self_add b ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨y,Ten.in_I.mpr ?_,e⟩
    cases j <;> simp only [Ten.straddles,Ten.shift,Bool.false_eq_true,ite_false,ite_true] at r ⊢ <;>
      omega
  simp [view,ports,Ten.neighborhood,Ten.port_of_neighbor M.L legal n,atTime,m,u,fit]

/-- The raw port holds the letter of the adjacent body in any color. -/
theorem rawSide (_z : Issuer s M) (legal : separated M.L.vacancy M.B (atTime h b))
    (d : guard M h x b true) (m : M.L.present (h x b))
    (u : seenLetter M.L (h (Ten.shift x j M.B) b)) :
    (Ten.neighborhood M.L M.B (atTime h b) x).side j = h (Ten.shift x j M.B) b := by
  have n : Ten.neighbor M.L M.B (atTime h b) x j (Ten.shift x j M.B) := by
    refine ⟨m,u.1,?_,?_⟩
    · have size := M.width
      cases j <;> simp [Ten.shift,Ten.nearSide] <;> omega
    intro y r e
    have pos := M.P.pos.trans_le M.P.ordered
    apply d b le_rfl le_self_add b ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨y,Ten.in_I.mpr ?_,e⟩
    cases j <;> simp only [Ten.straddles,Ten.shift,Bool.false_eq_true,ite_false,ite_true] at r ⊢ <;>
      omega
  simp [Ten.neighborhood,Ten.port_of_neighbor M.L legal n,atTime]

/-- The side shows the letter of the adjacent body in any color. -/
theorem showsSide (_z : Issuer s M) (legal : separated M.L.vacancy M.B (atTime h b))
    (d : guard M h x b true) (m : M.L.present (h x b))
    (u : seenLetter M.L (h (Ten.shift x j M.B) b)) :
    (ports M.L (Ten.neighborhood M.L M.B (atTime h b) x)).side j = h (Ten.shift x j M.B) b := by
  have n : Ten.neighbor M.L M.B (atTime h b) x j (Ten.shift x j M.B) := by
    refine ⟨m,u.1,?_,?_⟩
    · have size := M.width
      cases j <;> simp [Ten.shift,Ten.nearSide] <;> omega
    intro y r e
    have pos := M.P.pos.trans_le M.P.ordered
    apply d b le_rfl le_self_add b ⟨lt_add_of_pos_right _ (by positivity),le_self_add⟩
    refine ⟨y,Ten.in_I.mpr ?_,e⟩
    cases j <;> simp only [Ten.straddles,Ten.shift,Bool.false_eq_true,ite_false,ite_true] at r ⊢ <;>
      omega
  simp [ports,Ten.neighborhood,Ten.port_of_neighbor M.L legal n,atTime,u]

/-- Within the first four upper periods the creator has
either been absent or actually switched off its request. -/
theorem reset (z : Issuer s M) (n : s.n ≠ 0) (keep : keeps z) (w : Fresh p h (Ten.shift x j M.B) a t)
    (live : ∀ z, (p.station z).kind = .germ → z ∉ M.L.latent)
    (sep : ∀ b, separated M.L.vacancy M.B (atTime h b))
    (d : ∀ v, a ≤ v → v ≤ t → guard M h x v true) (l : a+4*M.P.upper ≤ t)
    (dye : ∃ v, leftValue h x a v ∧ M.L.present v ∧
      (z.fields v).color = (z.fields (h (Ten.shift x j M.B) a)).color) :
    ∃ b, a ≤ b ∧ b ≤ a+4*M.P.upper ∧ locked z h x b j := by
  let v := a+4*M.P.upper
  by_cases o : ∀ u, a ≤ u → u ≤ v → M.L.present (h x u)
  case neg =>
    push Not at o
    obtain ⟨b,q₀,q₁,y⟩ := o
    exact ⟨b,q₀,q₁,Or.inl y⟩
  have av : a+M.P.upper ≤ v := add_le_add_right
    (by simpa using mul_le_mul_of_nonneg_right (show (1:Time) ≤ 4 by norm_num) (show 0 ≤ M.P.upper from zero_le)) a
  have a₀ : up M h x v := fun _ i f => o _ (le_of_add_le_add_right (av.trans f)) i
  have a₁ : observed M h x v := fun _ i f =>
    d _ (le_of_add_le_add_right (av.trans f.le)) (i.trans l)
  obtain ⟨u,r,k,w₀⟩ := last_read w.pass w.r w.f a₀ a₁ (le_add_self.trans av)
  have au₂ : a+2*M.P.upper < u := lt_of_add_lt_add_right
    ((show a+2*M.P.upper+2*M.P.upper = v by unfold v; ring).trans_lt k)
  have au := le_self_add.trans au₂.le
  have uv := le_self_add.trans r
  have fit : M.L.fits (h x u) (h (Ten.shift x j M.B) u) := by
    obtain ⟨v₀,lv,old,eq⟩ := dye
    have here := keep_run keep n (x := x) ⟨w.pass,w.r,w.f,fun _ i f => o _ i (f.trans uv),
      fun _ i f => d _ i (f.trans (uv.trans l))⟩ au
    have there := keep_run keep n (x := Ten.shift x j M.B) ⟨w.pass,w.r,w.f,
      fun _ i f => (shows_germ w live i (f.trans (uv.trans l)) (f.trans uv)).1,
      fun _ i f => w.d _ i (f.trans (uv.trans l))⟩ au
    have start := keep_left keep n w.pass w.r w.f (d a le_rfl (le_self_add.trans l)) lv old
      (o a le_rfl le_self_add)
    exact z.fitting _ _ (o _ au uv) (shows_germ w live au (uv.trans l) uv).1
      (.inl (here.trans (start.trans (eq.trans there.symm))))
  have yes := observesSide z (sep u) (d u au (uv.trans l)) (o _ au uv)
    ((shows_germ w live au (uv.trans l) uv).2 au₂.le) fit
  have sw := z.action _ _ _ (o _ au uv) (o _ (le_self_add.trans av) le_rfl) w₀ j
  obtain ⟨b,bv,bt,eq,hi⟩ := latest w.r w.f x v
  obtain ⟨b₀,b₁,b₂,b₃⟩ := last_switch w.pass a₀ a₁ (le_add_self.trans av)
  refine ⟨b,(le_of_add_le_add_right (av.trans b₂.le)).trans (hi _ b₁ b₃),bv,
    Or.inr ⟨bt,?_⟩⟩
  rw [←eq,sw]
  exact (guarded_bounds _ _ _ _).2.2 yes

end
end Gacs.Paper.Seventeen
