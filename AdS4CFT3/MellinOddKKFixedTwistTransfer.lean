import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-!
# Exact transfer of full Mack descendants between physical KK charges

At (p,i+r) and (p+2r,i) the exchanged total twist V=p+4+2(i+r)
is identical. Thus the whole four-leg angular sum, radial mixing and
Barnes angular moment agree; *only* the external Ward head changes.
This permits reuse of expensive individually certified high-spin
descendants in neighboring odd-charge sources. It does not identify
their different gravitational OPE coefficients or complete correlators.
-/
namespace AdS4CFT3.MellinOddKKFixedTwistTransfer
open MellinOddKKChargeReadout (ward₀ head₀)
open MellinOddKKIntegerReplay (block)
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTriangularReplay (addTerms)
noncomputable section

def scale (p:ℚ) (r:ℕ):ℚ:=
  (p+2*r-1)*(p+3)/((16:ℚ)^r*(p-1)*(p+2*r+3))

theorem scalar_ward {p:ℚ} (hp:1<p):ward₀ p 0=128*(p-1)/(3*(p+3)):=by
  unfold ward₀;push_cast
  field_simp [show p≠0 by linarith,show p+1≠0 by linarith,show p+2≠0 by linarith,
    show p+3≠0 by linarith] <;> ring

theorem positive {p:ℚ} (hp:1<p) (r:ℕ):0<scale p r:=by
  have R:0≤(r:ℚ):=Nat.cast_nonneg _
  unfold scale;apply div_pos _ _
  · apply mul_pos <;> linarith
  · apply mul_pos _ (by linarith)
    exact mul_pos (by positivity) (by linarith)

theorem cocycle {p:ℚ} (hp:1<p) (r s:ℕ):
    scale p (r+s)=scale p r*scale (p+2*r) s:=by
  have R:0≤(r:ℚ):=Nat.cast_nonneg _
  have S:0≤(s:ℚ):=Nat.cast_nonneg _
  unfold scale;push_cast;rw [pow_add]
  have A:(16:ℚ)^r≠0:=by positivity
  have B:(16:ℚ)^s≠0:=by positivity
  field_simp [A,B,show p-1≠0 by linarith,show p+2*r-1≠0 by linarith,
    show p+2*r+3≠0 by linarith,show p+2*r+2*s+3≠0 by linarith,
    show p+2*((r:ℚ)+s)+3≠0 by linarith] <;> ring

theorem head_shift {p:ℚ} (hp:1<p) (r i J:ℕ):
    head₀ p (i+r) J=scale p r*head₀ (p+2*r) i J:=by
  have hr:1<p+2*(r:ℚ):=by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have H:(4:ℚ)^(2*(i+r)+J)=4^(2*i+J)*16^r:=by
    rw [show 2*(i+r)+J=(2*i+J)+2*r by omega,pow_add,pow_mul];norm_num
  unfold head₀
  rw [H,scalar_ward hp,scalar_ward hr]
  push_cast
  rw [show p+2*((i:ℚ)+r)=p+2*r+2*i by ring]
  unfold scale
  have A:(J.factorial:ℚ)≠0:=by exact_mod_cast J.factorial_ne_zero
  field_simp [A,show (4:ℚ)^(2*i+J)≠0 by positivity,show (16:ℚ)^r≠0 by positivity,
    show p-1≠0 by linarith,show p+3≠0 by linarith,show p+2*r-1≠0 by linarith,
    show p+2*r+3≠0 by linarith] <;> ring

/-- No interpolation, moment approximation, or fitting of charges is
used: this is the actual integer Mack implementation for every J,d,n. -/
theorem block_shift {p:ℕ} (hp:1<p) (r i J d n:ℕ):
    block p (i+r) J d n=scale p r*block (p+2*r) i J d n:=by
  have V:(p:ℤ)+4+2*((i+r:ℕ):ℤ)=((p+2*r:ℕ):ℤ)+4+2*i:=by push_cast;ring
  have H:head₀ p (i+r) J=scale p r*head₀ (p+2*r:ℕ) i J:=by
    push_cast;exact head_shift (by exact_mod_cast hp) r i J
  unfold block;rw [V,H];ring

theorem one (g:ℕ→ℕ→ℚ) (p q l i j:ℕ):
    strip g p q l i j 1=g i j*block p i (2*j) (q-i) (2*l):=by
  simp [strip,product,addTerms]

/-- The independently known source coefficient v may have either sign.
Only the comparison coefficient must be nonzero for this divided form. -/
theorem transfer_single (g G:ℕ→ℕ→ℚ) {p:ℕ} (hp:1<p) (r q l i j:ℕ) (nz:G i j≠0):
    strip g p (q+r) l (i+r) j 1=
    g (i+r) j/(G i j)*scale p r*strip G (p+2*r) q l i j 1:=by
  rw [one,one,Nat.add_sub_add_right,block_shift hp]
  field_simp [nz] <;> ring

theorem trace_shift (g:ℕ→ℕ→ℚ) {p:ℕ} (hp:1<p) (r q l i k n:ℕ):
    strip g p (q+r) l (i+r) k n=
      scale p r*strip (fun a j=>g (a+r) j) (p+2*r) q l i k n:=by
  unfold strip product
  simp only [Nat.add_sub_add_right,block_shift hp]
  induction n with
  | zero=>simp [addTerms]
  | succ n ih=>rw [addTerms,addTerms,ih];ring

theorem odd_charges:scale 3 1=3/32 ∧ scale 5 1=3/40 ∧ scale 3 2=9/1280:=by
  norm_num [scale]

#print axioms block_shift
#print axioms transfer_single
#print axioms trace_shift
end
end AdS4CFT3.MellinOddKKFixedTwistTransfer
