import AdS4CFT3.HydroElectricRNDyonicPositiveJouleForm
/-!
# The finite-frequency Hall loss is bounded by the two longitudinal losses

For complex circular/elliptic probes the Hermitian loss tensor has
off-diagonal element i Im σ_xy. Electromagnetic duality fixes its
determinant exactly, giving an experimentally meaningful dichroism
inequality at any real nonzero frequency and real k with absorbing
RN horizon modes.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality.FiniteK

def diagonalX (c s:ℝ) (L U:ℂ):ℝ:=c^2*L.re+s^2*normSq L*U.re
def diagonalY (c s:ℝ) (L U:ℂ):ℝ:=c^2*U.re+s^2*normSq U*L.re
def offDiagonal (c s:ℝ) (L U:ℂ):ℝ:= -c*s*(L*U).im

lemma components {c s:ℝ} (unit:c^2+s^2=1) (L U:ℂ):
    let d:=den L U c s
    (L/d).re=diagonalX c s L U/normSq d ∧
    (U/d).re=diagonalY c s L U/normSq d ∧
    (hall L U c s).im=offDiagonal c s L U/normSq d:=by
  dsimp only
  have dr:(den L U c s).re=c^2+s^2*(L.re*U.re-L.im*U.im):=by
    unfold den;push_cast;simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,pow_two];ring
  have di:(den L U c s).im=s^2*(L.re*U.im+L.im*U.re):=by
    unfold den;push_cast;simp only [Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,pow_two];ring
  refine ⟨?_,?_,?_⟩
  · rw [Complex.div_re,dr,di];unfold diagonalX;simp only [Complex.normSq_apply];ring
  · rw [Complex.div_re,dr,di];unfold diagonalY;simp only [Complex.normSq_apply];ring
  · unfold hall offDiagonal;rw [Complex.div_im,dr,di]
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.ofReal_re,Complex.ofReal_im];linear_combination (norm:=ring)
      (-c*s*(L.re*U.im+L.im*U.re)/normSq (den L U c s))*unit

lemma unscaled_minor (c s:ℝ) (L U:ℂ) (unit:c^2+s^2=1):
    diagonalX c s L U*diagonalY c s L U-(offDiagonal c s L U)^2=
      L.re*U.re*normSq (den L U c s):=by
  unfold diagonalX diagonalY offDiagonal den
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    pow_two,Complex.ofReal_re,Complex.ofReal_im]
  -- The cross term in the Hermitian Gram determinant is the square
  -- of the imaginary part of the gyrotropic admittance.
  ring

theorem dichroism {L U:ℂ} (lp:0<L.re) (up:0<U.re) {c s:ℝ} (unit:c^2+s^2=1):
    let d:=den L U c s
    let X:=(L/d).re
    let Y:=(U/d).re
    let H:=(hall L U c s).im
    X*Y-H^2=L.re*U.re/normSq d ∧ H^2<X*Y:=by
  have dn:=passive_no_extra lp up unit
  have n:0<normSq (den L U c s):=Complex.normSq_pos.mpr dn
  obtain ⟨x,y,h⟩:=components unit L U
  have exact:=unscaled_minor c s L U unit
  dsimp only;rw [x,y,h]
  have norm:diagonalX c s L U/normSq (den L U c s)*(diagonalY c s L U/normSq (den L U c s))-
      (offDiagonal c s L U/normSq (den L U c s))^2=L.re*U.re/normSq (den L U c s):=by
    field_simp [n.ne'];linear_combination (norm:=ring) exact
  exact ⟨norm,by linarith only [norm,div_pos (mul_pos lp up) n]⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality.FiniteK
