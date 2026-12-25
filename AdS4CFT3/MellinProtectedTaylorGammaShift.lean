import AdS4CFT3.MellinProtectedScalarBarnesMoments
/-! # Exact angular Gamma shift on the open physical Fourier contour -/
namespace AdS4CFT3.MellinProtectedTaylorGammaShift
open Real
open MellinContactSphereBetaTriangle (pair vertical)
open MellinProtectedScalarBarnesMoments (y shifted)
noncomputable section
theorem line_re (ξ:ℝ):(y ξ).re=1/2:=by simp [y,Complex.add_re,Complex.mul_re]

theorem recur (n:ℕ) (ξ:ℝ):shifted (n+1) ξ=(y ξ+n)*shifted n ξ:=by
  have N:y ξ+(n:ℂ)≠0:=by
    intro H
    have R:=congrArg Complex.re H
    have E:(y ξ+(n:ℂ)).re=1/2+(n:ℝ):=by simp [Complex.add_re,line_re]
    rw [E,Complex.zero_re] at R
    exact (show (0:ℝ)<1/2+n by positivity).ne' R
  let G:=Complex.Gamma ((1/2:ℂ)+((-(-2*π*ξ):ℝ):ℂ)*Complex.I)
  have E (k:ℕ):shifted k ξ=Complex.Gamma (y ξ+k)*G*(Complex.Gamma (y ξ)*G):=by
    unfold shifted pair vertical y G
    push_cast;ring_nf
  rw [E,E]
  push_cast
  rw [show y ξ+(n+1)=y ξ+n+1 by ring,Complex.Gamma_add_one _ N]
  ring

#print axioms recur
end
end AdS4CFT3.MellinProtectedTaylorGammaShift
