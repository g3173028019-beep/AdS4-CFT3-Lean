import AdS4CFT3.HydroNonlinearRNOpticalInertia

/-!
# Separating source polarization from the expensive radial kernels

The incoming master responses enter as two complex scalar ports.
Prove the source polynomial once with independent coefficients, then
instantiate the actual bulk boundary response. No approximation to the
individual radial master solutions is involved.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

def sourcePort (m n ν R : ℝ) (A B : ℂ) (u v : Source) :=
  (R:ℂ)*(((n*Optical.vertex m ν (forceSource u)*Optical.vertex m ν (forceSource v)/(ν^2*(m-n)):ℝ):ℂ)*A-
    ((m*Optical.vertex n ν (forceSource u)*Optical.vertex n ν (forceSource v)/(ν^2*(m-n)):ℝ):ℂ)*B)

theorem port_decomposition (m n ν R : ℝ) (A B : ℂ) (u : Source) :
    let f:=sourcePort m n ν R A B
    f u u=(u.1:ℂ)^2*f metric metric+
      (2*(u.1:ℂ)*(u.2:ℂ))*f metric electricSource+(u.2:ℂ)^2*f electricSource electricSource := by
  unfold sourcePort Optical.vertex forceSource metric electricSource
  dsimp only; push_cast; ring

theorem general_polarized_response (β α K ω : ℝ) (u : Source) :
    forceSpectrum β α K u u ω=(u.1:ℂ)^2*forceSpectrum β α K metric metric ω+
    (2*(u.1:ℂ)*(u.2:ℂ))*forceSpectrum β α K metric electricSource ω+
    (u.2:ℂ)^2*forceSpectrum β α K electricSource electricSource ω := by
  let q:=K/chartRadius β α; let a:=(chartCharge α)^2
  let m:=rightRoot a (q^2); let n:=leftRoot a (q^2)
  let h:=admissible_chart α; let t:=realAxis (ω/chartRadius β α)
  let R:=chartRadius β α; let ν:=electricUnit (chartCharge α) R
  exact port_decomposition m n ν (R*RN.horizonTemp (chartCharge α) R) (master h (q^2) m t) (master h (q^2) n t) u

theorem imaginary_quadratic (a b : ℝ) (A B C : ℂ) :
    (((a:ℂ)^2*A+2*(a:ℂ)*(b:ℂ)*B+(b:ℂ)^2*C).im)=a^2*A.im+2*a*b*B.im+b^2*C.im := by
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow]
  have e:2*(a:ℂ)*(b:ℂ)=((2*a*b:ℝ):ℂ) := by push_cast; ring
  rw [e]; simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]

theorem quadratic_difference (β α b K ω : ℝ) (u : Source) :
    difference β α b K u u ω=u.1^2*difference β α b K metric metric ω+
      2*u.1*u.2*difference β α b K metric electricSource ω+
      u.2^2*difference β α b K electricSource electricSource ω := by
  unfold difference
  rw [general_polarized_response _ _ _ _ u,general_polarized_response _ _ _ _ u,imaginary_quadratic,imaginary_quadratic]; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
