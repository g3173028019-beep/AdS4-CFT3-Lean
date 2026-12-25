import AdS4CFT3.MellinContactSphereBetaTriangle
import AdS4CFT3.MellinContactPhysicalBetaProfile
/-!
# Instantiate the sphere computation with the actual positive logistic transform

The positive beta-pair transform is proved on this contour by the
lightweight physical gamma estimate. No legacy build or input
Mellin contact response is required.
-/
namespace AdS4CFT3.MellinContactSphereActualBarnes
open Real MeasureTheory FourierTransform MellinContactPhysicalBetaProfile
open scoped FourierTransform
open MellinContactSphereBetaTriangle
noncomputable section
def actual : Profile where
  h:=hc
  integ:=fun ha hc'=>hci ha hc'
  freqInt:=fun ha hc'=>fti ha hc'
  cont:=hcc
  twice:=fun ha hc'=>double ha hc'
  vertical_pair:=by
    intro a c ha hc' x
    rw [transform ha hc' x]
    have nz:(Gamma (a+c):ℂ)≠0:=by exact_mod_cast (Gamma_pos_of_pos (add_pos ha hc')).ne'
    change _=(Gamma (a+c):ℂ)*(_/(Gamma (a+c):ℂ))
    field_simp [nz]
    unfold pair vertical G z
    push_cast;ring_nf
  add:=by
    intro a c b d z
    unfold hc h
    rw [Real.rpow_add (sigmoid_pos z),Real.rpow_add (sub_pos.mpr (sigmoid_lt_one z))]
    push_cast;ring
  euler:=by intro a c ha hc';simp only [hc,integral_complex_ofReal,mass ha hc']

theorem six_gammas (i j:ℕ):six i j=((MellinContactSphereHalfMoments.basis i j:ℝ)*π^2:ℝ):=
  MellinContactSphereBetaTriangle.physical actual i j
#print axioms six_gammas
end
end AdS4CFT3.MellinContactSphereActualBarnes
