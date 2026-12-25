import AdS4CFT3.MellinContactDoubleFourier
import AdS4CFT3.MellinContactSphereHalfMoments
/-!
# The six physical Gamma factors on the mixed mass-deformation contour

Choose Re(s/2)=Re(t/2)=5/8. All six Gamma arguments then have strictly
positive real parts before adding nonnegative polynomial shifts. The
Fourier frequencies in this normalized integral are -2πx,-2πy; thus
the two factors of d Im(s/2)/(2π) and d Im(t/2)/(2π) are included.
The first Barnes lemma with *real* parameters alone cannot integrate
the x variable at a complex y; the joint Fourier calculation does.
-/
namespace AdS4CFT3.MellinContactSphereBetaTriangle
open MeasureTheory Real FourierTransform
open scoped FourierTransform
noncomputable section

def vertical (a k:ℝ):ℂ:=Complex.Gamma ((a:ℂ)+(k:ℂ)*Complex.I)
def pair (a c x:ℝ):ℂ:=vertical a (-2*π*x)*vertical c (-(-2*π*x))

/-- 2√π is the normalization of the physical mixed mass functional.
The rational contact polynomial and its two canceling denominators
are not part of these six gamma factors. -/
def six (i j:ℕ):ℂ:=
  (2*sqrt π:ℝ)*(∫y,pair (1/8+j) (3/8) y*
    (∫x,pair (9/8+i) (3/8) x*pair (1/4) (1/4) (x+y)))

/-- Interface of the ordinary (already established) Euler beta
Fourier profile. It entails no Mellin contact values. -/
structure Profile where
  h : ℝ→ℝ→ℝ→ℂ
  integ : ∀{a c},0<a→0<c→Integrable (h a c)
  freqInt : ∀{a c},0<a→0<c→Integrable (𝓕 (h a c))
  cont : ∀a c,Continuous (h a c)
  twice : ∀{a c},0<a→0<c→∀z,𝓕 (𝓕 (h a c)) z=h c a z
  vertical_pair : ∀{a c},0<a→0<c→∀x,pair a c x=(Gamma (a+c):ℂ)*𝓕 (h a c) x
  add : ∀a c b d z,h a c z*h b d z=h (a+b) (c+d) z
  euler : ∀{a c},0<a→0<c→(∫z,h a c z)=((Gamma a*Gamma c/Gamma (a+c):ℝ):ℂ)

theorem ft_cont (f:ℝ→ℂ) (hf:Integrable f):Continuous (𝓕 f):=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

theorem spectral (P:Profile) {a c b d e f:ℝ}
    (ha:0<a) (hc:0<c) (hb:0<b) (hd:0<d) (he:0<e) (hf:0<f):
    MellinContactDoubleFourier.triangle (𝓕 (P.h a c)) (𝓕 (P.h e f)) (P.h b d)=
      ((Gamma (b+c+f)*Gamma (d+a+e)/Gamma (b+c+f+(d+a+e)):ℝ):ℂ):=by
  have product:(fun z=>P.h b d z*𝓕 (𝓕 (P.h a c)) z)=P.h (b+c) (d+a):=by
    funext z;rw [P.twice ha hc,P.add]
  rw [MellinContactDoubleFourier.collapse _ _ _ (ft_cont _ (P.integ ha hc))
      (ft_cont _ (P.integ he hf)) (P.cont _ _) (P.freqInt ha hc) (P.freqInt he hf)
      (P.integ hb hd) (by rw [product];exact P.cont _ _)
      (by rw [product];exact P.integ (by positivity) (by positivity))]
  simp_rw [P.twice ha hc,P.twice he hf,P.add]
  exact P.euler (by positivity) (by positivity)

theorem unnormalize (P:Profile) {a c b d e f:ℝ}
    (ha:0<a) (hc:0<c) (hb:0<b) (hd:0<d) (he:0<e) (hf:0<f):
    (∫y,pair e f y*(∫x,pair a c x*pair b d (x+y)))=
      (Gamma (e+f)*Gamma (a+c)*Gamma (b+d):ℝ)*
        MellinContactDoubleFourier.triangle (𝓕 (P.h a c)) (𝓕 (P.h e f)) (P.h b d):=by
  simp_rw [P.vertical_pair he hf,P.vertical_pair ha hc,P.vertical_pair hb hd]
  unfold MellinContactDoubleFourier.triangle
  have rearrange (x y:ℝ):
      ((Gamma (a+c):ℂ)*𝓕 (P.h a c) x)*((Gamma (b+d):ℂ)*𝓕 (P.h b d) (x+y))=
      ((Gamma (a+c):ℂ)*Gamma (b+d))*(𝓕 (P.h a c) x*𝓕 (P.h b d) (x+y)):=by ring
  simp_rw [rearrange,integral_const_mul]
  rw [←integral_const_mul]
  apply integral_congr_ae (.of_forall ?_);intro y
  push_cast;ring

/-- The physical source is on three positive vertical pairs. The
last Euler integral has one unit parameter: this is the origin of
the coupled (i+j+3/2) denominator, not a fitting assumption. -/
theorem physical (P:Profile) (i j:ℕ):
    six i j=((MellinContactSphereHalfMoments.basis i j:ℝ)*π^2:ℝ):=by
  rw [←MellinContactSphereHalfMoments.collapse]
  unfold MellinContactSphereHalfMoments.betaValue six
  rw [unnormalize P (by positivity) (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by norm_num),spectral P (by positivity) (by norm_num)
      (by norm_num) (by norm_num) (by positivity) (by norm_num)]
  have h1:(1/8+(j:ℝ))+(3/8)=1/2+j:=by ring
  have h2:(9/8+(i:ℝ))+(3/8)=3/2+i:=by ring
  have h3:(1/4:ℝ)+1/4=1/2:=by norm_num
  have h4:(1/4:ℝ)+3/8+3/8=1:=by norm_num
  have h5:(1/4:ℝ)+(9/8+i)+(1/8+j)=i+j+3/2:=by ring
  rw [h1,h2,h3,h4,h5,add_comm 1 ((i:ℝ)+j+3/2)]
  push_cast;ring
#print axioms spectral
#print axioms physical
end
end AdS4CFT3.MellinContactSphereBetaTriangle
