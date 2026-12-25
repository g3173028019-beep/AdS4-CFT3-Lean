import AdS4CFT3.ThermalCFTTransform
import AdS4CFT3.ThermalSpectralShape
import AdS4CFT3.ScalarKernelMass

/-! Exact two-sided thermal holographic comparison. The CFT quantity is a
Fourier–H² integral of a separated half-period position-space correlator. The
bulk quantity is the imaginary part of the source-normalized ingoing KG
response. They have independent derivations; the last matching constant comes
from the certified Euclidean bulk source normalization, not a fitted number. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real
open scoped ComplexConjugate
noncomputable section

lemma cft_argument_match (s xi ω:ℝ):lineArg (1+s) (Kminus xi ω)=aMode s xi (ω:ℂ)+(s:ℂ) ∧
    conj (lineArg (1+s) (Kplus xi ω))=bMode s xi (ω:ℂ)+(s:ℂ):=by
  constructor;all_goals
    simp only[lineArg,Kminus,Kplus,aMode,bMode,gaussA,gaussB,betaMinus,horizonExp] <;>
    apply Complex.ext <;> simp[Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im] <;> ring

lemma transverse_gamma_all (s:ℝ):transverseConst (3/2+s)=Real.sqrt Real.pi*Real.Gamma (1+s)/Real.Gamma (3/2+s):=by
  unfold transverseConst AdS4CFT3.AdSContactThree.beta;rw[Real.Gamma_one_half_eq,show (3/2+s)-1/2=1+s by ring,show (1/2:ℝ)+(1+s)=3/2+s by ring]

lemma transverse_gamma {s:ℝ}(hs:0<s):transverseConst (3/2+s)=Real.sqrt Real.pi*Real.Gamma (1+s)/Real.Gamma (3/2+s):=transverse_gamma_all s

/-- Independently calculated *boundary* spectral profile, including its real
normalization and reality, not merely proportionality as a function of ω. -/
theorem boundary_thermal_profile_range {s:ℝ}(hs:-1<s)(xi ω:ℝ):
    cftHalfTransform (3/2+s) xi ω=((Real.sqrt Real.pi/(2*Real.Gamma (3/2+s)*Real.Gamma (1+s))*gammaProfile s xi ω:ℝ):ℂ):=by
  rw[boundary_transform (by linarith:1/2<3/2+s),show (3/2+s)-1/2=1+s by ring,transverse_gamma_all s,Complex.Gamma_ofReal]
  obtain ⟨A,B⟩:=cft_argument_match s xi ω
  rw[A,show Complex.normSq (Complex.Gamma (lineArg (1+s) (Kplus xi ω)))=Complex.normSq (Complex.Gamma (bMode s xi (ω:ℂ)+(s:ℂ))) by rw[←B,Complex.Gamma_conj,Complex.normSq_conj]]
  have g:((Real.Gamma (1+s)):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h:((Real.Gamma (3/2+s)):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  unfold gammaProfile;push_cast;field_simp [g,h] <;> ring

theorem boundary_thermal_profile {s:ℝ}(hs:0<s)(xi ω:ℝ):
    cftHalfTransform (3/2+s) xi ω=((Real.sqrt Real.pi/(2*Real.Gamma (3/2+s)*Real.Gamma (1+s))*gammaProfile s xi ω:ℝ):ℂ):=boundary_thermal_profile_range (by linarith) xi ω

/-- The physical spatial two-point normalization for a unit bulk quadratic
action and a unit boundary delta source: (2ν)CΔ with CΔ=1/kernelMass(Δ). -/
def bulkPositionNorm (s:ℝ):ℝ:=2*s/kernelMass (3/2+s)

/-- Thermal spectral dictionary in 2πT=1 units, with *no* ratio left as an
unknown constant. `sinh(πω)` is derived, not assumed as a KMS constraint.
The sign of Im is the inward-flux, e^(−iωt) convention. -/
theorem thermal_holographic_match {s:ℝ}(hs:0<s)(hS:s<1)(xi ω:ℝ):
    2*s*(green s xi (ω:ℂ)).im=Real.sinh (Real.pi*ω)*bulkPositionNorm s*(cftHalfTransform (3/2+s) xi ω).re:=by
  rw[absorption_shape xi ω hs hS,boundary_thermal_profile hs xi ω,Complex.ofReal_re]
  unfold bulkPositionNorm;rw[kernelMass_gamma (by linarith:3/2<3/2+s),show (3/2+s)-3/2=s by ring,add_comm 1 s,Real.Gamma_add_one hs.ne']
  have P:Real.pi^(3/2:ℝ)=Real.pi*Real.sqrt Real.pi:=by rw[Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add Real.pi_pos,Real.rpow_one]
  rw[P];field_simp[Real.pi_ne_zero,(Real.sqrt_pos.mpr Real.pi_pos).ne',(Real.Gamma_pos_of_pos hs).ne',(Real.Gamma_pos_of_pos (show 0<3/2+s by linarith)).ne',hs.ne'] <;> ring

#print axioms thermal_holographic_match
end
end AdS4CFT3.Scalar.Thermal
