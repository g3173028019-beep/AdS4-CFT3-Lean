import AdS4CFT3.HydroElectricRNShearUVMoments
import AdS4CFT3.HydroElectricRNShearUVCompetitors
/-!
# Exponential control of the discarded thermal comparison density

The quartic RN blackening term allows the *signed* first correction.
Only the vacuum source density is extended past b, not the black-brane
energy or an assumed physical field. A weaker exponential in the
remaining integration variable yields a uniform, elementary Laplace
majorant, including the unphysical extrapolation beyond z=1.
-/
noncomputable section
set_option maxHeartbeats 335000
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def envelope (k z:ℝ):ℝ:=(4*z+3*z^2)*k^2*(1+2*k*z)*Real.exp (-k*z)
def slowMoment (k:ℝ) (n:ℕ) (z:ℝ):ℝ:=z^n*Real.exp (-(k*z))

theorem envelope_integral {k:ℝ} (kp:0<k):
    IntegrableOn (envelope k) (Ioi 0) ∧ (∫x in Ioi (0:ℝ),envelope k x)=20+42/k :=by
  have M (n:ℕ):IntegrableOn (slowMoment k n) (Ioi 0) ∧
      (∫z in Ioi (0:ℝ),slowMoment k n z)=(n.factorial:ℝ)/k^(n+1):=
    AdS4CFT3.M2PlanarGraph.calcGamma k kp n
  have ident:envelope k=fun z=>4*k^2*slowMoment k 1 z+
      (3*k^2+8*k^3)*slowMoment k 2 z+6*k^3*slowMoment k 3 z:=by
    funext z;unfold envelope slowMoment;rw [neg_mul];ring
  have A:=(M 1).1.const_mul (4*k^2)
  have B:=(M 2).1.const_mul (3*k^2+8*k^3)
  have C:=(M 3).1.const_mul (6*k^3)
  rw [ident];refine ⟨(A.add B).add C,?_⟩
  have AB:=A.add B
  change IntegrableOn (fun z=>4*k^2*slowMoment k 1 z+(3*k^2+8*k^3)*slowMoment k 2 z) (Ioi 0) at AB
  dsimp only
  rw [integral_add AB C,integral_add A B]
  simp only [integral_const_mul,(M 1).2,(M 2).2,(M 3).2]
  norm_num;field_simp [kp.ne'] <;>ring

theorem tail_pointwise {a k z:ℝ} (an:0≤a) (hot:a<3) (kp:0<k) (hz:b≤z):
    |linearTerm a k z|≤Real.exp (-k*b)*envelope k z:=by
  have bp:0<b:=by norm_num [b]
  have zp:=bp.trans_le hz
  have A:|(1+a)*z-a*z^2|≤4*z+3*z^2:=by
    apply abs_le.mpr;constructor
    · nlinarith only [mul_nonneg (show 0≤(1+a) by positivity) zp.le,
        mul_nonneg (sub_nonneg.mpr hot.le) (sq_nonneg z),zp.le]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hot.le) zp.le,mul_nonneg an (sq_nonneg z),sq_nonneg z]
  have L:Real.exp (-(2*k*z))≤Real.exp (-k*b)*Real.exp (-k*z):=by
    rw [←Real.exp_add];apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg kp.le (sub_nonneg.mpr hz)]
  have K:0≤1+2*k*z:=by positivity
  calc |linearTerm a k z|=|(1+a)*z-a*z^2| *k^2*(1+2*k*z)*Real.exp (-(2*k*z)):=by
           unfold linearTerm;rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg k),
             abs_of_nonneg K,abs_of_pos (Real.exp_pos _)]
       _≤(4*z+3*z^2)*k^2*(1+2*k*z)*(Real.exp (-k*b)*Real.exp (-k*z)):=by
           apply mul_le_mul _ L (Real.exp_pos _).le (by positivity)
           exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right A (sq_nonneg k)) K
       _=_:=by unfold envelope;ring

theorem integrated_tail {a k:ℝ} (an:0≤a) (hot:a<3) (kl:1≤k):
    |(∫z in (0:ℝ)..b,linearTerm a k z)-(3*(1+a)/4-a/k)|≤62*Real.exp (-k*b):=by
  have kp:0<k:=lt_of_lt_of_le zero_lt_one kl
  have Es:=envelope_integral kp
  have M:=analytic_moments kp a
  have bp:0<b:=by norm_num [b]
  have inc:Ioi b⊆Ioi 0:=Ioi_subset_Ioi bp.le
  have li:=M.1.mono_set inc;have ei:=Es.1.mono_set inc
  have C:=intervalIntegral.integral_interval_add_Ioi M.1 li
  rw [M.2.1] at C
  have F:0≤ᵐ[volume.restrict (Ioi (0:ℝ))] envelope k:=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    have zp:0<z:=hz;unfold envelope;positivity
  have L: (∫z in Ioi b,|linearTerm a k z|)≤∫z in Ioi b,Real.exp (-k*b)*envelope k z:=by
    apply integral_mono_ae li.abs (ei.const_mul (Real.exp (-k*b)))
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    exact tail_pointwise an hot kp (le_of_lt hz)
  have GI: (∫z in Ioi b,envelope k z)≤20+42/k:=by
    rw [←Es.2];exact setIntegral_mono_set Es.1 F inc.eventuallySubset
  have D:20+42/k≤62:=by have h:42/k≤42:=(div_le_iff₀ kp).mpr (by linarith);linarith
  rw [integral_const_mul] at L
  calc |(∫z in (0:ℝ)..b,linearTerm a k z)-(3*(1+a)/4-a/k)|=
      |∫z in Ioi b,linearTerm a k z|:=by rw [show (∫z in (0:ℝ)..b,linearTerm a k z)-(3*(1+a)/4-a/k)= -(∫z in Ioi b,linearTerm a k z) by linarith only [C],abs_neg]
       _≤∫z in Ioi b,|linearTerm a k z|:=abs_integral_le_integral_abs
       _≤62*Real.exp (-k*b):=by exact L.trans ((mul_le_mul_of_nonneg_left (GI.trans D) (Real.exp_pos _).le).trans_eq (mul_comm _ _))

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
