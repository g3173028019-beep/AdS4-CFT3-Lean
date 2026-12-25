import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.DSlope

/-! # Construct the smooth measured Hawking gravity coefficient

Let s=a², b=R⁻¹=√(1−sc) for the true moving horizon,
χ_H=sL and γV(φ_H)=sV, the literal normalized lapse and
potential evaluations of the nonlinear compact branch. The true
physical temperature is K=4πT=e^(−sL)((3−2sV)/b−b).
Rationalization of 1−b and the analytic divided difference of
exp yields its exact removable quotient K=2+sQ. In particular
Q(0,c)=2c−2V(0,c)−2L(0,c). For the actual BF quartic horizon
profile V(0,c)=−9γH₀²/8 and L(0,c)=L₂; the old overlap
reciprocity is 9γH₀²/4−2L₂=γ(1+4L_shape). Thus no independent
hypothesis of a smooth measured physical Q is necessary.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientNormalizedHawkingGravity (L V:(ℝ×ℝ)→ℝ) (z:ℝ×ℝ):ℝ:=
  let b:=Real.sqrt (1-z.1*z.2)
  Real.exp (-(z.1*L z))*((3-2*z.1*V z)/b-b)

def freeQuotientConstructedGravityCoeff (L V:(ℝ×ℝ)→ℝ) (z:ℝ×ℝ):ℝ:=
  let b:=Real.sqrt (1-z.1*z.2)
  (2*z.2/(1+b)+z.2-2*V z-2*b*L z*dslope Real.exp 0 (z.1*L z))/(b*Real.exp (z.1*L z))

theorem free_quotient_constructed_gravity_readout
    (L V:(ℝ×ℝ)→ℝ) {s c:ℝ} (p:0<1-s*c):
    freeQuotientNormalizedHawkingGravity L V (s,c)=
      2+s*freeQuotientConstructedGravityCoeff L V (s,c):=by
  let b:=Real.sqrt (1-s*c)
  let l:=L (s,c)
  let v:=V (s,c)
  let e:=Real.exp (s*l)
  let d:=dslope Real.exp 0 (s*l)
  have bp:0<b:=Real.sqrt_pos.mpr p
  have ep:0<e:=Real.exp_pos _
  have B:b^2=1-s*c:=Real.sq_sqrt p.le
  have D:s*l*d=e-1:=by
    simpa [d,e,sub_zero,Real.exp_zero,smul_eq_mul] using sub_smul_dslope Real.exp 0 (s*l)
  have r:(1-b)*(1+b)=s*c:=by nlinarith [B]
  have r0:1-b=s*c/(1+b):=(eq_div_iff (by linarith)).mpr r
  unfold freeQuotientNormalizedHawkingGravity freeQuotientConstructedGravityCoeff
  change Real.exp (-(s*l))*((3-2*s*v)/b-b)=
    2+s*((2*c/(1+b)+c-2*v-2*b*l*d)/(b*e))
  rw [Real.exp_neg]
  change e⁻¹*((3-2*s*v)/b-b)=_
  have E:(3-2*s*v)/b-b=(2+s*(c-2*v))/b:=by
    field_simp [bp.ne']
    nlinarith [B]
  have N:s*(2*c/(1+b)+c-2*v-2*b*l*d)=2+s*(c-2*v)-2*b*e:=by
    calc
      _=2*(s*c/(1+b))+s*(c-2*v)-2*b*(s*l*d):=by ring
      _=_:=by rw [←r0,D];ring
  rw [E]
  rw [show s*((2*c/(1+b)+c-2*v-2*b*l*d)/(b*e))=s*(2*c/(1+b)+c-2*v-2*b*l*d)/(b*e) by ring,N]
  field_simp [bp.ne',ep.ne'] <;> ring

theorem free_quotient_constructed_gravity_bald_slice
    (L V:(ℝ×ℝ)→ℝ) (c:ℝ):
    freeQuotientConstructedGravityCoeff L V (0,c)=2*c-2*V (0,c)-2*L (0,c):=by
  simp [freeQuotientConstructedGravityCoeff,dslope_same,Real.deriv_exp]
  ring

theorem free_quotient_constructed_gravity_C1
    {L V:(ℝ×ℝ)→ℝ} {c₀:ℝ}
    (LC:ContDiffAt ℝ 1 L (0,c₀)) (VC:ContDiffAt ℝ 1 V (0,c₀)):
    ContDiffAt ℝ 1 (freeQuotientConstructedGravityCoeff L V) (0,c₀):=by
  let b:=fun z:ℝ×ℝ=>Real.sqrt (1-z.1*z.2)
  have B0:b (0,c₀)=1:=by simp [b]
  have B:ContDiffAt ℝ 1 b (0,c₀):=by
    have Q:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>1-z.1*z.2) (0,c₀):=by fun_prop
    exact Q.sqrt (by norm_num)
  have A:ContDiffAt ℝ 1 (fun z:ℝ×ℝ=>z.1*L z) (0,c₀):=contDiffAt_fst.mul LC
  have E:=A.exp
  have C:ContDiff ℝ 1 (dslope Real.exp 0):=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact ((analyticAt_dslope.mpr (analyticAt_rexp (x:=x)) : AnalyticAt ℝ (dslope Real.exp 0) x)).contDiffAt
  have D:=C.contDiffAt.comp (0,c₀) A
  change ContDiffAt ℝ 1
    (fun z:ℝ×ℝ=>(2*z.2/(1+b z)+z.2-2*V z-2*b z*L z*dslope Real.exp 0 (z.1*L z))/(b z*Real.exp (z.1*L z))) _
  fun_prop (disch:=norm_num [B0])

theorem free_quotient_constructed_gravity_actual_bald_coefficient
    {L V:(ℝ×ℝ)→ℝ} {c₀ H₀ γ L₂ Lshape:ℝ}
    (lap:∀ᶠ c in 𝓝 c₀,L (0,c)=L₂)
    (pot:∀ᶠ c in 𝓝 c₀,V (0,c)= -(9/8)*γ*H₀^2)
    (recip:9*γ*H₀^2/4-2*L₂=γ*(1+4*Lshape)):
    ∀ᶠ c in 𝓝 c₀,freeQuotientConstructedGravityCoeff L V (0,c)=2*c+γ*(1+4*Lshape):=by
  filter_upwards [lap,pot] with c l v
  rw [free_quotient_constructed_gravity_bald_slice,l,v]
  linarith [recip]

#print axioms free_quotient_constructed_gravity_readout
#print axioms free_quotient_constructed_gravity_C1
#print axioms free_quotient_constructed_gravity_actual_bald_coefficient
end AdS4CFT3.Scalar.Thermal.Homogeneous
