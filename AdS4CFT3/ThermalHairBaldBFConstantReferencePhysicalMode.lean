import AdS4CFT3.ThermalHairSchwarzBFRealRobinThreshold
import AdS4CFT3.ThermalHairBaldBFPhysicalSeriesMaster
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto

/-! # The true homogeneous unit-radius reference in the physical BF Weyl variables

The historical marginal quotient reference has compact radial
u=r⁻², red=qStatic/u^(3/4), with actual logarithmic finite part
3 log 2, and compact reduced flux E=(1−u)u red′+1/2.
Its exact reduced Gauss equation is E′=3 red/16 and the
refined BF rate is (u red′+1/2)red→0. Transport this actual
reference to the ordinary areal Weyl pair Y=red(u),
P=1−2E(u), proving the true first-order physical equations,
regular horizon and strong BF traces. The true reference's
known old radial identities are the explicit inputs; the
deep old quotient dependency closure is not replicated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Filter Set Real
open scoped Topology

structure UnitConstantBFReference (red flux:ℝ→ℝ):Prop where
  positive:∀u>0,0<red u
  radial:∀u>0,DifferentiableAt ℝ red u
  fluxFormula:∀u>0,flux u=(1-u)*(u*deriv red u)+1/2
  fluxJet:∀u>0,HasDerivAt flux (3/16*red u) u
  finite:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 (3*Real.log 2))
  refined:Tendsto (fun u=>(u*deriv red u+1/2)*red u) (𝓝[>](0:ℝ)) (𝓝 0)

def constantReferenceCoordinate (r:ℝ):ℝ:=(r⁻¹)^2
def constantReferenceField (red:ℝ→ℝ) (r:ℝ):ℝ:=red (constantReferenceCoordinate r)
def constantReferenceMomentum (flux:ℝ→ℝ) (r:ℝ):ℝ:=1-2*flux (constantReferenceCoordinate r)

theorem constant_reference_coordinate_jet {r:ℝ} (rp:0<r):
    HasDerivAt constantReferenceCoordinate (-2/r^3) r:=by
  have H:HasDerivAt (fun t:ℝ=>1-coordinate t) (-2/r^3) r:=by
    simpa only [neg_div] using (coordinate_derivative rp).const_sub 1
  convert H using 1
  funext t
  unfold constantReferenceCoordinate coordinate
  ring

theorem constant_reference_coordinate_positive {r:ℝ} (rp:0<r):
    0<constantReferenceCoordinate r:=sq_pos_of_pos (inv_pos.mpr rp)

theorem constant_reference_coordinate_UV:
    Tendsto constantReferenceCoordinate atTop (𝓝[>](0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  have H:Tendsto (fun r:ℝ=>(r⁻¹)^2) atTop (𝓝 ((0:ℝ)^2)):=(tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2
  have H0:Tendsto constantReferenceCoordinate atTop (𝓝 (0:ℝ)):=by
    unfold constantReferenceCoordinate
    simpa only [zero_pow (by norm_num:2≠0)] using H
  refine ⟨H0,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp using constant_reference_coordinate_positive rp

theorem constant_reference_coordinate_tip:
    Tendsto constantReferenceCoordinate (𝓝[>](1:ℝ)) (𝓝 1):=by
  simpa [constantReferenceCoordinate] using
    ((constant_reference_coordinate_jet (show (0:ℝ)<1 by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem actual_constant_reference_weyl_mode
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux):
    RealWeyl.Mode 1 0 0 (constantReferenceField red) (constantReferenceMomentum flux):=by
  constructor
  · intro r hr
    have rp:0<r:=zero_lt_one.trans hr
    have u:=constant_reference_coordinate_positive rp
    have f:RealWeyl.f 1 r=r^2*coordinate r:=by
      unfold RealWeyl.f coordinate
      field_simp [rp.ne'] <;> ring
    apply ((A.radial _ u).hasDerivAt.comp r (constant_reference_coordinate_jet rp)).congr_deriv
    unfold constantReferenceMomentum RealWeyl.kinetic
    rw [A.fluxFormula _ u,f]
    dsimp [constantReferenceCoordinate,coordinate]
    have fn:r^2-1≠0:=(by nlinarith [sq_nonneg (r-1)] : 0<r^2-1).ne'
    field_simp [rp.ne',fn] <;> ring
  · intro r hr
    have rp:0<r:=zero_lt_one.trans hr
    have h:=A.fluxJet _ (constant_reference_coordinate_positive rp)
    apply (((h.comp r (constant_reference_coordinate_jet rp)).const_mul 2).const_sub 1).congr_deriv
    unfold RealWeyl.potential RealWeyl.angular constantReferenceField
    ring

theorem actual_constant_reference_horizon_readouts
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux):
    Tendsto (constantReferenceField red) (𝓝[>](1:ℝ)) (𝓝 (red 1))∧
      Tendsto (constantReferenceMomentum flux) (𝓝[>](1:ℝ)) (𝓝 0):=by
  have R:ContinuousAt red 1:=(A.radial 1 zero_lt_one).continuousAt
  have F:ContinuousAt flux 1:=(A.fluxJet 1 zero_lt_one).continuousAt
  have E:flux 1=1/2:=by rw [A.fluxFormula 1 zero_lt_one];norm_num
  constructor
  · exact R.tendsto.comp constant_reference_coordinate_tip
  · have H:=((F.tendsto.comp constant_reference_coordinate_tip).const_mul 2).const_sub 1
    rw [E] at H
    change Tendsto (fun r=>1-2*flux (constantReferenceCoordinate r)) (𝓝[>] (1:ℝ)) (𝓝 0)
    simpa [Function.comp_def] using H

theorem actual_reference_red_tends_top {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux):
    Tendsto red (𝓝[>](0:ℝ)) atTop:=by
  apply tendsto_atTop.mpr
  intro B
  have L:=Real.tendsto_log_nhdsGT_zero
  have near:=A.finite.eventually (Ioi_mem_nhds (show 3*Real.log 2-1<3*Real.log 2 by linarith))
  filter_upwards [near,L.eventually (eventually_lt_atBot (2*(3*Real.log 2-1-B)))] with u a b
  linarith

theorem actual_reference_log_ratio {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux) (μ:ℝ):
    Tendsto (fun u=>(-Real.log u/2-Real.log μ)/red u) (𝓝[>](0:ℝ)) (𝓝 1):=by
  have invR:Tendsto (fun u=>(red u)⁻¹) (𝓝[>](0:ℝ)) (𝓝 0):=
    tendsto_inv_atTop_zero.comp (actual_reference_red_tends_top A)
  have rem:=A.finite.add_const (Real.log μ)
  have D:=((rem.mul invR).neg).const_add 1
  apply (show Tendsto (fun u=>1-(red u+Real.log u/2+Real.log μ)*(red u)⁻¹) (𝓝[>](0:ℝ)) (𝓝 1)
    by simpa [sub_eq_add_neg,add_comm] using D).congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  have n:(red u)≠0:=(A.positive u U).ne'
  field_simp [n] <;> ring

theorem actual_reference_log_flux {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux) (μ:ℝ):
    Tendsto (fun u=>(-Real.log u/2-Real.log μ)*flux u) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have ut:Tendsto (fun u:ℝ=>u) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have X:Tendsto (fun u:ℝ=>u*Real.log u) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r:=1) zero_lt_one
  have U:Tendsto (fun u:ℝ=>1-u) (𝓝[>](0:ℝ)) (𝓝 1):=by simpa using ut.const_sub 1
  have V:=((U.mul (actual_reference_log_ratio A μ)).mul A.refined)
  have W:Tendsto (fun u:ℝ=>u*(-Real.log u/2-Real.log μ)/2) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have e:=((X.neg.div_const 2).sub (ut.mul_const (Real.log μ))).div_const 2
    apply (show Tendsto (fun u:ℝ=> (-(u*Real.log u)/2-u*Real.log μ)/2) _ _ by simpa using e).congr'
    filter_upwards with u
    ring
  apply (show Tendsto (fun u=>(1-u)*((-Real.log u/2-Real.log μ)/red u)*
    ((u*deriv red u+1/2)*red u)+u*(-Real.log u/2-Real.log μ)/2) (𝓝[>](0:ℝ)) (𝓝 0)
      by simpa using V.add W).congr'
  filter_upwards [self_mem_nhdsWithin] with u U
  have n:(red u)≠0:=(A.positive u U).ne'
  rw [A.fluxFormula u U]
  field_simp [n] <;> ring

theorem actual_constant_reference_physical_BF
    {red flux:ℝ→ℝ} (A:UnitConstantBFReference red flux) {μ:ℝ} (mp:0<μ):
    RealWeyl.StrongBF (fun r=>Real.log (r/μ))
      (constantReferenceField red) (constantReferenceMomentum flux) 1 (3*Real.log 2+Real.log μ):=by
  have logeq:∀ᶠ r in atTop,Real.log (r/μ)= -Real.log (constantReferenceCoordinate r)/2-Real.log μ:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    rw [Real.log_div rp.ne' mp.ne']
    unfold constantReferenceCoordinate
    rw [Real.log_pow,Real.log_inv]
    ring
  constructor
  · apply ((A.finite.add_const (Real.log μ)).comp constant_reference_coordinate_UV).congr'
    filter_upwards [logeq] with r e
    unfold constantReferenceField
    rw [e]
    simp only [Function.comp_apply]
    ring
  · have T:Tendsto (fun u=> -2*((-Real.log u/2-Real.log μ)*flux u)) (𝓝[>](0:ℝ)) (𝓝 0):=by
      simpa only [mul_zero] using (actual_reference_log_flux A μ).const_mul (-2)
    apply (T.comp constant_reference_coordinate_UV).congr'
    filter_upwards [logeq] with r e
    unfold constantReferenceMomentum
    rw [e]
    simp only [Function.comp_apply]
    ring

#print axioms actual_constant_reference_weyl_mode
#print axioms actual_constant_reference_physical_BF
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
