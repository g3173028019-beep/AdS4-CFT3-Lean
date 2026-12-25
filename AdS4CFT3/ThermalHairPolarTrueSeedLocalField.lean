import AdS4CFT3.ThermalHairPolarConstraintClosesSeed
import AdS4CFT3.ThermalHairPolarConstraintPhysicalJets

/-!
# Complete local stationary Einstein–KG field from the actual holomorphic seed

The input coefficients here are geometric data of the regular slab,
not the missing lapse derivative, a preexisting on-shell field, or
matching to a second incoming wave. At any ordinary point with
nonzero Schur determinant, reconstruct all five components of the
nonstatic true equations. The constraints are retained in their
uneliminated form and the wave has its prescribed advanced horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer ConstraintLift
open scoped Topology

structure PhysicalSlab {R t : ℝ} (H : SlabChart R t) (d s Z p b M τ : ℝ→ℝ) (γ : ℂ) : Prop where
  radius : 0<R
  speed : ∀r,R<r → s r≠0
  red : ∀r,R<r → Z r≠0
  rows : ∀x : Domain R t,R<x.val → PhysicalCoeffs H x (d x) (s x) (Z x) (p x) (b x)
  radial : ∀x : Domain R t,R<x.val → H.radius x=(x.val:ℂ)
  hessian : ∀x : Domain R t,R<x.val → H.mass x=(M x:ℂ)
  mixing : ∀x : Domain R t,R<x.val → H.metricMix x=(x.val:ℂ)^2*((p x:ℂ)*(Z x:ℂ)-(d x:ℂ)*(b x:ℂ))/(s x:ℂ)
  optical : ∀r,R<r → HasDerivAt τ (1/s r) r
  sJet : ∀r,R<r → DifferentiableAt ℝ s r
  redshift : ∀r,R<r → Z r=deriv s r+s r*(deriv d r/d r)
  geometry : ∀r,R<r → GeometricJet r (reField d) (reField s) (reField Z) (reField p) (reField b) (reField M) γ

theorem local_polynomial_equation {R t k : ℝ} {H : SlabChart R t} {d s Z p b M τ : ℝ→ℝ} {γ lam z C V : ℂ}
    {P : Seed R t} {rt : R<t} (S : SeedODE rt H d s k γ lam z C V P)
    (F : PhysicalSlab H d s Z p b M τ γ) (zn : z≠0) {r : ℝ} (er : r∈Ioo R t)
    (rank : ConstraintLift.gap r (d r) (s r) (Z r) (p r) γ lam z≠0) :
    let w:=seedWave rt.le s τ z P
    HasDerivAt w (polynomialVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r)) r :=by
  let x:Domain R t:=⟨r,Ioo_subset_Icc_self er⟩
  let a:=smoothAdvanced rt.le P;let h:=fun v=>exp (z*(τ v:ℂ));let w:=seedWave rt.le s τ z P
  have n:(r:ℂ)≠0:=ofReal_ne_zero.mpr (F.radius.trans er.1).ne'
  have sp:(s r:ℂ)≠0:=ofReal_ne_zero.mpr (F.speed r er.1)
  have Ad:=seed_exterior_jets S er (F.rows x er.1) (F.hessian x er.1) rfl (F.radial x er.1)
  have geo:=F.geometry r er.1
  have rs:(Z r:ℂ)=((deriv s r:ℝ):ℂ)+(s r:ℂ)*(((deriv d r:ℝ):ℂ)/(d r:ℂ)):=by
    exact_mod_cast F.redshift r er.1
  obtain ⟨_,_,I,Cst⟩:=actual_horizon_packet (τ:=τ) S F.radius F.speed zn F.rows
  have adm:=seed_satisfies_ADM S (F.rows x er.1) n sp (Complex.exp_ne_zero (z*(τ r:ℂ))) zn
  have o:offSlope r (d r) (s r) (Z r) (p r) γ lam z (w r)=sizeNormal (s r) z (h r) (a r):=by
    dsimp only [w,seedWave,a,h];rw [advanced_value rt.le P x.property];exact adm.1
  have Q:=actual_projected_rows (s:=reField s) (h:=h) n sp Ad (F.sJet r er.1).hasDerivAt.ofReal_comp
    (physical_phase_jet (F.optical r er.1) z) rs (F.mixing x er.1) o
  have D:diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0:=Cst r er
  have c:∀ᶠ v : ℝ in 𝓝 r,ConstraintLift.residual v (reField d v) (reField s v) (reField Z v) (reField p v) (reField b v) γ lam z (w v)=0:=by
    filter_upwards [Ioo_mem_nhds er.1 er.2] with u hu
    dsimp only [reField]
    rw [original_residual (ofReal_ne_zero.mpr (F.radius.trans hu.1).ne') (ofReal_ne_zero.mpr (F.speed u hu.1)) zn,Cst u hu,mul_zero]
  apply all_five_from_projected geo n sp (ofReal_ne_zero.mpr (F.red r er.1)) lam z rank c
  dsimp only [reField]
  rw [←on_shell_polynomial (ofReal_ne_zero.mpr (F.red r er.1)) D];exact Q

#print axioms local_polynomial_equation
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
