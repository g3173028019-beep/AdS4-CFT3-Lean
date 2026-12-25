import AdS4CFT3.ThermalHairPolarUVInducedMetric
import AdS4CFT3.ThermalHairPolarUVSectionCurvature

/-!
# The anisotropic mixed stress at a compact cutoff and its boundary limit

For outward normal nʳ=1/ρ and K=+½£ₙq, the tracefree radial shear
of the mixed second fundamental form equals e′/ρ. This follows by
varying both q⁻¹ and ∂ᵣq; varying only the latter leaves a spurious
2e/r term. The intrinsic Einstein counterterm has zero scaled limit in
this angular projection. Isotropic counterterms cannot affect it.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton
open scoped Topology

namespace Section

def spatialBlock (c e lam Y : ℂ) (H : Tensor) (i j : I) := c*Y*δ i j+e*shape lam Y H i j

/-- δq_ij=2r²B_ij and δqⁱʲ=−2B_ij/r² in a spatial intrinsic normal
frame. The two contributions to the mixed extrinsic curvature appear
before projecting out the trace. -/
def extrinsicVariation (rho r c cp e ep lam Y : ℂ) (H : Tensor) (i j : I) :=
  (∑ l:I,((-2*spatialBlock c e lam Y H i l/r^2)*(2*r*δ l j)+
    δ i l/r^2*(4*r*spatialBlock c e lam Y H l j+2*r^2*spatialBlock cp ep lam Y H l j)))/(2*rho)

theorem mixed_extrinsic {rho r : ℂ} (wp : rho≠0) (rp : r≠0) (c cp e ep lam Y : ℂ) (H : Tensor) (i j : I) :
    extrinsicVariation rho r c cp e ep lam Y H i j=spatialBlock cp ep lam Y H i j/rho := by
  fin_cases i <;> fin_cases j <;> simp [extrinsicVariation,Fin.sum_univ_two,spatialBlock,δ] <;>
    field_simp [rp,wp] <;> ring

theorem extrinsic_projection {rho r : ℂ} (wp : rho≠0) (rp : r≠0) (isotropic c cp e ep lam Y : ℂ)
    (H : Tensor) (harmonic : H 0 0+H 1 1= -lam*Y) (i j : I) :
    traceFree (fun a b=>isotropic*δ a b+extrinsicVariation rho r c cp e ep lam Y H a b) i j=
      ep/rho*shape lam Y H i j := by
  have col:=mixed_extrinsic wp rp c cp e ep lam Y H
  have diag:H 1 1= -lam*Y-H 0 0:=by linear_combination harmonic
  fin_cases i <;> fin_cases j <;> simp [traceFree,col,spatialBlock,shape,δ,diag] <;>
    field_simp [wp] <;> ring

end Section

def extrinsicStress (D S : ℝ→ℝ) (e : ℝ→ℂ) (r : ℝ) := deriv e r/(radialWeight D S r:ℂ)
def curvatureStress (D S : ℝ→ℝ) (z : ℂ) (p k e : ℝ→ℂ) (r : ℝ) :=
  Section.intrinsicShear ((D r:ℂ)*(S r:ℂ)) (r:ℂ) z (p r) (k r) (e r)

theorem finite_extrinsic_shear {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {z m h : ℂ} {ξ J t L : ℝ→ℂ} (G : SurfaceGauge R D S z m h ξ J t L) {r : ℝ} (e : R<r) :
    (r:ℂ)^3*extrinsicStress D S (boundaryShape L) r=(r:ℂ)*(radialWeight D S r:ℂ)*ξ r := by
  have W:=radial_weight_jet A e
  have ws:((radialWeight D S r:ℂ)^2)=((D r:ℂ)/(S r:ℂ)):=by exact_mod_cast W.2.1
  have d:deriv (boundaryShape L) r= -angleDrive D S ξ r:=(G.angleJet r e).neg.deriv
  unfold extrinsicStress;rw [d];unfold angleDrive
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne',
    Complex.ofReal_ne_zero.mpr W.1.ne'] at ws ⊢
  rw [←ws]

theorem curvature_shear_limit {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    {z m h : ℂ} {p k c e : ℝ→ℂ} (M : InducedNormals z m h p k c e) :
    Tendsto (fun r : ℝ=>(r:ℂ)^3*curvatureStress D S z p k e r) atTop (𝓝 0) := by
  have k1:=radius_loss (k:=1) M.shift
  have e1:=radius_loss (k:=1) (radius_loss (k:=2) M.shear)
  simp only [pow_one] at k1 e1
  have ds:Tendsto (fun r : ℝ=>(D r:ℂ)*((S r:ℂ)/(r:ℂ)^2)) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp
      (show Tendsto (fun r=>D r*(S r/r^2)) atTop (𝓝 1) by simpa only [mul_one] using F.lapse.mul F.speed)
  have term:=(((e1.const_mul (z^2)).sub (k1.const_mul z)).div ds one_ne_zero).add (M.lapse.div_const 2)
  apply (show Tendsto (fun r : ℝ=>((z^2*((r:ℂ)*e r)-z*((r:ℂ)*k r))/((D r:ℂ)*((S r:ℂ)/(r:ℂ)^2))+
      ((r:ℂ)*p r)/2)) atTop (𝓝 0) by
    simpa only [Pi.div_def,mul_zero,sub_zero,zero_div,zero_add] using term).congr'
  filter_upwards [eventually_gt_atTop R] with r u
  dsimp only [curvatureStress,Section.intrinsicShear]
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans u).ne',Complex.ofReal_ne_zero.mpr (A.lapse r u).ne',
    Complex.ofReal_ne_zero.mpr (A.speed r u).ne'] <;> ring

theorem subtracted_shear_limit {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    {z m h : ℂ} {H J ξ t L p k c : ℝ→ℂ} (X : RadialGauge R D S H ξ h)
    (G : SurfaceGauge R D S z m h ξ J t L) (M : InducedNormals z m h p k c (boundaryShape L)) (counter : ℂ) :
    Tendsto (fun r : ℝ=>(r:ℂ)^3*(extrinsicStress D S (boundaryShape L) r+
      counter*curvatureStress D S z p k (boundaryShape L) r)) atTop (𝓝 (-h/2)) := by
  have rho:Tendsto (fun r : ℝ=>(r:ℂ)*(radialWeight D S r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (radial_weight_limit A F)
  have E:Tendsto (fun r : ℝ=>(r:ℂ)^3*extrinsicStress D S (boundaryShape L) r) atTop (𝓝 (-h/2)):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(radialWeight D S r:ℂ)*ξ r) atTop (𝓝 (-h/2)) by simpa only [one_mul] using rho.mul X.tip).congr'
    filter_upwards [eventually_gt_atTop R] with r u using (finite_extrinsic_shear A G u).symm
  apply (show Tendsto (fun r : ℝ=>(r:ℂ)^3*extrinsicStress D S (boundaryShape L) r+
      counter*((r:ℂ)^3*curvatureStress D S z p k (boundaryShape L) r)) atTop (𝓝 (-h/2)) by
      simpa only [mul_zero,add_zero] using E.add ((curvature_shear_limit A F M).const_mul counter)).congr'
  filter_upwards with r;ring

#print axioms Section.extrinsic_projection
#print axioms subtracted_shear_limit
end AdS4CFT3.Scalar.Thermal.Polar.UV
