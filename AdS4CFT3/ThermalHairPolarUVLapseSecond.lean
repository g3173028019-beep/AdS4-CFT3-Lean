import AdS4CFT3.ThermalHairPolarUVGaugeGeometry
import AdS4CFT3.ThermalHairPolarUVFirstJet

/-!
# Fast finite-hair lapse gradient and the conformal redshift factors

r³D′→0 is a lapse Einstein-equation consequence of the background BF
slope. The products and reciprocals below keep the first inverse-radius
error, since a bare o(1) estimate would not control divergent individual
terms in the boundary momentum subtraction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Filter Set Real
open scoped Topology

variable {g γ R : ℝ} {D S φ : ℝ→ℝ}

theorem fast_lapse_gradient (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) :
    Tendsto (fun r : ℝ=>r^3*deriv D r) atTop (𝓝 0) := by
  have N:Tendsto (fun r=>r^2*deriv φ r) atTop (𝓝 0):=F.normalFast.congr' (Eventually.of_forall (by intro r;ring))
  apply (show Tendsto (fun r=>γ*D r*(r^2*deriv φ r)^2) atTop (𝓝 0) by
    simpa using (F.lapse.const_mul γ).mul (N.pow 2)).congr'
  filter_upwards [eventually_gt_atTop R] with r e
  have k:=A.logLapse r e
  have h:deriv D r=γ*r*(deriv φ r)^2*D r:=(div_eq_iff (A.lapse r e).ne').mp k
  rw [h];ring

def normRed (D S : ℝ→ℝ) (r : ℝ) := (D r:ℂ)*(S r:ℂ)/(r:ℂ)^2
def normMixed (D S : ℝ→ℝ) (r : ℝ) := (r:ℂ)/((radialWeight D S r:ℂ)*(S r:ℂ))

theorem redshift_first (F : Rates D S φ) :
    FirstJet (normRed D S) 1 0 ∧ FirstJet (fun r : ℝ=>(r:ℂ)*(qOrbitSlope D S r:ℂ)/(S r:ℂ)) 2 0 := by
  have d:=FirstJet.ofReal F.lapse F.lapseFast;have n:=FirstJet.ofReal F.redshift F.redshiftFast
  have s:=FirstJet.ofReal F.speed F.speedFast
  have q:FirstJet (fun r : ℝ=>(D r:ℂ)*((S r:ℂ)/(r:ℂ)^2)) 1 0:=by simpa using d.mul s
  have v:FirstJet (fun r : ℝ=>((qOrbitSlope D S r:ℂ)/(r:ℂ))/((S r:ℂ)/(r:ℂ)^2)) 2 0:=by simpa using n.div s one_ne_zero
  constructor
  · apply q.congr;filter_upwards with r;dsimp [normRed];ring
  · apply v.congr;filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem inverse_root_first (A : QPolarBackData g γ R D S φ) (F : Rates D S φ) :
    FirstJet (normMixed D S) 1 0 := by
  have I:FirstJet (fun r=>1/normRed D S r) 1 0:=by simpa using (FirstJet.constant 1).div (redshift_first F).1 one_ne_zero
  have w:Tendsto (fun r : ℝ=>(r:ℂ)*(radialWeight D S r:ℂ)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp (radial_weight_limit A F)
  have s:Tendsto (fun r : ℝ=>(S r:ℂ)/(r:ℂ)^2) atTop (𝓝 1):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp F.speed
  have M:Tendsto (normMixed D S) atTop (𝓝 1):=by
    apply (show Tendsto (fun r : ℝ=>1/(((r:ℂ)*(radialWeight D S r:ℂ))*((S r:ℂ)/(r:ℂ)^2))) atTop (𝓝 1) by
      simpa only [Pi.div_def,one_mul,div_one] using (tendsto_const_nhds (x:=(1:ℂ))).div (w.mul s) (by norm_num)).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    dsimp only [normMixed];field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne'] <;> ring
  refine ⟨M,?_⟩
  apply (show Tendsto (fun r : ℝ=>(((r:ℂ)*(1/normRed D S r-1))/(normMixed D S r+1))) atTop (𝓝 0) by
    simpa only [Pi.div_def,zero_div] using I.rate.div (M.add_const 1) (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop R,(M.add_const 1).eventually_ne (by norm_num : (1:ℂ)+1≠0)] with r e a
  have V:=radial_weight_jet A e
  have sq:((radialWeight D S r:ℂ)^2)=((D r:ℂ)/(S r:ℂ)):=by exact_mod_cast V.2.1
  have sqM:(normMixed D S r)^2=1/normRed D S r:=by
    dsimp [normMixed,normRed];rw [div_pow,mul_pow,sq]
    field_simp [Complex.ofReal_ne_zero.mpr (A.lapse r e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne'] <;> ring
  rw [←sqM];field_simp [a] <;> ring

#print axioms fast_lapse_gradient
#print axioms inverse_root_first
end AdS4CFT3.Scalar.Thermal.Polar.UV
