import AdS4CFT3.ThermalHairPolarStaticRealPhysicalEnergyPath
import AdS4CFT3.ThermalHairPolarStaticBoundarySymplectic
import AdS4CFT3.ThermalHairSchwarzBFRealPhysicalEndpoints

/-!
# The exact hyperbolic vacuum is a real static-energy background

Construct the four-dimensional nonextremal vacuum profiles from the
actual horizon radius. The redshift positivity, differential Einstein
rows, horizon data and ordinary UV rates all hold at every radius
of the actual exterior. This prepares the new undivided static
stability criterion on the full warm-temperature/harmonic sector.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore.Vacuum
open Set Filter Complex Real
open scoped Topology

def mass (R : ℝ):=R*(R^2-1)
def s (R : ℝ):ℝ→ℝ:=vacuumSpeed (mass R)
def Z (R : ℝ):ℝ→ℝ:=vacuumRedshift (mass R)
def d : ℝ→ℝ:=fun _=>1
def p : ℝ→ℝ:=fun _=>0
def b : ℝ→ℝ:=fun _=>0
def M : ℝ→ℝ:=fun _=> -(9/4)
def k (R : ℝ):=(3*R^2-1)/R

theorem speed_positive {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (hr : R<r):0<s R r:=
  BF.RealWeyl.exterior_speed_pos rp hot hr

theorem redshift_positive {R r : ℝ} (rp : 0<R) (hot : 1<3*R^2) (hr : R<r):0<Z R r:=by
  have tr:=rp.trans hr
  have z:(Z R r)*r^2=2*r^3+mass R:=by dsimp [Z,vacuumRedshift];field_simp [tr.ne'] <;> ring
  have j:0<R*(3*R^2-1):=mul_pos rp (sub_pos.mpr hot)
  have t:0<(r-R)*(r^2+r*R+R^2):=mul_pos (sub_pos.mpr hr) (by positivity)
  have a:0<2*r^3+mass R:=by dsimp [mass];nlinarith
  exact pos_of_mul_pos_left (z ▸ a) (sq_nonneg r)

theorem speed_jet {R r : ℝ} (rn : r≠0):HasDerivAt (s R) (Z R r) r:=by
  have x:=hasDerivAt_id' r
  have h:HasDerivAt (fun t : ℝ=>mass R/t) (-mass R/r^2) r:=by
    convert (hasDerivAt_const r (mass R)).fun_div x rn using 1 <;> ring
  unfold s vacuumSpeed Z vacuumRedshift
  convert (((x.fun_pow 2).sub_const 1).fun_sub h) using 1 <;> ring

theorem redshift_jet {R r : ℝ} (rn : r≠0):HasDerivAt (Z R) (2*(1+s R r)/r^2) r:=by
  have x:=hasDerivAt_id' r
  have h:=((hasDerivAt_const r (mass R)).fun_div (x.fun_pow 2) (pow_ne_zero 2 rn))
  unfold Z vacuumRedshift s vacuumSpeed
  convert ((x.const_mul 2).fun_add h) using 1
  field_simp [rn] <;> ring

theorem real_background_geometry {R r : ℝ} (rp : 0<R) (hr : R<r) (γ : ℝ):
    RealGeometry r d (s R) (Z R) p b M γ:=by
  have rn: r≠0:=(rp.trans hr).ne'
  constructor
  · simp [d,p];exact hasDerivAt_const r 1
  · simpa [p] using speed_jet (R:=R) rn
  · simpa [p,d] using redshift_jet (R:=R) rn
  · simp [p,d,b];exact hasDerivAt_const r 0
  · simp [M,p,b];exact hasDerivAt_const r 0

theorem actual_vacuum_energy_geometry {R γ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (gp : 0<γ):
    RealExterior R d (s R) (Z R) p b M γ:=
  ⟨rp,fun _ h=>speed_positive rp hot h,fun _ h=>redshift_positive rp hot h,gp,
    fun _ h=>real_background_geometry rp h γ⟩

theorem actual_tip {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) :
    Horizon R (lift d) (lift (s R)) (lift (Z R)) (lift p) (lift b) 1 (k R) 0 0:=by
  have j : Tendsto (s R) (𝓝[>]R) (𝓝 (s R R)):=(speed_jet rp.ne').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h:s R R=0:=by dsimp [s,vacuumSpeed,mass];field_simp [rp.ne'] <;> ring
  rw [h] at j
  have f:Tendsto (Z R) (𝓝[>]R) (𝓝 (Z R R)):=(redshift_jet rp.ne').continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h':Z R R=k R:=by dsimp [Z,vacuumRedshift,mass,k];field_simp [rp.ne'] <;> ring
  rw [h'] at f
  have kp:0<k R:=div_pos (sub_pos.mpr hot) rp
  refine ⟨tendsto_const_nhds,?_,?_,tendsto_const_nhds,tendsto_const_nhds,ofReal_ne_zero.mpr kp.ne'⟩
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp j
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp f

theorem actual_falloff (R : ℝ):Falloff (lift d) (lift (s R)) (lift (Z R)) (lift p) (lift b):=by
  refine ⟨tendsto_const_nhds,?_,?_,?_,?_⟩
  · have e:=BF.RealWeyl.speed_relative_limit (R:=R)
    simpa [lift,Function.comp_def,s,vacuumSpeed,mass,BF.RealWeyl.f,ofReal_div,ofReal_pow] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp e
  · have inv:Tendsto (fun r : ℝ=>r⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
    have j:=((inv.pow 3).const_mul (mass R)).const_add 2
    have y:Tendsto (fun r : ℝ=>Z R r/r) atTop (𝓝 2):=by
      apply (show Tendsto (fun r : ℝ=>2+mass R*(r⁻¹)^3) atTop (𝓝 2) by simpa using j).congr'
      filter_upwards [eventually_ne_atTop (0:ℝ)] with r h;dsimp [Z,vacuumRedshift];field_simp [h] <;> ring
    simpa [lift,Function.comp_def,ofReal_div] using Complex.continuous_ofReal.continuousAt.tendsto.comp y
  · simpa [lift,p] using (tendsto_const_nhds (f:=(atTop : Filter ℝ)) (x:=(0:ℂ)))
  · simpa [lift,b] using (tendsto_const_nhds (f:=(atTop : Filter ℝ)) (x:=(0:ℂ)))

#print axioms actual_vacuum_energy_geometry
#print axioms actual_tip
#print axioms actual_falloff
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore.Vacuum
