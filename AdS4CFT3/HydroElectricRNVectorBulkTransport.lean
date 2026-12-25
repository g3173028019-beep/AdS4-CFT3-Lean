import AdS4CFT3.HydroElectricRNVectorGaugeFlux
import AdS4CFT3.HydroElectricRNVectorLandauBoundary
import AdS4CFT3.HydroElectricRNVectorRegularUniqueness
/-!
# The regular normalizable charge vector solves the unreduced field equations

The true areal metric perturbation H and gauge perturbation b, with
arbitrary signed boundary gradient ν=∂ₓn, are substituted into the
mixed Einstein--Maxwell curvature and the integrated contravariant
Maxwell current. The conserved outward current is −Dν. This is the
isobaric, zero-acceleration, zero-applied-field sector, not an arbitrary
homogeneous electric solution with a prescribed radial current.
-/
noncomputable section
set_option maxHeartbeats 315000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical

def potential (q h ν:ℝ):ℝ→ℝ:=fun r=>ν*b q h r
def component (q h ν:ℝ):ℝ→ℝ:=fun r=>ν*H q h r

theorem actual_jets {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (ν:ℝ):
    deriv (potential q h ν) r=ν*deriv (b q h) r ∧
    deriv (component q h ν) r=ν*deriv (H q h) r ∧
    deriv (deriv (component q h ν)) r=ν*deriv (deriv (H q h)) r := by
  have D:HasDerivAt (b q h) (deriv (b q h) r) r:=(electric_derivative hot hp hr.le).differentiableAt.hasDerivAt
  have J (t:ℝ) (ht:h<t):HasDerivAt (H q h) (deriv (H q h) t) t:=(metric_derivative hot hp ht.le).differentiableAt.hasDerivAt
  refine ⟨(D.const_mul ν).deriv,((J r hr).const_mul ν).deriv,?_⟩
  have Y:=((twice_metric hot hp hr).hasDerivAt.const_mul ν)
  have eq:deriv (component q h ν)=ᶠ[𝓝 r](fun t=>ν*deriv (H q h) t):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht;exact ((J t ht).const_mul ν).deriv
  exact (Y.congr_of_eventuallyEq eq).deriv

theorem solved_stationary_vector {q h r:ℝ} (hot:q^2<3) (hp:0<h) (hr:h<r) (ν:ℝ):
    let U:=Equation.background (q^2) h
    let n:=number q h;let F:=component q h ν;let V:=potential q h ν
    HasDerivAt (Bulk.equation r (U r) (deriv U r) (deriv (deriv U) r) n ν
      (F r) (deriv F r) (deriv (deriv F) r) (deriv V r)) 0 0 ∧
    HasDerivAt (fun e=> -(Flux.incoming r (U r) n ν (F r) (deriv V r) e)) (-(diffusion q h)*ν) 0:=by
  dsimp only
  have rp:=hp.trans hr;have un:=(Equation.exterior_positive hot hp hr).ne'
  have E:=einstein_residual hot hp hr;have M:=constant_maxwell hot hp hr.le
  obtain ⟨a,_,k⟩:=actual_jets hot hp hr ν
  constructor
  · apply (Bulk.actual_vector_einstein rp.ne' un _ _ _ _ _ _ _ _).congr_deriv
    apply div_eq_zero_iff.mpr;left;rw [a,k];unfold component;linear_combination (norm:=ring) ν*E
  · apply (Flux.maxwell_response rp _ _ _ _ _).neg.congr_deriv
    rw [a];unfold component;linear_combination (norm:=ring) -ν*M

/-- No applied boundary potential, no boundary momentum density;
the ordinary normalizable electric coefficient is the same current
obtained by raising the two field strength indices. -/
theorem normalizable_response {q h:ℝ} (hp:0<h) (hot:q^2<3) (ν:ℝ):
    Tendsto (potential q h ν) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>r*component q h ν r) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>r*potential q h ν r) atTop (𝓝 (-(diffusion q h)*ν)):=by
  have z:=source_limits (h:=h) hot;have e:=response_and_landau hp hot
  refine ⟨?_,?_,?_⟩
  · change Tendsto (fun r:ℝ=>ν*b q h r) atTop (𝓝 0)
    simpa using z.1.const_mul ν
  · have t:Tendsto (fun r:ℝ=>ν*(r^3*j q h r)) atTop (𝓝 0):=by simpa using e.2.const_mul ν
    apply t.congr';filter_upwards with r;unfold component H;ring
  · have t:Tendsto (fun r:ℝ=>ν*(r*b q h r)) atTop (𝓝 (-(diffusion q h)*ν)):=by simpa [mul_comm ν] using e.1.const_mul ν
    apply t.congr';filter_upwards with r;unfold potential;ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Physical
