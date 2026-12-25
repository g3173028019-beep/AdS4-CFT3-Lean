import AdS4CFT3.ThermalHairPolarADMFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Restoring Newton's constant by varying the radial action

Convention: the Einstein–Hilbert plus Gibbons–Hawking action has
prefactor (16πG₄)⁻¹, outward areal normal, and the scalar kinetic bracket
is −2γ(∂φ)² in that same action. For a spacelike radial slicing the
velocity bracket is K²−KᵢⱼKⁱʲ−2γ v². The coefficient multiplying the
archived mixed Brown–York tensor is therefore 1/(8πG₄), not an
independent fitting constant. No bulk equations, large-N quantization,
or sphere volume are needed in this local Legendre transformation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Newton
open Real Complex

def eh (G : ℝ):=(16*Real.pi*G)⁻¹
def byork (G : ℝ):=(8*Real.pi*G)⁻¹

theorem normalize (G : ℝ) : 2*eh G=byork G:=by
  by_cases n:G=0
  · simp [n,eh,byork]
  · unfold eh byork;field_simp [n,Real.pi_ne_zero] <;> ring

theorem byork_positive {G : ℝ} (h : 0<G) : 0<byork G:=by unfold byork;positivity

/-- Three induced mixed principal curvatures and the normal scalar speed. -/
def radialKinetic (G γ n V kt k₁ k₂ p : ℝ) :=
  eh G*n*V*((kt+k₁+k₂)^2-(kt^2+k₁^2+k₂^2)-2*γ*p^2)

/-- The varied velocities are three coordinate metric logarithmic velocities
and one ordinary scalar velocity. Their factors 1/(2n),1/n are not the same. -/
theorem canonical_momentum_from_EH {n : ℝ} (np : 0<n) (G γ V kt k₁ k₂ p t u v w : ℝ) :
    HasDerivAt (fun e : ℝ=>radialKinetic G γ n V (kt+e*t/(2*n)) (k₁+e*u/(2*n)) (k₂+e*v/(2*n)) (p+e*w/n))
      (byork G*V*((k₁+k₂)*t/2+(kt+k₂)*u/2+(kt+k₁)*v/2-2*γ*p*w)) 0 := by
  let T:=fun e : ℝ=>kt+e*t/(2*n)
  let U:=fun e : ℝ=>k₁+e*u/(2*n)
  let Vv:=fun e : ℝ=>k₂+e*v/(2*n)
  let W:=fun e : ℝ=>p+e*w/n
  have row (a b d : ℝ):HasDerivAt (fun e : ℝ=>a+e*b/d) (b/d) 0:=by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).div_const d).const_add a
  have jt:HasDerivAt T (t/(2*n)) 0:=row kt t _
  have ju:HasDerivAt U (u/(2*n)) 0:=row k₁ u _
  have jv:HasDerivAt Vv (v/(2*n)) 0:=row k₂ v _
  have jw:HasDerivAt W (w/n) 0:=row p w _
  have tr:=((jt.fun_add ju).fun_add jv).fun_pow 2
  have sq:=((jt.fun_pow 2).fun_add (ju.fun_pow 2)).fun_add (jv.fun_pow 2)
  apply (((tr.fun_sub sq).fun_sub ((jw.fun_pow 2).const_mul (2*γ))).const_mul (eh G*n*V)).congr_deriv
  dsimp [T,U,Vv,W];rw [←normalize G];field_simp [np.ne'] <;> ring

/-- Fixed-coordinate source cotangents include the inverse-metric
variation. This is why the time slot has +H while the angular slots
have −2C, over and above the perturbed determinant density η. -/
def cutTime (G : ℝ) (V reciprocal ks : ℂ) := -(byork G:ℂ)/2*V*reciprocal*(2*ks)
def cutArea (G : ℝ) (V reciprocal kt ks : ℂ) := 2*(byork G:ℂ)*V*reciprocal*(kt+ks)

theorem fixed_cut_jets (G : ℝ) (V η H C kt ks dt ds : ℂ) :
    HasDerivAt (fun e : ℂ=>cutTime G (V+e*V*η) (1+e*H) (ks+e*ds))
      (-(byork G:ℂ)*V/2*(2*ds+(η+H)*2*ks)) 0 ∧
    HasDerivAt (fun e : ℂ=>cutArea G (V+e*V*η) (1-e*(2*C)) (kt+e*dt) (ks+e*ds))
      (2*(byork G:ℂ)*V*(dt+ds+(η-2*C)*(kt+ks))) 0 := by
  have row (a b : ℂ) : HasDerivAt (fun e : ℂ=>a+e*b) b 0:=by simpa using ((hasDerivAt_id' (0:ℂ)).mul_const b).const_add a
  have vol:HasDerivAt (fun e : ℂ=>V+e*V*η) (V*η) 0:=by
    simpa only [mul_assoc] using row V (V*η)
  have invA:=((hasDerivAt_const (0:ℂ) 1).fun_sub ((hasDerivAt_id' (0:ℂ)).mul_const (2*C)))
  constructor
  · apply ((((vol.const_mul (-(byork G:ℂ)/2)).fun_mul (row 1 H)).fun_mul ((row ks ds).const_mul 2))).congr_deriv
    simp;ring
  · apply ((((vol.const_mul (2*(byork G:ℂ))).fun_mul invA).fun_mul ((row kt dt).fun_add (row ks ds)))).congr_deriv
    simp;ring

theorem actual_metric_scale {r s ρ : ℂ} (rn : r≠0) (sn : s≠0) (wn : ρ≠0)
    (G : ℝ) (Z p γ z cp : ℂ) (w : Cell) :
    let hp:=z*w 1/s+2*cp+4*γ*p*w 3-Z*w 0/s
    let M:=metricDensity r ρ (Z/s) (ρ*s) z s (w 0) (w 1) (w 2) hp cp
    (byork G:ℂ)*M.1=(byork G:ℂ)*(ADMslot r s Z p γ z w cp).1 ∧
    (byork G:ℂ)*M.2=(byork G:ℂ)*(ADMslot r s Z p γ z w cp).2.1 := by
  obtain ⟨a,b⟩:=actual_metric_densities rn sn wn Z p γ z cp w
  exact ⟨congrArg ((byork G:ℂ)*·) a,congrArg ((byork G:ℂ)*·) b⟩

/-- Independent diagonal source test: δg_AB=2m g_AB in two angular
dimensions; δ√g/√g=2m. The conjugates of (m,j) are (2P,2γA),
not (P,γA), when writing the full action Hessian. -/
theorem scalar_and_metric_action (G : ℝ) (harmonic γ P A m j : ℂ) :
    (byork G:ℂ)*harmonic*((P*(2*m)+P*(2*m))/2+2*γ*A*j)=
      2*(byork G:ℂ)*harmonic*(P*m+γ*A*j) := by ring

#print axioms canonical_momentum_from_EH
#print axioms fixed_cut_jets
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Newton
