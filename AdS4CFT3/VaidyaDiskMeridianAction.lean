import AdS4CFT3.VaidyaDiskEFMetric

/-!
# Actual HRT embedding variation: EF action and the vacuum Jacobi boundary term

An arbitrary surface of revolution has two independent embedding
coordinates r,z and a time coordinate T=v+z; the latter need NOT
remain fixed in the deformation. We compute the first variation of its
Lorentzian induced area with variable geometry. The normalization below
omits 2πL². The mass coefficient is the complete η M(v); the general
first-variation theorem requires only its derivative at vacuum.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.VaidyaDisk
open AdS4CFT3.AnnularRT AdS4CFT3.AnnularHRT

def revEvent (T r z φ : ℝ) : Event := ⟨T-z,cylindricalPoint r z φ⟩
def revVelocity (r φ u v w k : ℝ) : Event := ⟨w-v,spinTangent r φ u v k⟩
def speedSquare (z u v w b : ℝ) := u^2+v^2-w^2+b*z^3*(w-v)^2
def curveDensity (r z u v w b : ℝ) := r*sqrt (speedSquare z u v w b)/z^2

theorem revolved_event_velocity {T r z φ : ℝ→ℝ} {s u v w k : ℝ}
    (R : HasDerivAt r u s) (Z : HasDerivAt z v s) (W : HasDerivAt T w s) (A : HasDerivAt φ k s) :
    EventVelocityAt (fun x=>revEvent (T x) (r x) (z x) (φ x)) (revVelocity (r s) (φ s) u v w k) s := by
  refine ⟨⟨?_,?_,Z⟩,W.fun_sub Z⟩
  · apply (R.fun_mul ((hasDerivAt_cos _).comp s A)).congr_deriv
    unfold revVelocity spinTangent; dsimp; ring
  · apply (R.fun_mul ((hasDerivAt_sin _).comp s A)).congr_deriv
    unfold revVelocity spinTangent; dsimp; ring

theorem revolved_ef_pair (m : ℝ→ℝ) (η T r z φ u v w k U V W K : ℝ) :
    efInner m η (revEvent T r z φ) (revVelocity r φ u v w k) (revVelocity r φ U V W K)=
      (u*U+v*V+r^2*k*K-w*W+η*m (T-z)*z^3*(w-v)*(W-V))/z^2 := by
  unfold efInner revEvent revVelocity spinTangent cylindricalPoint efBlackening; dsimp
  linear_combination (norm:=ring_nf) ((u*U+r^2*k*K)/z^2)*(sin_sq_add_cos_sq φ)

theorem genuine_meridian_density (m : ℝ→ℝ) {r : ℝ} (R : 0≤r) (η T z φ u v w : ℝ)
    (P : 0≤speedSquare z u v w (η*m (T-z))) :
    efArea m η (revEvent T r z φ) (revVelocity r φ u v w 0) (revVelocity r φ 0 0 0 1)=
      curveDensity r z u v w (η*m (T-z)) := by
  unfold efArea; simp only [revolved_ef_pair]
  have eq : (u*u+v*v+r^2*0*0-w*w+η*m (T-z)*z^3*(w-v)*(w-v))/z^2*
      ((0*0+0*0+r^2*1*1-0*0+η*m (T-z)*z^3*(0-0)*(0-0))/z^2)-
      ((u*0+v*0+r^2*0*1-w*0+η*m (T-z)*z^3*(w-v)*(0-0))/z^2)^2=
      r^2*speedSquare z u v w (η*m (T-z))/(z^2)^2 := by unfold speedSquare; ring
  rw [eq,sqrt_div (mul_nonneg (sq_nonneg r) P),sqrt_mul (sq_nonneg r),sqrt_sq R,sqrt_sq (sq_nonneg _)]; rfl

def kineticVariation (r z u v n dr dz du dv : ℝ) :=
  dr*n/z^2-2*r*n*dz/z^3+r*(u*du+v*dv)/(z^2*n)
def metricVariation (r z v n db : ℝ) := r*z*v^2*db/(2*n)

theorem varying_meridian_derivative {r z u v w b : ℝ→ℝ} {dr dz du dv dw db n : ℝ}
    (R : HasDerivAt r dr 0) (Z : HasDerivAt z dz 0) (U : HasDerivAt u du 0) (V : HasDerivAt v dv 0)
    (W : HasDerivAt w dw 0) (B : HasDerivAt b db 0)
    (ZZ : 0<z 0) (N : 0<n) (NS : u 0^2+v 0^2=n^2) (BW : w 0=0) (BB : b 0=0) :
    HasDerivAt (fun η=>curveDensity (r η) (z η) (u η) (v η) (w η) (b η))
      (kineticVariation (r 0) (z 0) (u 0) (v 0) n dr dz du dv+metricVariation (r 0) (z 0) (v 0) n db) 0 := by
  let q := fun η=>speedSquare (z η) (u η) (v η) (w η) (b η)
  have at0 : q 0=n^2 := by simp [q,speedSquare,BW,BB,NS]
  have dq : HasDerivAt q (2*(u 0*du+v 0*dv)+db*z 0^3*v 0^2) 0 := by
    apply (((((U.pow 2).fun_add (V.pow 2)).fun_sub (W.pow 2))).fun_add ((B.fun_mul (Z.pow 3)).fun_mul ((W.fun_sub V).pow 2))).congr_deriv
    dsimp only [Pi.pow_apply]; simp only [BB,BW]; ring
  have sq := dq.sqrt (show q 0≠0 from at0.trans_ne (pow_ne_zero 2 N.ne'))
  apply ((R.fun_mul sq).fun_div (Z.pow 2) (pow_ne_zero 2 ZZ.ne')).congr_deriv
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  rw [at0,sqrt_sq N.le]; unfold kineticVariation metricVariation; field_simp [N.ne',ZZ.ne']; ring

/-- Continuity in the injection parameter suffices at vacuum: the
possibly rapidly varying sampled source is multiplied by its amplitude. -/
theorem injection_derivative {M : ℝ→ℝ} (H : ContinuousAt M 0) :
    HasDerivAt (fun η=>η*M η) (M 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field]
  apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with η (K : η∈({0}ᶜ : Set ℝ))
  have nz : η≠0 := K
  simp [nz]

#print axioms genuine_meridian_density
#print axioms varying_meridian_derivative
end AdS4CFT3.VaidyaDisk
