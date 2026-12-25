import AdS4CFT3.DiskQESCovariantShapeVariationCore

/-!
# Actual mixed modular Hessian on a nonuniform null-cone cut

Use the true ray stress profile T(φ,r), arbitrary continuous positive
inverse cut radius b(φ), and arbitrary independent continuous shape
directions u,v. The CFT vacuum modular Hamiltonian input is the
standard cone formula, already integrated radially. Its second
shape response has the exactly local mixed form
2π∫ b(φ)^(-5) T(φ,1/b(φ)) u(φ)v(φ) dφ.
Both angular derivatives are justified by compact domination; this
is not a presumed functional form of the Hessian.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeModular

def shapeForce (T : ℝ×ℝ→ℝ) (b v : ℝ→ℝ) :=
  ∫φ in -π..π,rayForce (fun r=>T (φ,r)) (b φ)*v φ

def localCurvature (T : ℝ×ℝ→ℝ) (b : ℝ→ℝ) (φ : ℝ) :=
  2*π*(b φ)⁻¹^5*T (φ,(b φ)⁻¹)

def shapeHessian (T : ℝ×ℝ→ℝ) (b u v : ℝ→ℝ) :=
  ∫φ in -π..π,localCurvature T b φ*u φ*v φ

theorem varied_slice_d (b u : ℝ→ℝ) (s φ : ℝ) :
    HasDerivAt (fun s=>variedRim b u s φ) (u φ) s := by
  unfold variedRim
  simpa using ((hasDerivAt_id' s).mul_const (u φ)).const_add (b φ)

theorem charge_slice_contAt {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) {z : ℝ×ℝ}
    (P : 0<variedRim b u z.1 z.2) :
    ContinuousAt (fun z:ℝ×ℝ=>rayCharge (fun r=>T (z.2,r)) (variedRim b u z.1 z.2)) z := by
  have E (z : ℝ×ℝ) :
      rayCharge (fun r=>T (z.2,r)) (variedRim b u z.1 z.2)=
        2*π*(rayMoment T 2 (z.2,(variedRim b u z.1 z.2)⁻¹)-
          variedRim b u z.1 z.2*rayMoment T 3 (z.2,(variedRim b u z.1 z.2)⁻¹)) :=
    charge_split (C.comp (continuous_const.prodMk continuous_id)) _
  simp_rw [E]
  exact ((moment_parameter_contAt C B U 2 P).sub
    ((varied_cont B U).continuousAt.mul (moment_parameter_contAt C B U 3 P))).const_mul _

theorem force_slice_contAt {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u v : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) (V : Continuous v) {z : ℝ×ℝ}
    (P : 0<variedRim b u z.1 z.2) :
    ContinuousAt (fun z:ℝ×ℝ=>rayForce (fun r=>T (z.2,r)) (variedRim b u z.1 z.2)*v z.2) z := by
  exact ((moment_parameter_contAt C B U 3 P).const_mul (-2*π)).mul (V.comp continuous_snd).continuousAt

theorem curvature_slice_contAt {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u v : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) (V : Continuous v) {z : ℝ×ℝ}
    (P : 0<variedRim b u z.1 z.2) :
    ContinuousAt (fun z:ℝ×ℝ=>localCurvature T (variedRim b u z.1) z.2*u z.2*v z.2) z := by
  have R : ContinuousAt (fun z:ℝ×ℝ=>(variedRim b u z.1 z.2)⁻¹) z :=
    (varied_cont B U).continuousAt.inv₀ P.ne'
  have F : ContinuousAt (fun z:ℝ×ℝ=>T (z.2,(variedRim b u z.1 z.2)⁻¹)) z :=
    C.continuousAt.comp (continuous_snd.continuousAt.prodMk R)
  unfold localCurvature
  exact ((((R.pow 5).const_mul (2*π)).mul F).mul (U.comp continuous_snd).continuousAt).mul (V.comp continuous_snd).continuousAt

theorem true_shape_force {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) (P : ∀φ∈angleDomain,0<b φ) :
    HasDerivAt (fun s=>charge T (variedRim b u s)) (shapeForce T b u) 0 := by
  obtain ⟨δ,D,H⟩:=positive_strip B U P
  let F:=fun s φ=>rayCharge (fun r=>T (φ,r)) (variedRim b u s φ)
  let G:=fun s φ=>rayForce (fun r=>T (φ,r)) (variedRim b u s φ)*u φ
  have HF : ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (Icc (-δ) δ×ˢangleDomain) :=
    fun z Z=>(charge_slice_contAt C B U (H z.1 Z.1 z.2 Z.2)).continuousWithinAt
  have HG : ContinuousOn (fun z:ℝ×ℝ=>G z.1 z.2) (Icc (-δ) δ×ˢangleDomain) :=
    fun z Z=>(force_slice_contAt C B U U (H z.1 Z.1 z.2 Z.2)).continuousWithinAt
  have J : ∀s∈Icc (-δ) δ,∀φ∈angleDomain,HasDerivAt (fun x=>F x φ) (G s φ) s := by
    intro s S φ Q
    have Cφ : Continuous (fun r:ℝ=>T (φ,r)):=C.comp (continuous_const.prodMk continuous_id)
    have R : HasDerivAt (rayCharge (fun r=>T (φ,r)))
      (rayForce (fun r=>T (φ,r)) (variedRim b u s φ)) (variedRim b u s φ) := physical_force Cφ (H s S φ Q)
    have J0:=R.comp s (varied_slice_d b u s φ)
    simpa only [Function.comp_def,F,G] using J0
  have A:=angle_derivative D HF HG J
  simpa [F,G,charge,shapeForce,variedRim] using A

theorem true_mixed_hessian {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u v : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) (V : Continuous v) (P : ∀φ∈angleDomain,0<b φ) :
    HasDerivAt (fun s=>shapeForce T (variedRim b u s) v) (shapeHessian T b u v) 0 := by
  obtain ⟨δ,D,H⟩:=positive_strip B U P
  let F:=fun s φ=>rayForce (fun r=>T (φ,r)) (variedRim b u s φ)*v φ
  let G:=fun s φ=>localCurvature T (variedRim b u s) φ*u φ*v φ
  have HF : ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (Icc (-δ) δ×ˢangleDomain) :=
    fun z Z=>(force_slice_contAt C B U V (H z.1 Z.1 z.2 Z.2)).continuousWithinAt
  have HG : ContinuousOn (fun z:ℝ×ℝ=>G z.1 z.2) (Icc (-δ) δ×ˢangleDomain) :=
    fun z Z=>(curvature_slice_contAt C B U V (H z.1 Z.1 z.2 Z.2)).continuousWithinAt
  have J : ∀s∈Icc (-δ) δ,∀φ∈angleDomain,HasDerivAt (fun x=>F x φ) (G s φ) s := by
    intro s S φ Q
    exact (((stress_jet (C.comp (continuous_const.prodMk continuous_id)) (H s S φ Q)).comp s
      (varied_slice_d b u s φ)).mul_const (v φ))
  have A:=angle_derivative D HF HG J
  simpa [F,G,shapeForce,shapeHessian,localCurvature,variedRim] using A

theorem varied_translation (b u : ℝ→ℝ) (s x : ℝ) :
    variedRim (variedRim b u s) u (x-s)=variedRim b u x := by
  funext φ; unfold variedRim; ring

theorem actual_derivative_at_cut {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) {s : ℝ} (P : ∀φ∈angleDomain,0<variedRim b u s φ) :
    HasDerivAt (fun x=>charge T (variedRim b u x)) (shapeForce T (variedRim b u s) u) s := by
  have Bs : Continuous (variedRim b u s):=B.add (U.const_mul s)
  have A:=true_shape_force C Bs U P
  have D:=HasDerivAt.comp_of_eq s A ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  simpa only [Function.comp_def,varied_translation,mul_one] using D

theorem actual_shape_hessian {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) (P : ∀φ∈angleDomain,0<b φ) :
    deriv (deriv (fun s=>charge T (variedRim b u s))) 0=shapeHessian T b u u := by
  obtain ⟨δ,D,H⟩:=positive_strip B U P
  have E : deriv (fun s=>charge T (variedRim b u s))=ᶠ[𝓝 0]
      (fun s=>shapeForce T (variedRim b u s) u) := by
    filter_upwards [Icc_mem_nhds (neg_neg_of_pos D) D] with s S
    exact (actual_derivative_at_cut C B U (H s S)).deriv
  exact ((true_mixed_hessian C B U U P).congr_of_eventuallyEq E).deriv

theorem hessian_symmetric (T : ℝ×ℝ→ℝ) (b u v : ℝ→ℝ) :
    shapeHessian T b u v=shapeHessian T b v u := by
  unfold shapeHessian; apply intervalIntegral.integral_congr; intro φ _; ring

#print axioms true_shape_force
#print axioms true_mixed_hessian
#print axioms actual_shape_hessian
end AdS4CFT3.DiskQES.ConeModular
