import AdS4CFT3.DiskQESAngularAllModeOrthogonality
import AdS4CFT3.DiskQESNonradialHarmonicWeakEntropy

/-!
# True arbitrary-output angular cross projection on the full disk

The leading force may have any positive incoming frequency and
the correcting mode any nonnegative frequency, including radial
and exceptional dipole outputs. The actual two-dimensional
quadratic cross density and physical source pair are integrated
over the entire circle. Orthogonality removes unmatched modes,
and equal positive modes give the true normalized radial Jacobi
pairing with the physical factor π. Finite measured cross energy
also provides the required radial weak-pair integrability.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Harmonic
open Angular Renyi.Disk

theorem all_mode_cross_projection {n m : ℕ} (N : 0<n) (t u du v dv : ℝ):
    (∫φ in (0:ℝ)..2*π,
      crossDensity t (du*cos ((n:ℝ)*φ)) (-(n:ℝ)*u*sin ((n:ℝ)*φ))
        (dv*cos ((m:ℝ)*φ)) (-(m:ℝ)*v*sin ((m:ℝ)*φ)))=
      if n=m then π*(radialWeight t*du*dv+(n:ℝ)^2*angularWeight t*u*v) else 0 := by
  let f:=fun φ:ℝ=>(radialWeight t*du*dv)*(cos ((n:ℝ)*φ)*cos ((m:ℝ)*φ))
  let g:=fun φ:ℝ=>((n:ℝ)*m*angularWeight t*u*v)*(sin ((n:ℝ)*φ)*sin ((m:ℝ)*φ))
  have A:Continuous f:=by unfold f;fun_prop
  have B:Continuous g:=by unfold g;fun_prop
  have E:(fun φ:ℝ=>crossDensity t (du*cos ((n:ℝ)*φ)) (-(n:ℝ)*u*sin ((n:ℝ)*φ))
        (dv*cos ((m:ℝ)*φ)) (-(m:ℝ)*v*sin ((m:ℝ)*φ)))=fun φ=>f φ+g φ:=by
    funext φ;unfold f g crossDensity;ring
  rw [E,intervalIntegral.integral_add (A.intervalIntegrable _ _) (B.intervalIntegrable _ _)]
  unfold f g
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,arbitrary_cosine_product,arbitrary_sine_product]
  by_cases H:n=m
  · subst m;rw [if_pos rfl,if_neg N.ne',if_pos ⟨rfl,N⟩,if_pos rfl];ring
  · simp [H]

def modalMeasuredCross (n m : ℕ) (u v : ℝ→ℝ) :=
  fullCross (harmonicJetR n (deriv u)) (harmonicJetA n u) (harmonicJetR m (deriv v)) (harmonicJetA m v)

def modalSourcePair (n m : ℕ) (j v : ℝ→ℝ) (x : ℝ×ℝ) :=
  j x.1*cos ((n:ℝ)*x.2)*v x.1*cos ((m:ℝ)*x.2)

theorem modalMeasuredCross_inner {n m : ℕ} (N : 0<n) (u v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross n m u v (t,φ))=
      if n=m then π*(radialWeight t*deriv u t*deriv v t+(n:ℝ)^2*angularWeight t*u t*v t) else 0 := by
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  have E:(fun φ:ℝ=>modalMeasuredCross n m u v (t,φ))=
      fun φ=>crossDensity t (deriv u t*cos ((n:ℝ)*φ)) (-(n:ℝ)*u t*sin ((n:ℝ)*φ))
        (deriv v t*cos ((m:ℝ)*φ)) (-(m:ℝ)*v t*sin ((m:ℝ)*φ)):=by
    funext φ;unfold modalMeasuredCross fullCross harmonicJetR harmonicJetA waveFlux wave
    simp
  rw [E];exact all_mode_cross_projection N t (u t) (deriv u t) (v t) (deriv v t)

theorem modalSourcePair_inner {n m : ℕ} (N : 0<n) (j v : ℝ→ℝ) (t : ℝ):
    (∫φ in Ioc (0:ℝ) (2*π),modalSourcePair n m j v (t,φ))=
      if n=m then π*j t*v t else 0 := by
  rw [←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤2*π)]
  have E:(fun φ:ℝ=>modalSourcePair n m j v (t,φ))=
      fun φ=>(j t*v t)*(cos ((n:ℝ)*φ)*cos ((m:ℝ)*φ)):=by
    funext φ;unfold modalSourcePair;ring
  rw [E,intervalIntegral.integral_const_mul,arbitrary_cosine_product]
  by_cases H:n=m
  · rw [if_pos H,if_neg N.ne',if_pos H];ring
  · simp [H]

theorem modal_cross_zero_unmatched {n m : ℕ} (N : 0<n) (H : n≠m) (u v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross n m u v) diskMeasure):
    (∫x,modalMeasuredCross n m u v x ∂diskMeasure)=0 := by
  unfold diskMeasure at *
  rw [integral_prod _ I]
  have E:(fun t=>∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross n m u v (t,φ))=(fun _=>0):=by
    funext t;rw [modalMeasuredCross_inner N u v t,if_neg H]
  rw [E];simp

theorem modal_source_zero_unmatched {n m : ℕ} (N : 0<n) (H : n≠m) (j v : ℝ→ℝ)
    (I : Integrable (modalSourcePair n m j v) diskMeasure):
    (∫x,modalSourcePair n m j v x ∂diskMeasure)=0 := by
  unfold diskMeasure at *
  rw [integral_prod _ I]
  have E:(fun t=>∫φ in Ioc (0:ℝ) (2*π),modalSourcePair n m j v (t,φ))=(fun _=>0):=by
    funext t;rw [modalSourcePair_inner N j v t,if_neg H]
  rw [E];simp

theorem modal_cross_matched_integrable {n : ℕ} (N : 0<n) (j v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross n n (response n j) v) diskMeasure):
    IntervalIntegrable (responsePair n j v) volume 0 1 := by
  unfold diskMeasure at I
  have H:=I.integral_prod_left.const_mul (π⁻¹)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply H.congr
  apply ae_of_all;intro t
  change π⁻¹*(∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross n n (response n j) v (t,φ))=responsePair n j v t
  rw [modalMeasuredCross_inner N (response n j) v t,if_pos rfl,(weights_agree t).1,(weights_agree t).2]
  unfold responsePair
  field_simp [Real.pi_ne_zero]

theorem modal_cross_matched {n : ℕ} (N : 0<n) (j v : ℝ→ℝ)
    (I : Integrable (modalMeasuredCross n n (response n j) v) diskMeasure):
    (∫x,modalMeasuredCross n n (response n j) v x ∂diskMeasure)=
      π*(∫t in (0:ℝ)..1,responsePair n j v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  change (∫φ in Ioc (0:ℝ) (2*π),modalMeasuredCross n n (response n j) v (t,φ))=π*responsePair n j v t
  rw [modalMeasuredCross_inner N (response n j) v t,if_pos rfl,(weights_agree t).1,(weights_agree t).2]
  rfl

theorem modal_source_matched {n : ℕ} (N : 0<n) (j v : ℝ→ℝ)
    (I : Integrable (modalSourcePair n n j v) diskMeasure):
    (∫x,modalSourcePair n n j v x ∂diskMeasure)=π*(∫t in (0:ℝ)..1,j t*v t) := by
  unfold diskMeasure at *
  rw [integral_prod _ I,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t T
  change (∫φ in Ioc (0:ℝ) (2*π),modalSourcePair n n j v (t,φ))=π*(j t*v t)
  rw [modalSourcePair_inner N j v t,if_pos rfl];ring

#print axioms modal_cross_matched_integrable
#print axioms modal_cross_zero_unmatched
#print axioms modal_source_matched
end AdS4CFT3.DiskQES.Harmonic
