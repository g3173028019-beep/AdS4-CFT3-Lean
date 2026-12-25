import AdS4CFT3.ThermalHairIngressContinuation
import AdS4CFT3.ThermalHairResponseLinearity

/-!
# A normalized ingoing profile is determined before choosing the UV source

Apply the Volterra uniqueness directly to two characteristic solutions
with a real Laplace exponent, including s=0. The advanced-time
velocity and radial slope of each field, not just an abstract scalar
ODE, supply the integrating-factor equation. Positivity of the
surface gravity restricts this to the nonextremal physical branch.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R s κh Uh : ℝ} {D F U h k : ℝ→ℝ} {H V : ℝ→ℝ→ℝ}

lemma qIngress_from_wave (X : QCharacteristicWave R D F U H V) (t : ℝ) (C : QSchwRegularRadial R (H t))
    (coherent : ∀ r,R<r → V t r=s*H t r) : QIngressMode R s D F U (H t) := by
  refine ⟨C,?_⟩
  intro r p
  have g:HasDerivAt (V t) (s*deriv (H t) r) r:=((C.diff r p).hasDerivAt.const_mul s).congr_of_eventuallyEq
    (qSchwExterior_germ p coherent)
  apply (X.kg t r p).congr_deriv
  rw [g.deriv,coherent r p]; unfold qIngressLoad; ring

lemma QIngressMode.linear2 (H : QIngressMode R s D F U h) (K : QIngressMode R s D F U k) (c d : ℝ) :
    QIngressMode R s D F U (qWaveLin c d h k) := by
  refine ⟨H.field.linear2 K.field c d,?_⟩
  intro r p
  have j:=((H.kg r p).const_mul c).fun_add ((K.kg r p).const_mul d)
  apply (j.congr_of_eventuallyEq (qSchwExterior_germ p (fun x a=>qWaveLin_momentum c d (H.field.diff x a) (K.field.diff x a)))).congr_deriv
  rw [qWaveLin_deriv c d (H.field.diff r p) (K.field.diff r p)]
  unfold qIngressLoad qWaveLin; ring

theorem qIngress_same_seed (G : QCharNormalGeometry R κh Uh D F U) (pos : 0<κh) (S : 0≤s)
    (H : QIngressMode R s D F U h) (K : QIngressMode R s D F U k) (J : ContinuousOn U (Ioi R)) {a : ℝ}
    (h0 : Tendsto h (𝓝[>]R) (𝓝 a)) (k0 : Tendsto k (𝓝[>]R) (𝓝 a)) :
    ∀ r,R<r → h r=k r := by
  have L:Tendsto (qWaveLin 1 (-1) h k) (𝓝[>]R) (𝓝 0):=by
    have B:=h0.sub k0; rw [sub_self] at B
    apply B.congr'; filter_upwards with r; unfold qWaveLin; ring
  have u:=qIngress_horizon_normalization_unique G pos S (H.linear2 K 1 (-1)) J L
  intro r p; apply sub_eq_zero.mp; simpa [qWaveLin,←sub_eq_add_neg] using u r p

def QOrderedSeedReadout (g γ a : ℝ) : Prop :=
  ∀ {s t b : ℝ} {H V K W : ℝ→ℝ→ℝ},0≤s →
    QCharacteristicWave (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) H V →
    QCharacteristicWave (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) K W →
    QSchwRegularRadial (qTR g γ a) (H t) → QSchwRegularRadial (qTR g γ a) (K t) →
    (∀ r,qTR g γ a<r → V t r=s*H t r) → (∀ r,qTR g γ a<r → W t r=s*K t r) →
    Tendsto (H t) (𝓝[>](qTR g γ a)) (𝓝 b) → Tendsto (K t) (𝓝[>](qTR g γ a)) (𝓝 b) →
    ∀ r,qTR g γ a<r → H t r=K t r

theorem actual_ordered_unique_ingoing_seed (g γ : ℝ) : ∀ᶠ a : ℝ in 𝓝 0,QOrderedSeedReadout g γ a := by
  filter_upwards [actual_ordered_surface_gravity g γ,actual_ordered_positive_temperature g γ,qThermal_path g γ] with a G P path
  intro s t b H V K W S X Y h k cx cy x y
  exact qIngress_same_seed G (by positivity) S (qIngress_from_wave X t h cx) (qIngress_from_wave Y t k cy)
    (qAreal_jacobi_cont path.2.self_of_nhds) x y

#print axioms actual_ordered_unique_ingoing_seed
end
end AdS4CFT3.Scalar.Thermal
