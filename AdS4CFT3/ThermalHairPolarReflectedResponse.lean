import AdS4CFT3.ThermalHairPolarReflectedShooting

/-!
# Retarded reality symmetry of the full, coupled compact stress/scalar response

For two actual center columns, reflecting their ordinary shooting data
reflects both source determinants and all five driven output slots.
Thus the reality relation holds with all Brown–York and running Robin
contacts present. The explicit nonzero-determinant qualification in the
physical interpretation is necessary: a totalized quotient at a pole is
not the physical response. In the time convention exp(−iωt) the result
is G(−conj ω)=conj G(ω).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer
open scoped Topology ComplexConjugate

structure MirrorMatrix (P Q : SpectralMatrix) (z : ℂ) : Prop where
  m₀ : Q.m₀ (conj z)=conj (P.m₀ z)
  m₁ : Q.m₁ (conj z)=conj (P.m₁ z)
  j₀ : Q.j₀ (conj z)=conj (P.j₀ z)
  j₁ : Q.j₁ (conj z)=conj (P.j₁ z)

theorem MirrorMatrix.det_value {P Q : SpectralMatrix} {z : ℂ} (H : MirrorMatrix P Q z) :
    Q.det (conj z)=conj (P.det z) :=by simp [SpectralMatrix.det,H.m₀,H.m₁,H.j₀,H.j₁]

theorem MirrorMatrix.pole_iff {P Q : SpectralMatrix} {z : ℂ} (H : MirrorMatrix P Q z) :
    Q.det (conj z)=0 ↔ P.det z=0 :=by rw [H.det_value];simp

theorem MirrorMatrix.full_tensor {P Q : SpectralMatrix} {z : ℂ} (H : MirrorMatrix P Q z)
    {u v u' v' : ℂ→Cell} (U : u' (conj z)=cc (u z)) (V : v' (conj z)=cc (v z)) (m j : ℂ) :
    Q.tensor u' v' (conj m) (conj j) (conj z)=cc (P.tensor u v m j z) :=by
  have s:Q.size (conj m) (conj j) (conj z)=conj (P.size m j z):=by
    simp [SpectralMatrix.size,H.m₁,H.j₁,H.det_value]
  have v:Q.matter (conj m) (conj j) (conj z)=conj (P.matter m j z):=by
    simp [SpectralMatrix.matter,H.m₀,H.j₀,H.det_value]
  funext i
  dsimp only [SpectralMatrix.tensor]
  rw [s,v,U,V]
  simp [cc,Pi.smul_apply,smul_eq_mul]

theorem ReflectedAt.source_matrices {U V U' V' : BoundaryChannels} {z : ℂ}
    (u : ReflectedAt U U' z) (v : ReflectedAt V V' z) (κ μ : ℝ) :
    MirrorMatrix (fixedMatrix U V) (fixedMatrix U' V') z ∧
    MirrorMatrix (mixedMatrix U V κ μ) (mixedMatrix U' V' κ μ) z :=by
  refine ⟨⟨u.metric,v.metric,u.normal,v.normal⟩,⟨u.metric,v.metric,?_,?_⟩⟩
  · exact (u.outputs 0 0 0 0 κ μ).2.2
  · exact (v.outputs 0 0 0 0 κ μ).2.2

theorem real_ensemble_response {U V U' V' : BoundaryChannels} {z : ℂ}
    (u : ReflectedAt U U' z) (v : ReflectedAt V V' z) (γ lam A B κ μ : ℝ) :
    let D:=fixedMatrix U V;let E:=fixedMatrix U' V'
    let K:=mixedMatrix U V κ μ;let L:=mixedMatrix U' V' κ μ
    E.det (conj z)=conj (D.det z) ∧ L.det (conj z)=conj (K.det z) ∧
    ∀m j : ℂ,(D.det z≠0 → E.tensor (U'.dirFields γ lam A B μ) (V'.dirFields γ lam A B μ)
      (conj m) (conj j) (conj z)=cc (D.tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j z)) ∧
    (K.det z≠0 → L.tensor (U'.mixFields γ lam A B κ μ) (V'.mixFields γ lam A B κ μ)
      (conj m) (conj j) (conj z)=cc (K.tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j z)) :=by
  obtain ⟨D,K⟩:=u.source_matrices v κ μ
  obtain ⟨a,b,-⟩:=u.outputs γ lam A B κ μ
  obtain ⟨c,d,-⟩:=v.outputs γ lam A B κ μ
  exact ⟨D.det_value,K.det_value,fun m j=>⟨fun _=>D.full_tensor a c m j,fun _=>K.full_tensor b d m j⟩⟩

/-- A source-free pole of the actual center pencil has a reflected partner,
whether or not either determinant has a simple zero. This does not prove
that a pole is attained at any specified frequency. -/
theorem RealExterior.source_zeros_reflect {R a g γ lam : ℝ} {d s Z φ p : ℝ→ℝ}
    (H : RealExterior a d s Z φ p g) (ra : R<a) (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {v u : ℂ→Cell} {z : ℂ} (j : AnalyticAt ℂ v z) (k : AnalyticAt ℂ u z)
    {w q : ℝ→Cell} (m : w a=v z) (n : q a=u z)
    (W : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
      (reField (fun r=>quarticHessian g (φ r))) γ lam z w)
    (Q : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
      (reField (fun r=>quarticHessian g (φ r))) γ lam z q) (κ μ : ℝ) :
    let U:=H.seedChannels γ lam v;let V:=H.seedChannels γ lam u
    let U':=H.seedChannels γ lam (mirrorSeed v);let V':=H.seedChannels γ lam (mirrorSeed u)
    ((fixedMatrix U' V').det (conj z)=0 ↔ (fixedMatrix U V).det z=0) ∧
    ((mixedMatrix U' V' κ μ).det (conj z)=0 ↔ (mixedMatrix U V κ μ).det z=0) :=by
  obtain ⟨b,c⟩:=(H.actual_reflected_coefficients ra D F j m W).source_matrices (H.actual_reflected_coefficients ra D F k n Q) κ μ
  exact ⟨b.pole_iff,c.pole_iff⟩

#print axioms real_ensemble_response
#print axioms RealExterior.source_zeros_reflect
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
