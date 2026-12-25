import AdS4CFT3.ThermalHairPolarOrderedStressResponse

/-!
# Two actual longitudinal readouts on the ingoing Dirichlet plane

Choose the boundary conformal-size and BF scalar sources. On the realized
two-input incoming plane, one obtains both (1) the finite trace-free
angular stress coefficient in the outward K convention and (2) the scalar
finite part. These are a pair of observations, not a claim that the
trace-free stress is variationally conjugate to the conformal-size source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Ingoing Real
open scoped Topology

structure ObservedPlane (g γ R lam : ℝ) (D S φ τ : ℝ→ℝ) (z : ℂ) (u v : ℝ→Vec)
    (P : SourceMatrix) (h₀ h₁ b₀ b₁ : ℂ) : Prop where
  dirichlet : RealizedPlane g γ R lam D S φ τ z u v P b₀ b₁
  observation : ∀ c s : ℂ,CutoffResponse R lam D S φ z (superpose c s u v)
    (P.metric c s) (c*h₀+s*h₁) (P.scalar c s) (c*b₀+s*b₁)

theorem first_normal_linear {u v : ℝ→Vec} {z m n h k : ℂ}
    (U : MetricNormals u z m h) (V : MetricNormals v z n k) (c s : ℂ) :
    Tendsto (fun r : ℝ=>(r:ℂ)*superpose c s u v r 0) atTop (𝓝 (c*h+s*k)) := by
  apply ((U.time.const_mul c).add (V.time.const_mul s)).congr'
  filter_upwards with r;change c*((r:ℂ)*u r 0)+s*((r:ℂ)*v r 0)=(r:ℂ)*(c*u r 0+s*v r 0);ring

theorem observe_dirichlet_plane {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (A : RealizedPlane g γ R lam D S φ τ z u v P b₀ b₁)
    (Q : ∀ w : ℝ→Vec,(∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) →
      ∃ m h α β : ℂ,CutoffResponse R lam D S φ z w m h α β) :
    ∃ h₀ h₁ : ℂ,ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁ := by
  obtain ⟨m,h₀,α,β,U⟩:=Q u A.sizeSeed.radial
  obtain ⟨n,h₁,a,b,V⟩:=Q v A.scalarSeed.radial
  refine ⟨h₀,h₁,A,?_⟩
  intro c s
  obtain ⟨q,h,α',β',B⟩:=Q (superpose c s u v) (fun r e=>combined_ode A.sizeSeed A.scalarSeed c s e)
  have T:=B.initialBF 1 zero_lt_one
  simp only [Real.log_one,Complex.ofReal_zero,zero_mul,add_zero] at T
  obtain ⟨m₀,a₀,b'⟩:=T.unique zero_lt_one (A.trace c s)
  have y:=tendsto_nhds_unique B.metrics.time (first_normal_linear U.metrics V.metrics c s)
  simpa only [m₀,a₀,b',y] using B

/-- Exact kernel B P⁻¹ for the two chosen observations. The numerator
is written before division so a zero determinant is never concealed by
totalized field division. -/
def sourceReadout (P : SourceMatrix) (x y m α : ℂ) :=
  ((m*P.bfFromScalar-α*P.metricFromScalar)*x+(α*P.metricFromSize-m*P.bfFromSize)*y)/P.det

theorem readout_numerator (P : SourceMatrix) (x y m a : ℂ) :
    P.sizeAt m a*x+P.matterAt m a*y=sourceReadout P x y m a := by
  dsimp [SourceMatrix.sizeAt,SourceMatrix.matterAt,sourceReadout];ring

theorem ObservedPlane.response {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ}
    {u v : ℝ→Vec} {P : SourceMatrix} (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁)
    (d : P.det≠0) (m α : ℂ) :
    let w:=superpose (P.sizeAt m α) (P.matterAt m α) u v
    CutoffResponse R lam D S φ z w m (sourceReadout P h₀ h₁ m α) α (sourceReadout P b₀ b₁ m α) ∧
    SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) := by
  dsimp only
  have O:=M.observation (P.sizeAt m α) (P.matterAt m α)
  obtain ⟨e,f⟩:=(P.dirichlet_iff d m α (P.sizeAt m α) (P.matterAt m α)).mpr ⟨rfl,rfl⟩
  rw [e,f,readout_numerator,readout_numerator] at O
  exact ⟨O,M.dirichlet.physical _ _⟩

theorem ObservedPlane.sourceless {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ b₀ b₁ : ℂ}
    {u v : ℝ→Vec} {P : SourceMatrix} (M : ObservedPlane g γ R lam D S φ τ z u v P h₀ h₁ b₀ b₁) {r : ℝ} (e : R<r) :
    P.det=0 ↔ ∃ c s h β : ℂ,superpose c s u v r≠0 ∧ CutoffResponse R lam D S φ z (superpose c s u v) 0 h 0 β := by
  constructor
  · intro d;obtain ⟨c,s,β,n,B⟩:=(M.dirichlet.nonzero_sourceless_iff e).mp d
    obtain ⟨p,q,_⟩:=(M.dirichlet.trace c s).unique zero_lt_one B
    exact ⟨c,s,_,_,n,by simpa only [p,q] using M.observation c s⟩
  · rintro ⟨c,s,h,β,n,B⟩
    apply (M.dirichlet.nonzero_sourceless_iff e).mpr
    exact ⟨c,s,_,n,B.initialBF 1 zero_lt_one⟩

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar Polar.Hamilton Polar.Ingoing Polar.UV
open scoped Topology

theorem actual_ordered_polar_observable_plane (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
    ∃ (u v : ℝ→Vec) (P : SourceMatrix) (h₀ h₁ b₀ b₁ : ℂ),ObservedPlane g γ R lam D S Φ τ z u v P h₀ h₁ b₀ b₁ := by
  filter_upwards [actual_ordered_longitudinal_Dirichlet_pencil g γ,actual_ordered_polar_cutoff_response g γ] with a P O
  dsimp only;intro lam z p hz
  obtain ⟨u,v,M,b₀,b₁,B⟩:=P lam z p hz
  obtain ⟨h₀,h₁,Q⟩:=observe_dirichlet_plane B (O lam z)
  exact ⟨u,v,M,h₀,h₁,b₀,b₁,Q⟩

#print axioms actual_ordered_polar_observable_plane
#print axioms ObservedPlane.response
end AdS4CFT3.Scalar.Thermal
