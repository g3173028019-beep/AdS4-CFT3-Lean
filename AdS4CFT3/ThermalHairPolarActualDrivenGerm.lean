import AdS4CFT3.ThermalHairPolarSpectralTwoEinsteinColumns

/-!
# When the analytic inverse is the response of actual incoming waves

Analytic extension of two Cauchy vectors from a single center does not
by itself ensure they are still incoming at other frequencies. Keep
this distinction explicit: if the two analytic seeds match incoming
Einstein solutions throughout a neighborhood, each nonsingular
frequency in it realizes the inverse matrix for every prescribed drive.
This works with the physical BF finite-part shift and Legendre contact,
not only for the metric and scalar source rows.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

def BoundaryChannels.superpose (U V : BoundaryChannels) (c v : ℂ) : BoundaryChannels :=
  ⟨fun z=>c*U.m z+v*V.m z,fun z=>c*U.h z+v*V.h z,fun z=>c*U.j z+v*V.j z,
   fun z=>c*U.alpha z+v*V.alpha z,fun z=>c*U.beta z+v*V.beta z⟩

theorem BoundaryChannels.linear_outputs (U V : BoundaryChannels) (c v γ lam A B κ : ℂ) (μ : ℝ) (z : ℂ) :
    let K:=U.superpose V c v
    K.betaAt μ z=c*U.betaAt μ z+v*V.betaAt μ z ∧
    K.source κ μ z=c*U.source κ μ z+v*V.source κ μ z ∧
    K.dirFields γ lam A B μ z=c • U.dirFields γ lam A B μ z+v • V.dirFields γ lam A B μ z ∧
    K.mixFields γ lam A B κ μ z=c • U.mixFields γ lam A B κ μ z+v • V.mixFields γ lam A B κ μ z :=by
  have q:(U.superpose V c v).betaAt μ z=c*U.betaAt μ z+v*V.betaAt μ z:=by dsimp [superpose,betaAt];ring
  have m:(U.superpose V c v).source κ μ z=c*U.source κ μ z+v*V.source κ μ z:=by dsimp [source,betaAt,superpose];ring
  refine ⟨q,m,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    dsimp [superpose,dirFields,mixFields,BoundContact,betaAt,sigma,current,scalarDensity,dirichletPressure,metricPressure,pack] <;> ring

def AtFrequency (R g γ lam μ : ℝ) (d s Z φ p τ : ℝ→ℝ) (z : ℂ) (K : BoundaryChannels) :=
  ∃w : ℝ→Cell,∃a : ℝ→Advanced,∃t : Advanced,
    TracedMode R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (fun r=>exp (z*(τ r:ℂ))) z
      (K.m z) (K.h z) (K.j z) (K.alpha z) (K.betaAt μ z) w a t

theorem actual_superposition {R g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ} {z : ℂ} {U V : BoundaryChannels}
    (S : AtFrequency R g γ lam μ d s Z φ p τ z U) (T : AtFrequency R g γ lam μ d s Z φ p τ z V) (c v : ℂ) :
    AtFrequency R g γ lam μ d s Z φ p τ z (U.superpose V c v) :=by
  obtain ⟨w,a,t,X⟩:=S;obtain ⟨y,b,p',Y⟩:=T
  have k:=X.combine Y c v
  refine ⟨Flux.combine c v w y,fun r=>advCombo c v (a r) (b r),advCombo c v t p',?_⟩
  rw [(U.linear_outputs V c v γ lam 0 0 0 μ z).1]
  exact k

theorem SpectralMatrix.explicit_solve (P : SpectralMatrix) {z : ℂ} (nz : P.det z≠0) (m j : ℂ) :
    P.size m j z*P.m₀ z+P.matter m j z*P.m₁ z=m ∧
    P.size m j z*P.j₀ z+P.matter m j z*P.j₁ z=j :=by
  constructor <;> dsimp only [size,matter] <;> field_simp [nz] <;> dsimp [det] <;> ring

theorem realizes_both_ensembles {R g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ} {z : ℂ} {U V : BoundaryChannels}
    (S : AtFrequency R g γ lam μ d s Z φ p τ z U) (T : AtFrequency R g γ lam μ d s Z φ p τ z V)
    (A B κ m j : ℂ) :
    let D:=fixedMatrix U V;let P:=mixedMatrix U V κ μ
    (D.det z≠0 → ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧ K.m z=m ∧ K.alpha z=j ∧
      K.dirFields γ lam A B μ z=D.tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) m j z) ∧
    (P.det z≠0 → ∃K : BoundaryChannels,AtFrequency R g γ lam μ d s Z φ p τ z K ∧ K.m z=m ∧ K.source κ μ z=j ∧
      K.mixFields γ lam A B κ μ z=P.tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) m j z) :=by
  let D:=fixedMatrix U V;let P:=mixedMatrix U V κ μ
  constructor
  · intro dn
    let c:=D.size m j z;let b:=D.matter m j z
    have E:=D.explicit_solve dn m j
    exact ⟨U.superpose V c b,actual_superposition S T c b,E.1,E.2,(U.linear_outputs V c b γ lam A B κ μ z).2.2.1⟩
  · intro pn
    let c:=P.size m j z;let b:=P.matter m j z
    have E:=P.explicit_solve pn m j
    have o:=U.linear_outputs V c b γ lam A B κ μ z
    exact ⟨U.superpose V c b,actual_superposition S T c b,E.1,o.2.1.trans E.2,o.2.2.2⟩

def IncomingPairAt (R a g γ lam : ℝ) (d s Z φ p τ : ℝ→ℝ) (v u : ℂ→Cell) (z : ℂ) : Prop :=
  ∃S : CenterColumn R a g γ lam d s Z φ p τ v z,∃T : CenterColumn R a g γ lam d s Z φ p τ u z,
    S.tip.size=1 ∧ S.tip.matter=0 ∧ T.tip.size=0 ∧ T.tip.matter=1

theorem physical_columns_in_germ {R a g γ lam μ : ℝ} {d s Z φ p τ : ℝ→ℝ}
    (H : RealExterior a d s Z φ p g) (ra : R<a) (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    (mp : 0<μ) {v u : ℂ→Cell} {z₀ : ℂ} (j : AnalyticAt ℂ v z₀) (k : AnalyticAt ℂ u z₀)
    (incoming : ∀ᶠ z in 𝓝 z₀,IncomingPairAt R a g γ lam d s Z φ p τ v u z) :
    ∀ᶠ z in 𝓝 z₀,AtFrequency R g γ lam μ d s Z φ p τ z (H.seedChannels γ lam v) ∧
      AtFrequency R g γ lam μ d s Z φ p τ z (H.seedChannels γ lam u) :=by
  filter_upwards [incoming,j.eventually_analyticAt,k.eventually_analyticAt] with z I j₀ k₀
  obtain ⟨S,T,-,-,-,-⟩:=I
  exact ⟨⟨_,_,_,H.traced_at_center ra D F j₀ S.matching S.field S.ingoing mp⟩,
    ⟨_,_,_,H.traced_at_center ra D F k₀ T.matching T.field T.ingoing mp⟩⟩

#print axioms realizes_both_ensembles
#print axioms physical_columns_in_germ
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
