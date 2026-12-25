import AdS4CFT3.ThermalHairPolarSpectralBrownYork
import AdS4CFT3.ThermalHairPolarAxisPencil

/-!
# Pole-free neighborhoods of every physically realized nonzero oscillatory frequency

A pointwise optical theorem alone gives neither a pole-free *neighborhood*
nor analytic frequency response. Here the source determinant is the
holomorphic determinant of the actual metric/BF columns, and all four
stress amplitudes and the conjugate scalar are analytic. The ordinary
two-control inverse then exists on an open disk crossing the physical
axis. The disk can depend on frequency and coupling and no uniform
half-plane gap or exclusion of all growing modes is claimed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

structure SpectralMatrix where
  m₀ : ℂ→ℂ
  m₁ : ℂ→ℂ
  j₀ : ℂ→ℂ
  j₁ : ℂ→ℂ

def SpectralMatrix.det (M : SpectralMatrix) (z : ℂ):=M.m₀ z*M.j₁ z-M.m₁ z*M.j₀ z
def SpectralMatrix.size (M : SpectralMatrix) (a b z : ℂ):=(a*M.j₁ z-M.m₁ z*b)/M.det z
def SpectralMatrix.matter (M : SpectralMatrix) (a b z : ℂ):=(M.m₀ z*b-a*M.j₀ z)/M.det z
def SpectralMatrix.tensor (M : SpectralMatrix) (U V : ℂ→Cell) (a b z : ℂ):=M.size a b z • U z+M.matter a b z • V z

def mixedMatrix (U V : BoundaryChannels) (κ : ℂ) (μ : ℝ) : SpectralMatrix:=⟨U.m,V.m,U.source κ μ,V.source κ μ⟩
def fixedMatrix (U V : BoundaryChannels) : SpectralMatrix:=⟨U.m,V.m,U.alpha,V.alpha⟩
def realizedSources (U V : BoundaryChannels) (μ : ℝ) (z : ℂ) : Sources:=⟨U.m z,V.m z,U.alpha z,V.alpha z,U.betaAt μ z,V.betaAt μ z⟩

structure SpectralMatrix.IsAnalyticAt (M : SpectralMatrix) (z₀ : ℂ) : Prop where
  metric₀ : AnalyticAt ℂ M.m₀ z₀
  metric₁ : AnalyticAt ℂ M.m₁ z₀
  drive₀ : AnalyticAt ℂ M.j₀ z₀
  drive₁ : AnalyticAt ℂ M.j₁ z₀

theorem SpectralMatrix.det_analytic {M : SpectralMatrix} {z : ℂ} (A : M.IsAnalyticAt z) : AnalyticAt ℂ M.det z:=
  (A.metric₀.mul A.drive₁).sub (A.metric₁.mul A.drive₀)

theorem SpectralMatrix.solve_sources (M : SpectralMatrix) {z : ℂ} (n : M.det z≠0) (a b : ℂ) :
    ∃! u : ℂ × ℂ, M.m₀ z*u.1+M.m₁ z*u.2=a ∧ M.j₀ z*u.1+M.j₁ z*u.2=b := by
  refine ⟨⟨M.size a b z,M.matter a b z⟩,?_,?_⟩
  · constructor <;> dsimp [SpectralMatrix.size,SpectralMatrix.matter] <;> field_simp [n] <;> unfold SpectralMatrix.det <;> ring
  · rintro ⟨u,v⟩ ⟨h,j⟩;apply Prod.ext
    · change u=(a*M.j₁ z-M.m₁ z*b)/M.det z;apply (eq_div_iff n).mpr
      dsimp only at h j;rw [←h,←j];unfold SpectralMatrix.det;ring
    · change v=(M.m₀ z*b-a*M.j₀ z)/M.det z;apply (eq_div_iff n).mpr
      dsimp only at h j;rw [←h,←j];unfold SpectralMatrix.det;ring

theorem SpectralMatrix.open_inverse {M : SpectralMatrix} {z₀ : ℂ} (Q : M.IsAnalyticAt z₀) (n : M.det z₀≠0)
    {U V : ℂ→Cell} (A : AnalyticAt ℂ U z₀) (B : AnalyticAt ℂ V z₀) :
    ∃ε : ℝ,0<ε ∧ ∀z∈Metric.ball z₀ ε,M.det z≠0 ∧ ∀a b : ℂ,
      AnalyticAt ℂ (M.tensor U V a b) z ∧
      ∃! u : ℂ × ℂ, M.m₀ z*u.1+M.m₁ z*u.2=a ∧ M.j₀ z*u.1+M.j₁ z*u.2=b := by
  have d:=SpectralMatrix.det_analytic Q
  have e:∀ᶠ z in 𝓝 z₀,M.det z≠0:=d.continuousAt.eventually_ne n
  obtain ⟨ε,p,Z⟩:=Metric.mem_nhds_iff.mp (((e.and A.eventually_analyticAt).and B.eventually_analyticAt).and
    (((Q.metric₀.eventually_analyticAt.and Q.metric₁.eventually_analyticAt).and Q.drive₀.eventually_analyticAt).and Q.drive₁.eventually_analyticAt))
  refine ⟨ε,p,?_⟩;intro z j;obtain ⟨⟨⟨nz,ua⟩,va⟩,⟨⟨⟨am,bm⟩,ac⟩,bc⟩⟩:=Z j
  refine ⟨nz,?_⟩;intro a b
  have ds:AnalyticAt ℂ M.det z:=(am.mul bc).sub (bm.mul ac)
  have k:AnalyticAt ℂ (M.size a b) z:=((analyticAt_const.mul bc).sub (bm.mul analyticAt_const)).div ds nz
  have l:AnalyticAt ℂ (M.matter a b) z:=((am.mul analyticAt_const).sub (analyticAt_const.mul ac)).div ds nz
  exact ⟨(k.smul ua).add (l.smul va),M.solve_sources nz a b⟩

theorem real_axis_response_disk {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p pot mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p pot log weight) (gp : 0<γ) (lp : 0<lam) {z₀ : ℂ}
    (iz : z₀.re=0) (nz : z₀≠0) {U V : BoundaryChannels} (Hu : U.IsAnalyticAt z₀) (Hv : V.IsAnalyticAt z₀)
    (μ κ : ℝ) (A B : ℂ) (M : Realized R γ lam d s Z p pot mass log weight τ z₀ (realizedSources U V μ z₀)) :
    let P:=mixedMatrix U V κ μ;let D:=fixedMatrix U V
    ∃ε : ℝ,0<ε ∧ ∀z∈Metric.ball z₀ ε,P.det z≠0 ∧ D.det z≠0 ∧ ∀a b : ℂ,
      AnalyticAt ℂ (P.tensor (U.mixFields γ lam A B κ μ) (V.mixFields γ lam A B κ μ) a b) z ∧
      AnalyticAt ℂ (D.tensor (U.dirFields γ lam A B μ) (V.dirFields γ lam A B μ) a b) z := by
  have h:=BoundaryChannels.all_stress_analytic Hu γ lam A B κ μ;have j:=BoundaryChannels.all_stress_analytic Hv γ lam A B κ μ
  let P:=mixedMatrix U V κ μ;let D:=fixedMatrix U V
  have p:P.IsAnalyticAt z₀:=⟨Hu.m,Hv.m,h.2.2,j.2.2⟩
  have f:D.IsAnalyticAt z₀:=⟨Hu.m,Hv.m,Hu.alpha,Hv.alpha⟩
  obtain ⟨u,up,ur⟩:=SpectralMatrix.open_inverse p (M.all_real_Robin_det G gp lp iz nz κ) h.2.1 j.2.1
  obtain ⟨v,vp,vr⟩:=SpectralMatrix.open_inverse f (M.Dirichlet_det G gp lp iz nz) h.1 j.1
  refine ⟨min u v,lt_min up vp,?_⟩;intro z e
  have e':=Metric.mem_ball.mp e
  obtain ⟨pn,pp⟩:=ur z (Metric.mem_ball.mpr (e'.trans_le (min_le_left ..)))
  obtain ⟨dn,dp⟩:=vr z (Metric.mem_ball.mpr (e'.trans_le (min_le_right ..)))
  exact ⟨pn,dn,fun a b=>⟨(pp a b).1,(dp a b).1⟩⟩

#print axioms SpectralMatrix.open_inverse
#print axioms real_axis_response_disk
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
