import AdS4CFT3.ThermalHairPolarDynamicHighAngularJointPotential
import AdS4CFT3.ThermalHairPolarDynamicCoupledEnergyCriterion

/-!
# Uniform high-harmonic positivity on a compact physical radial annulus

Compactness and joint limits give a single angle threshold
for the entire annulus, rather than a pointwise threshold
depending on radius. This result concerns the compact
hyperbolic spherical harmonic eigenvalue. Endpoint control
is still necessary to extend the statement to the full
noncompact exterior.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
open Filter Set Complex
open scoped Topology

structure ContinuousBackground {X:Type*} [TopologicalSpace X] (B:X→Background):Prop where
  d : Continuous (fun r=>(B r).d)
  F : Continuous (fun r=>(B r).F)
  e : Continuous (fun r=>(B r).e)
  P : Continuous (fun r=>(B r).P)
  Q : Continuous (fun r=>(B r).Q)
  rho : Continuous (fun r=>(B r).rho)
  g : Continuous (fun r=>(B r).g)
  mass : Continuous (fun r=>(B r).mass)

theorem joint_from_continuous {X:Type*} [TopologicalSpace X] {B:X→Background}
    (C:ContinuousBackground B) (r:X):
    JointLimit (𝓝 (r,(0:ℝ))) (fun p:X×ℝ=>B p.1) (B r) Prod.snd:=by
  have f: Tendsto (Prod.fst:X×ℝ→X) (𝓝 (r,(0:ℝ))) (𝓝 r):=continuous_fst.tendsto _
  exact ⟨(C.d.tendsto r).comp f,(C.F.tendsto r).comp f,(C.e.tendsto r).comp f,
    (C.P.tendsto r).comp f,(C.Q.tendsto r).comp f,(C.rho.tendsto r).comp f,
    (C.g.tendsto r).comp f,(C.mass.tendsto r).comp f,continuous_snd.tendsto _⟩

theorem denominators_eventually_nonzero {ι:Type*} {f:Filter ι} {B:ι→Background}
    {B0:Background} {n:ι→ℝ} (J:JointLimit f B B0 n) (d:0<B0.d) (g:0<B0.g):
    ∀ᶠ t in f,0<ellBar (B t) (n t) ∧ 0<totalBar (B t) (n t) ∧
      0<detBar (B t) (n t):=by
  have e:0<ellBar B0 0:=by simpa [ellBar] using d
  have T:0<totalBar B0 0:=by simpa [totalBar,ellBar] using d
  have D:0<detBar B0 0:=by
    unfold detBar
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos d)) g) (by norm_num)) T
  exact ((joint_ell J).eventually (Ioi_mem_nhds e)).and
    (((joint_total J).eventually (Ioi_mem_nhds T)).and ((joint_det J d.ne').eventually (Ioi_mem_nhds D)))

def AngularPositive (B:Background) (n theta tau:ℝ):Prop:=
  0<ellBar B n ∧ 0<totalBar B n ∧ 0<detBar B n ∧
    0<gBar B n ∧ 0<gBar B n*sBar B n theta tau-(mBar B n theta)^2

theorem angular_positive_uniform {X:Type*} [TopologicalSpace X] [CompactSpace X]
    {B:X→Background} {theta tau:X→ℝ} (C:ContinuousBackground B)
    (T:Continuous theta) (D:Continuous tau)
    (d:∀r,0<(B r).d) (f:∀r,0<(B r).F) (g:∀r,0<(B r).g) (p:∀r,0<(B r).rho):
    ∃ eps:ℝ,0<eps ∧ ∀(r:X) (n:ℝ), |n|<eps→AngularPositive (B r) n (theta r) (tau r):=by
  let W:Set (X×ℝ):={v|AngularPositive (B v.1) v.2 (theta v.1) (tau v.1)}
  have H:W∈𝓝ˢ ((univ:Set X)×ˢ ({0}:Set ℝ)):=by
    apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨r,n⟩ hn
    have E:n=0:=hn.2
    subst n
    have J:=joint_from_continuous C r
    have A:=denominators_eventually_nonzero J (d r) (g r)
    have P:=joint_high_angular_positive J (d r) (f r) (g r) (p r)
      ((T.tendsto r).comp (continuous_fst.tendsto (r,(0:ℝ))))
      ((D.tendsto r).comp (continuous_fst.tendsto (r,(0:ℝ))))
    filter_upwards [A,P] with v h j
    exact ⟨h.1,h.2.1,h.2.2,j.1,j.2⟩
  rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton,nhdsSet_singleton,Filter.mem_prod_iff] at H
  obtain ⟨U,hU,V,hV,hs⟩:=H
  obtain ⟨eps,ep,inc⟩:=Metric.mem_nhds_iff.mp hV
  refine ⟨eps,ep,?_⟩
  intro r n hn
  have hr:r∈U:=mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hU r (mem_univ _))
  have hball:n∈Metric.ball 0 eps:=by simpa [Metric.mem_ball,Real.dist_eq] using hn
  have hvn:n∈V:=inc hball
  have pair:(r,n)∈U×ˢV:=⟨hr,hvn⟩
  exact hs pair

theorem positive_shifted_angular_matrix (B:Background) (n theta tau:ℝ)
    (nn:0<n) (d:0<B.d) (f:0<B.F) (g:0<B.g)
    (H:AngularPositive B n theta tau):
    0<deformedV11normalized (data B n) ∧
      0<deformedV11normalized (data B n)*robinV22scaleJet (data B n) theta tau-
        robinV12 (data B n) theta^2:=by
  have N:1+2*n≠0:=(show 0<1+2*n by positivity).ne'
  have G:=grav_potential_rescaling B n nn.ne' d.ne' f.ne' g.ne' N H.1.ne' H.2.1.ne'
  have M:=mixed_potential_rescaling B n theta nn.ne' d.ne' f.ne' g.ne' N H.1.ne' H.2.1.ne'
  have S:=scalar_potential_rescaling B n theta tau nn.ne' d.ne' f.ne' g.ne' N H.1.ne' H.2.1.ne' H.2.2.1.ne'
  have A:0<n*deformedV11normalized (data B n):=by rw [G];exact H.2.2.2.1
  have B':0<n^2*(deformedV11normalized (data B n)*robinV22scaleJet (data B n) theta tau-
      robinV12 (data B n) theta^2):=by
    have h:=H.2.2.2.2
    rw [←G,←M,←S] at h
    convert h using 1 <;> ring
  exact ⟨pos_of_mul_pos_right A nn.le,pos_of_mul_pos_right B' (sq_nonneg n)⟩

/-- Exact physical S-deformed block, not a scaled auxiliary matrix:
the positive diagonal rescaling by r leaves its determinant and
strict positivity unchanged. -/
theorem angular_physical_matrix_positive (B:Background) (n r theta tau:ℝ) (nn:0<n)
    (rp:0<r) (d:0<B.d) (f:0<B.F) (g:0<B.g) (rho:B.rho=(r⁻¹)^2)
    (H:AngularPositive B n theta tau):
    0<(robinReference (data B n) r theta tau).v11 ∧
      0<(robinReference (data B n) r theta tau).v11*(robinReference (data B n) r theta tau).v22-
      ((robinReference (data B n) r theta tau).v12)^2:=by
  obtain ⟨G,D⟩:=positive_shifted_angular_matrix B n theta tau nn d f g H
  obtain ⟨a,b,c⟩:=robin_reference_exact (data B n) r theta tau rp.ne' rho
  rw [a,b,c]
  refine ⟨div_pos G (sq_pos_of_pos rp),?_⟩
  convert D using 1
  field_simp [rp.ne'] <;> ring

theorem angular_physical_quadratic_strict (B:Background) (n r theta tau:ℝ) (nn:0<n)
    (rp:0<r) (d:0<B.d) (f:0<B.F) (g:0<B.g) (rho:B.rho=(r⁻¹)^2)
    (H:AngularPositive B n theta tau) (X Y:ℂ):
    let A:=robinReference (data B n) r theta tau
    0≤quadratic A.v11 A.v12 A.v22 X Y ∧
      (quadratic A.v11 A.v12 A.v22 X Y=0↔X=0∧Y=0):=by
  let A:=robinReference (data B n) r theta tau
  obtain ⟨a,b⟩:=angular_physical_matrix_positive B n r theta tau nn rp d f g rho H
  have p:0<A.v22-A.v12^2/A.v11:=by
    apply sub_pos.mpr
    apply (div_lt_iff₀ a).mpr
    nlinarith
  exact real_quadratic_strict a p X Y

#print axioms angular_positive_uniform
#print axioms angular_physical_quadratic_strict
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale.Angular
