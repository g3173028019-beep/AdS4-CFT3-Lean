import AdS4CFT3.ThermalHairPolarBoundarySuperposition

/-!
# A boundary Dirichlet pencil built from the genuine two physical waves

At fixed frequency the compact-harmonic metric source and scalar BF source
are the two rows of a concrete two-by-two map on incoming amplitudes.
This file identifies the determinant obstruction and scalar response for
its realized incoming plane. It does not assume the determinant is never
zero, nor that all broader definitions of ingoing regularity coincide.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton Ingoing Filter Set
open scoped Topology

structure SourceMatrix where
  metricFromSize : ℂ
  metricFromScalar : ℂ
  bfFromSize : ℂ
  bfFromScalar : ℂ

def SourceMatrix.metric (P : SourceMatrix) (c v : ℂ) := c*P.metricFromSize+v*P.metricFromScalar
def SourceMatrix.scalar (P : SourceMatrix) (c v : ℂ) := c*P.bfFromSize+v*P.bfFromScalar
def SourceMatrix.det (P : SourceMatrix) := P.metricFromSize*P.bfFromScalar-P.metricFromScalar*P.bfFromSize

def SourceMatrix.sizeAt (P : SourceMatrix) (m a : ℂ) := (m*P.bfFromScalar-a*P.metricFromScalar)/P.det
def SourceMatrix.matterAt (P : SourceMatrix) (m a : ℂ) := (a*P.metricFromSize-m*P.bfFromSize)/P.det

theorem SourceMatrix.dirichlet_iff (P : SourceMatrix) (n : P.det≠0) (m a c v : ℂ) :
    (P.metric c v=m ∧ P.scalar c v=a) ↔ c=P.sizeAt m a ∧ v=P.matterAt m a := by
  unfold metric scalar sizeAt matterAt
  rw [eq_div_iff n,eq_div_iff n];constructor
  · rintro ⟨h,k⟩;constructor <;> unfold det
    · linear_combination P.bfFromScalar*h-P.metricFromScalar*k
    · linear_combination P.metricFromSize*k-P.bfFromSize*h
  · rintro ⟨h,k⟩;constructor
    · apply sub_eq_zero.mp;apply (mul_eq_zero.mp ?_).resolve_right n
      linear_combination (norm:=unfold det <;> ring) P.metricFromSize*h+P.metricFromScalar*k
    · apply sub_eq_zero.mp;apply (mul_eq_zero.mp ?_).resolve_right n
      linear_combination (norm:=unfold det <;> ring) P.bfFromSize*h+P.bfFromScalar*k

theorem SourceMatrix.sourceless_iff (P : SourceMatrix) :
    (∃ c v : ℂ,(c≠0 ∨ v≠0) ∧ P.metric c v=0 ∧ P.scalar c v=0) ↔ P.det=0 := by
  constructor
  · rintro ⟨c,v,n,m,a⟩;by_contra d
    obtain ⟨h,k⟩:=(P.dirichlet_iff d 0 0 c v).mp ⟨m,a⟩
    simp [sizeAt,matterAt] at h k
    exact n.elim (fun cn=>cn h) (fun vn=>vn k)
  · intro d
    by_cases zero:P.metricFromSize=0 ∧ P.metricFromScalar=0
    · obtain ⟨h,k⟩:=zero
      by_cases s:P.bfFromSize=0 ∧ P.bfFromScalar=0
      · exact ⟨1,0,Or.inl one_ne_zero,by simp [metric,h,k],by simp [scalar,s.1,s.2]⟩
      · refine ⟨P.bfFromScalar,-P.bfFromSize,?_,by simp [metric,h,k],by unfold scalar;ring⟩
        by_contra! N;exact s ⟨neg_eq_zero.mp N.2,N.1⟩
    · refine ⟨P.metricFromScalar,-P.metricFromSize,?_,by unfold metric;ring,?_⟩
      · by_contra! N;exact zero ⟨neg_eq_zero.mp N.2,N.1⟩
      · unfold scalar det at *;linear_combination -d

structure RealizedPlane (g γ R lam : ℝ) (D S φ τ : ℝ→ℝ) (z : ℂ) (u v : ℝ→Vec)
    (P : SourceMatrix) (b₀ b₁ : ℂ) : Prop where
  sizeSeed : GlobalSeed g γ R lam D S φ τ z 1 0 u
  scalarSeed : GlobalSeed g γ R lam D S φ τ z 0 1 v
  independent : ∀r,R<r → ∀ a b : ℂ,superpose a b u v r=0 → a=0 ∧ b=0
  trace : ∀ c a : ℂ,BoundaryData 1 (superpose c a u v) (P.metric c a) (P.scalar c a) (c*b₀+a*b₁)
  incoming : ∀ c a : ℂ,
    Tendsto (fun r=>projectActual S τ z (superpose c a u v) r 0) (𝓝[>]R) (𝓝 c) ∧
    Tendsto (fun r=>projectActual S τ z (superpose c a u v) r 1) (𝓝[>]R) (𝓝 a)
  physical : ∀ c a : ℂ,let w:=superpose c a u v
    SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3)

theorem RealizedPlane.realize_sources {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (Q : RealizedPlane g γ R lam D S φ τ z u v P b₀ b₁) (d : P.det≠0) (m a : ℂ) :
    let c:=P.sizeAt m a;let s:=P.matterAt m a
    let w:=superpose c s u v
    BoundaryData 1 w m a (c*b₀+s*b₁) ∧
      SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) := by
  dsimp only
  have J := Q.trace (P.sizeAt m a) (P.matterAt m a)
  obtain ⟨h,k⟩:=(P.dirichlet_iff d m a (P.sizeAt m a) (P.matterAt m a)).mpr ⟨rfl,rfl⟩
  rw [h,k] at J
  exact ⟨J,Q.physical (P.sizeAt m a) (P.matterAt m a)⟩

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Set Filter Polar Polar.Hamilton Polar.Ingoing Polar.UV
open scoped Topology

theorem actual_ordered_longitudinal_Dirichlet_pencil (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F;let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
    ∃ (u v : ℝ→Vec) (P : SourceMatrix) (b₀ b₁ : ℂ),RealizedPlane g γ R lam D S Φ τ z u v P b₀ b₁ := by
  filter_upwards [actual_ordered_two_ingoing_polarizations g γ,actual_ordered_longitudinal_boundary g γ,
    actual_ordered_polar_background g γ,actual_ordered_positive_redshift g γ,qThermal_path g γ] with hair T F A Z path
  dsimp only;intro lam z p h
  obtain ⟨u,v,U,V,I⟩:=T lam z p h
  obtain ⟨m,s,b,bu⟩:=F lam z u U.radial;obtain ⟨n,t,a,bv⟩:=F lam z v V.radial
  have one:=bu 1 zero_lt_one;have two:=bv 1 zero_lt_one
  simp only [Real.log_one,Complex.ofReal_zero,zero_mul,add_zero] at one two
  let L:SourceMatrix:=⟨m,n,s,t⟩
  have D:∀ᶠ r in atTop,DifferentiableAt ℝ (fun x=>u x 3) r ∧ DifferentiableAt ℝ (fun x=>v x 3) r:=by
    filter_upwards [eventually_gt_atTop (qTR g γ hair)] with r e
    exact ⟨(hasDerivAt_pi.mp (U.radial r e) 3).differentiableAt,(hasDerivAt_pi.mp (V.radial r e) 3).differentiableAt⟩
  refine ⟨u,v,L,b,a,U,V,I,fun c f=>one.superposition two D c f,?_,?_⟩
  · intro c f;simpa only [mul_one,mul_zero,add_zero,zero_add] using combined_horizon U V c f
  · exact fun c f=>combined_full A (fun r e=>(Z r e).2) (fun r e=>path.2.self_of_nhds.scalar r e)
      (fun r e=>path.2.self_of_nhds.scalar₂ r e) U V c f

#print axioms actual_ordered_longitudinal_Dirichlet_pencil
end AdS4CFT3.Scalar.Thermal
