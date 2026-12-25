import AdS4CFT3.ThermalHairPolarDirichletPencil

/-!
# Zeros of the realized Dirichlet determinant are actual source-free modes

This is an equivalence on the two independently constructed incoming
polarizations, with the state tested for nonzero value at any chosen
finite exterior radius. The vanishing physical sources are expressed by
their actual metric limit and scalar BF trace, not by a formal system of
two equations imposed by hand. No absence of zeros or pole multiplicity
is claimed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Ingoing Real
open scoped Topology

theorem StrongBF.normal_value {μ : ℝ} (m : 0<μ) {v : ℝ→ℂ} {A B : ℂ} (H : StrongBF μ v A B) :
    Tendsto (physicalNormal v) atTop (𝓝 A) := by
  have lg:=qBFLog_toTop m
  have inv:=((Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp lg))
  have L:=((H.slope.mul inv).add_const A)
  apply (show Tendsto (fun r : ℝ=>((qCutScaleLog μ r:ℂ)*(physicalNormal v r-A))*
        ((qCutScaleLog μ r)⁻¹:ℝ)+A) atTop (𝓝 A) by simpa only [Function.comp_def,Complex.ofReal_inv,zero_mul,zero_add] using L).congr'
  filter_upwards [lg.eventually (eventually_ne_atTop 0)] with r n
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr n] <;> ring

theorem StrongBF.unique {μ : ℝ} (m : 0<μ) {v : ℝ→ℂ} {A B A' B' : ℂ}
    (H : StrongBF μ v A B) (G : StrongBF μ v A' B') : A=A' ∧ B=B' := by
  have t:=tendsto_nhds_unique (H.normal_value m) (G.normal_value m);subst A'
  exact ⟨rfl,tendsto_nhds_unique H.response G.response⟩

theorem BoundaryData.unique {μ : ℝ} (m : 0<μ) {w : ℝ→Vec} {X A B Y C D : ℂ}
    (U : BoundaryData μ w X A B) (V : BoundaryData μ w Y C D) : X=Y ∧ A=C ∧ B=D :=
  ⟨tendsto_nhds_unique U.angular V.angular,U.scalar.unique m V.scalar⟩

theorem RealizedPlane.nonzero_sourceless_iff {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (M : RealizedPlane g γ R lam D S φ τ z u v P b₀ b₁) {r : ℝ} (e : R<r) :
    P.det=0 ↔ ∃ c s β : ℂ,superpose c s u v r≠0 ∧ BoundaryData 1 (superpose c s u v) 0 0 β := by
  constructor
  · intro h;obtain ⟨c,s,n,X,Y⟩:=P.sourceless_iff.mpr h
    refine ⟨c,s,c*b₀+s*b₁,?_,?_⟩
    · intro eq;obtain ⟨p,q⟩:=M.independent r e c s eq
      exact n.elim (fun hn=>hn p) (fun hn=>hn q)
    · simpa only [X,Y] using M.trace c s
  · rintro ⟨c,s,β,not0,B⟩
    obtain ⟨p,q,_⟩:=(M.trace c s).unique zero_lt_one B
    apply P.sourceless_iff.mp
    refine ⟨c,s,?_,p,q⟩
    by_contra! h
    exact not0 (by simp [superpose,h.1,h.2])

theorem RealizedPlane.no_spurious_dependence {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z b₀ b₁ : ℂ} {u v : ℝ→Vec} {P : SourceMatrix}
    (M : RealizedPlane g γ R lam D S φ τ z u v P b₀ b₁) (n : P.det≠0) {c s m α β : ℂ}
    (B : BoundaryData 1 (superpose c s u v) m α β) :
    c=P.sizeAt m α ∧ s=P.matterAt m α ∧ β=P.sizeAt m α*b₀+P.matterAt m α*b₁ := by
  obtain ⟨x,y,b⟩:=(M.trace c s).unique zero_lt_one B
  obtain ⟨h,k⟩:=(P.dirichlet_iff n m α c s).mp ⟨x,y⟩
  exact ⟨h,k,by rw [←h,←k];exact b.symm⟩

#print axioms RealizedPlane.nonzero_sourceless_iff
#print axioms RealizedPlane.no_spurious_dependence
end AdS4CFT3.Scalar.Thermal.Polar.UV
