import AdS4CFT3.GramPositivity
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Concrete square-summable radial/angular packets
The boundary norm comes from the independently constructed Shapovalov
form. The bulk ambient space is ordinary ℓ² of the actual angular L²
space, not an inner product defined by pulling back the boundary norm. -/
namespace AdS4CFT3.HilbertPackets
open MvPolynomial CartesianHarmonics BoundaryFischer BallEquation GramPositivity
open JacobiNorm FullGram RadialNormDictionary SphereHilbertCasimir MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal
noncomputable section

abbrev Dimension := {x : ℝ // 1/2<x}
def Boundary (d : Dimension) := CPoly
instance (d : Dimension) : AddCommGroup (Boundary d) := inferInstanceAs (AddCommGroup CPoly)
instance (d : Dimension) : Module ℂ (Boundary d) := inferInstanceAs (Module ℂ CPoly)

def core0 (d : Dimension) : InnerProductSpace.Core ℂ CPoly where
  inner p q := CanonicalShapovalov.B (by linarith [d.property] : 0<d.val) p q
  conj_inner_symm p q := CanonicalShapovalov.herm _ q p
  re_inner_nonneg p := by
    by_cases h : p=0
    · subst p;simp only [map_zero,LinearMap.zero_apply];rfl
    · exact (strict d.property p h).le
  add_left p q r := by simp only [map_add,LinearMap.add_apply]
  smul_left p q c := by rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
  definite p h := by
    by_contra hn
    have hh:=strict d.property p hn
    rw [h] at hh;exact (lt_irrefl 0 hh)

def core (d : Dimension) : InnerProductSpace.Core ℂ (Boundary d) := core0 d

instance (d : Dimension) : NormedAddCommGroup (Boundary d) := (core d).toNormedAddCommGroup
instance (d : Dimension) : InnerProductSpace ℂ (Boundary d) := by
  letI : InnerProductSpace.Core ℂ (Boundary d) := core d
  exact InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (Boundary d))

theorem boundary_norm (d : Dimension) (p : Boundary d) :
    ‖p‖^2=(CanonicalShapovalov.B (by linarith [d.property] : 0<d.val) p p).re :=
  InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ) p

abbrev AngularL2 := Lp ℂ 2 (angular (Fin 3))
abbrev Ambient := lp (fun _ : Key => AngularL2) 2

def vacuumWeight (Δ : ℝ) := kg Δ 0 0*angularNorm 1
theorem vac_pos {Δ : ℝ} (hΔ : 1/2<Δ) : 0<vacuumWeight Δ :=
  mul_pos (kg_pos hΔ _ _) (angular_positive (isHomogeneous_one (Fin 3) ℂ) one_ne_zero)

def scale (Δ : ℝ) (k : Key) := Real.sqrt (kg Δ k.1 k.2/vacuumWeight Δ)
theorem scale_pos {Δ : ℝ} (hΔ : 1/2<Δ) (k : Key) : 0<scale Δ k :=
  Real.sqrt_pos_of_pos (div_pos (kg_pos hΔ _ _) (vac_pos hΔ))

def pack (Δ : ℝ) : Coef →ₗ[ℂ] Ambient :=
  Finsupp.lsum ℂ fun k : Key => (lp.lsingle 2 k).comp ((scale Δ k:ℂ) • (vector (ι:=Fin 3)))

theorem pack_single (Δ : ℝ) (k : Key) (p : CPoly) :
    pack Δ (Finsupp.single k p)=lp.single 2 k ((scale Δ k:ℂ) • vector p) := by
  rw [pack,Finsupp.lsum_single];rfl

theorem pack_formula (Δ : ℝ) (f : Coef) :
    pack Δ f=∑ j∈f.support,lp.single 2 j ((scale Δ j:ℂ) • vector (f j)) := rfl

theorem pack_apply (Δ : ℝ) (f : Coef) (k : Key) :
    pack Δ f k=(scale Δ k:ℂ)•vector (f k) := by
  rw [pack_formula]
  change ((↑(∑ j∈f.support,lp.single 2 j ((scale Δ j:ℂ) • vector (f j)):Ambient)) : Key→AngularL2) k=_
  rw [FunLike.coe_sum,Finset.sum_apply,Finset.sum_eq_single k]
  · exact lp.single_apply_self _ _ _
  · intro j hj hne;exact lp.single_apply_ne _ _ _ hne.symm
  · intro hk
    rw [lp.single_apply_self,Finsupp.notMem_support_iff.mp hk,map_zero,smul_zero]

theorem pack_norm (d : Dimension) (f : Coef) :
    ‖pack d.val f‖^2=(∑ k∈f.support,kg d.val k.1 k.2*angularNorm (f k))/vacuumWeight d.val := by
  have hh := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (pack d.val f)
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two] at hh
  rw [hh,tsum_eq_sum (s:=f.support) (fun k hk=>by rw [pack_apply,Finsupp.notMem_support_iff.mp hk,map_zero,smul_zero,_root_.norm_zero];norm_num),
    Finset.sum_div]
  apply Finset.sum_congr rfl;intro k hk
  rw [pack_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos d.property k),
    mul_pow,scale,Real.sq_sqrt (div_nonneg (kg_pos d.property _ _).le (vac_pos d.property).le)]
  unfold angularNorm;ring

def unpack (d : Dimension) : Boundary d →ₗ[ℂ] sectors :=
  (synthEquiv d.property).symm.toLinearMap

def bulkMap (d : Dimension) : Boundary d →ₗ[ℂ] Ambient :=
  (pack d.val).comp (sectors.subtype.comp (unpack d))

theorem reconstruction (d : Dimension) (p : Boundary d) : synth (unpack d p).val=(p:CPoly) :=
  (synthEquiv d.property).apply_symm_apply p

theorem norm_preserved (d : Dimension) (p : Boundary d) : ‖bulkMap d p‖=‖p‖ := by
  let f := unpack d p
  have hs:=synthesis_norm d.property f
  have hv:=(vac_pos d.property).ne'
  have he : ‖bulkMap d p‖^2=‖p‖^2 := by
    change ‖pack d.val f.val‖^2=‖p‖^2
    rw [pack_norm d,boundary_norm,←hs,reconstruction]
    exact (div_eq_iff hv).mpr (mul_comm _ _)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def oneParticleIsometry (d : Dimension) : Boundary d →ₗᵢ[ℂ] Ambient where
  toLinearMap := bulkMap d
  norm_map' := norm_preserved d

#print axioms oneParticleIsometry
end
end AdS4CFT3.HilbertPackets

