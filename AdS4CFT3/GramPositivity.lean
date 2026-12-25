import AdS4CFT3.PhysicalGram
import AdS4CFT3.EnergyShell
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Positive-definite canonical long-scalar one-particle space
Regroup the complete PBW polynomial algebra by spin and radial overtone,
rather than imposing positivity or restricting to an ansatz basis. -/
namespace AdS4CFT3.GramPositivity
open MvPolynomial CartesianHarmonics BoundaryFischer BallPBW BallEquation BallRank EnergyShell
open JacobiNorm BallJacobi FullGram PhysicalGram RadialNormDictionary SphereHilbertCasimir
open UniformRotation EuclideanRotations MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section

abbrev Key := ℕ×ℕ -- (spin,radial)
abbrev Coef := Key→₀CPoly

def sectors : Submodule ℂ Coef where
  carrier := {f : Coef | ∀ k : Key,(f k).IsHomogeneous k.1 ∧ lap (f k)=0}
  zero_mem' k := ⟨isHomogeneous_zero _ _ _,by simp [lap,AngularCasimir.flatLaplacian]⟩
  add_mem' ha hb k := ⟨(ha k).1.add (hb k).1,by rw [Finsupp.add_apply,lap_add,(ha k).2,(hb k).2,add_zero]⟩
  smul_mem' a f hf k := ⟨(homogeneousSubmodule (Fin 3) ℂ k.1).smul_mem a (hf k).1,by
    rw [Finsupp.smul_apply,←C_mul',lap_C,(hf k).2,mul_zero]⟩

def synth : Coef →ₗ[ℂ] CPoly := Finsupp.lsum ℂ (fun k:Key=>Algebra.lmul ℂ CPoly (radius^k.2))

/-- Every polynomial has a finite expansion grouped into one harmonic
polynomial per (spin, overtone), by the established PBW/Fischer theorem. -/
theorem expansion (p : CPoly) : ∃ f : Coef,f∈sectors ∧ synth f=p := by
  let S := sectors.map synth
  have shell_le (k : ℕ) : boundaryShell k≤S := by
    rw [←shell_span];apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    let H := cartesianHarmonic b.val.weight b.val.spin
    let t : Key := (b.val.spin,b.val.radial)
    have hh : H.IsHomogeneous t.1 := forward_homogeneous (homogeneous_complex _ _ (FullModeBridge.mode_weight_bound b.val))
    have hz : lap H=0 := (cartesian_harmonic_eigenvalue _ _ (FullModeBridge.mode_weight_bound b.val)).2.1
    refine ⟨Finsupp.single t H,?_,?_⟩
    · intro j
      by_cases hj : t=j
      · subst j;simpa using And.intro hh hz
      · simp only [Finsupp.single_eq_of_ne' hj]
        exact ⟨isHomogeneous_zero _ _ _,by simp [lap,AngularCasimir.flatLaplacian]⟩
    · rw [synth,Finsupp.lsum_single];rfl
  have hp : p∈S := by
    rw [←sum_homogeneousComponent p]
    exact S.sum_mem fun i hi=>shell_le i (homogeneousComponent_mem i p)
  exact hp

theorem angular_nonzero {l : ℕ} {p : CPoly} (hp : p.IsHomogeneous l) (hne : p≠0) :
    vector p≠0 := by
  intro hv
  have hc : realPoly p=0 := by
    apply ContinuousMap.toLp_injective (p:=2) (angular (Fin 3)) (𝕜:=ℂ)
    change (ContinuousMap.toLp 2 (angular (Fin 3)) ℂ) (realPoly p)=0 at hv
    simpa only [map_zero] using hv
  apply hne
  apply restrictSphere_injective_on_homogeneous hp (isHomogeneous_zero _ _ _)
  funext x
  let s : S2 := ⟨WithLp.toLp 2 x.val,by
    apply mem_sphere_zero_iff_norm.mpr
    have hh : ‖WithLp.toLp 2 x.val‖^2=1 := by rw [EuclideanSpace.real_norm_sq_eq];exact x.property
    nlinarith [norm_nonneg (WithLp.toLp 2 x.val)]⟩
  have hs : toS s=x := by rfl
  rw [←hs,restrict_real,restrict_real,hc,map_zero]

def angularNorm (p : CPoly) : ℝ := ‖vector p‖^2
theorem pair_as_real (p : CPoly) : pair p p=(angularNorm p:ℂ) := by
  unfold pair angularNorm;rw [inner_self_eq_norm_sq_to_K];push_cast;rfl
theorem angular_positive {l : ℕ} {p : CPoly} (hp : p.IsHomogeneous l) (hne : p≠0) :
    0<angularNorm p := sq_pos_of_pos (norm_pos_iff.mpr (angular_nonzero hp hne))

theorem kg_pos {Δ : ℝ} (hΔ : 1/2<Δ) (l n : ℕ) : 0<kg Δ l n := by
  rw [kg_gamma hΔ]
  have hd : 0<Δ := by linarith
  have hb : 0<β Δ+n := by unfold β;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ha : 0<α l+n := by unfold α;positivity
  have hl : 0<Δ+l+n := by positivity
  have h1:=Real.Gamma_pos_of_pos hb;have h2:=Real.Gamma_pos_of_pos ha
  have h3:=Real.Gamma_pos_of_pos hl;have h4:=Real.Gamma_pos_of_pos hd
  positivity

def modeOf (f : sectors) (k : Key) : ModeSeed := ⟨k.1,k.2,f.val k,(f.property k).1,(f.property k).2⟩

theorem sectors_cross {Δ : ℝ} (hΔ : 1/2<Δ) (f g : sectors) (a b : Key) (hne : a≠b) :
    kernel Δ (modeOf f a) (modeOf g b)=0 := by
  obtain ⟨l,n⟩ := a;obtain ⟨m,s⟩ := b
  change mixed Δ l n m s (f.val (l,n)) (g.val (m,s))=0
  by_cases hl : l=m
  · subst m;exact mixed_radial_orth hΔ l n s (by rintro rfl;exact hne rfl) _ _
  · rw [mixed,spin_orth l m hl _ _ (f.property (l,n)).1 (g.property (m,s)).1
       (f.property (l,n)).2 (g.property (m,s)).2,mul_zero]

theorem synth_is_sum (f : sectors) : synth f.val=∑ k∈f.val.support,src (modeOf f k) := rfl

/-- Exact norm as a sum of bona fide round-sphere L² norms with
strictly positive coefficients. -/
theorem synthesis_norm {Δ : ℝ} (hΔ : 1/2<Δ) (f : sectors) :
    (kg Δ 0 0*angularNorm 1)*(CanonicalShapovalov.B (by linarith : 0<Δ) (synth f.val) (synth f.val)).re=
      ∑ j∈f.val.support,kg Δ j.1 j.2*angularNorm (f.val j) := by
  have h:=CanonicalShapovalov.canonical_finite hΔ f.val.support f.val.support (modeOf f) (modeOf f)
    (fun _=>1) (fun _=>1)
  simp only [one_smul,star_one,one_mul,←synth_is_sum,pair_as_real] at h
  have hd (i : Key) (hi : i∈f.val.support) :
      (∑ j∈f.val.support,kernel Δ (modeOf f i) (modeOf f j))=(kg Δ i.1 i.2*angularNorm (f.val i):ℝ) := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · change mixed Δ i.1 i.2 i.1 i.2 _ _=_
      rw [mixed_diag,pair_as_real,Complex.ofReal_mul];rfl
    · intro j hj hji;exact sectors_cross hΔ f f i j hji.symm
  rw [Finset.sum_congr rfl hd] at h
  have hr:=congrArg Complex.re h
  simpa only [←Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.re_sum,Complex.ofReal_re] using hr

/-- The explicitly constructed Shapovalov form is positive definite
on every nonzero PBW polynomial in the long unitary range. -/
theorem strict {Δ : ℝ} (hΔ : 1/2<Δ) (p : CPoly) (hne : p≠0) :
    0<(CanonicalShapovalov.B (by linarith : 0<Δ) p p).re := by
  obtain ⟨f,hf,rfl⟩:=expansion p
  have hn : f≠0 := by rintro rfl;exact hne (map_zero _)
  have hs := synthesis_norm hΔ (⟨f,hf⟩:sectors)
  have hr : 0<∑ k∈f.support,kg Δ k.1 k.2*angularNorm (f k) := by
    apply Finset.sum_pos _ (Finsupp.support_nonempty_iff.mpr hn)
    intro k hk
    exact mul_pos (kg_pos hΔ _ _) (angular_positive (hf k).1 (Finsupp.mem_support_iff.mp hk))
  have h1 : 0<kg Δ 0 0*angularNorm (1:CPoly) :=
    mul_pos (kg_pos hΔ _ _) (angular_positive (isHomogeneous_one (Fin 3) ℂ) one_ne_zero)
  change _*_ = ∑ k∈f.support,kg Δ k.1 k.2*angularNorm (f k) at hs
  exact pos_of_mul_pos_right (hs.symm ▸ hr) h1.le


def synthL : sectors →ₗ[ℂ] CPoly := synth.comp sectors.subtype

theorem synth_injective {Δ : ℝ} (hΔ : 1/2<Δ) : Function.Injective synthL := by
  have hz (f : sectors) (hf : synthL f=0) : f=0 := by
    by_contra hn
    have hnv : f.val≠0 := fun eq=>hn (Subtype.ext eq)
    have hr : 0<∑ k∈f.val.support,kg Δ k.1 k.2*angularNorm (f.val k) := by
      apply Finset.sum_pos _ (Finsupp.support_nonempty_iff.mpr hnv)
      intro k hk
      exact mul_pos (kg_pos hΔ _ _) (angular_positive (f.property k).1 (Finsupp.mem_support_iff.mp hk))
    have hs := synthesis_norm hΔ f
    change synth f.val=0 at hf
    simp only [hf,map_zero,LinearMap.zero_apply,Complex.zero_re,mul_zero] at hs
    linarith
  intro f g h
  apply sub_eq_zero.mp
  exact hz (f-g) ((synthL.map_sub f g).trans (sub_eq_zero.mpr h))

def synthEquiv {Δ : ℝ} (hΔ : 1/2<Δ) : sectors ≃ₗ[ℂ] CPoly :=
  LinearEquiv.ofBijective synthL ⟨synth_injective hΔ,fun p=>by
    obtain ⟨f,hf,hp⟩:=expansion p;exact ⟨⟨f,hf⟩,hp⟩⟩

#print axioms strict
end
end AdS4CFT3.GramPositivity

