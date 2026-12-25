import AdS4CFT3.ThermalHairPolarMellinRows
import AdS4CFT3.ThermalHairPolarSpectralSchurChart

/-!
# From a simple-zero horizon to a genuine bounded frequency-center inverse

Multiplying the regular normal equation by ψ=(r−R)/p turns its
principal into r−R. The continuous drift differs from the indicial
number by a sup-norm small multiplier on a sufficiently short slab.
This perturbation is spatial, not spectral: it first constructs the
reference inverse needed by the separate analytic frequency argument.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b : ℝ}

structure SimpleReduction (N : NormalData R b) (z : ℂ) where
  scale : SlabPath R b
  scaledDrift : SlabPath R b
  nonzero : ∀x,scale x≠0
  principal : ∀r : ℝ,∀e : r∈Ioo R b,scale ⟨r,Ioo_subset_Icc_self e⟩*N.principal r=((r-R:ℝ):ℂ)
  load : ∀r : ℝ,∀e : r∈Ioo R b,let x : Icc R b:=⟨r,Ioo_subset_Icc_self e⟩;
    scale x*(N.drift r+z*N.weight x)=scaledDrift x
  indicial : let x : Icc R b:=⟨R,⟨le_rfl,N.interval.le⟩⟩;
    scale x*(N.indicial+z*N.weight x)=scaledDrift x

def SimpleReduction.index {N : NormalData R b} {z : ℂ} (D : SimpleReduction N z) :=
  D.scaledDrift ⟨R,⟨le_rfl,N.interval.le⟩⟩
def SimpleReduction.variation {N : NormalData R b} {z : ℂ} (D : SimpleReduction N z) : SlabPath R b :=
  D.scaledDrift-lift D.index

theorem SimpleReduction.variation_tip {N : NormalData R b} {z : ℂ} (D : SimpleReduction N z) :
    D.variation ⟨R,⟨le_rfl,N.interval.le⟩⟩=0 := sub_self _

theorem SimpleReduction.is_euler {N : NormalData R b} {z : ℂ} (D : SimpleReduction N z)
    (f u : SlabPath R b) : RegularRow N z f u ↔
    RegularRow (eulerRow N.interval D.index) 0 (D.scale*f-D.variation*u) u := by
  constructor
  · intro e;constructor
    · have j:=e.endpoint;have h:=D.indicial
      change (D.index+0*0)*u _=D.scale _*f _-D.variation _*u _
      simp only [D.variation_tip,zero_mul,sub_zero,add_zero]
      rw [←j,←mul_assoc]
      exact congrArg (fun x=>x*u _) h.symm
    · intro r er;obtain ⟨v,j,h⟩:=e.exterior r er
      let x:Icc R b:=⟨r,Ioo_subset_Icc_self er⟩
      refine ⟨v,j,?_⟩
      change ((r-R:ℝ):ℂ)*v+(D.index+0*0)*u x=D.scale x*f x-(D.scaledDrift x-D.index)*u x
      rw [←D.principal r er,←D.load r er]
      linear_combination (norm:=ring) D.scale x*h
  · intro e;constructor
    · have j:=e.endpoint;let x:Icc R b:=⟨R,⟨le_rfl,N.interval.le⟩⟩
      change (D.index+0*0)*u x=D.scale x*f x-D.variation x*u x at j
      apply mul_left_cancel₀ (D.nonzero x)
      rw [←mul_assoc,D.indicial]
      have j0:D.variation x=0:=D.variation_tip
      change D.index*u x=D.scale x*f x
      simpa only [j0,zero_mul,add_zero,sub_zero] using j
    · intro r er;obtain ⟨v,j,h⟩:=e.exterior r er
      let x:Icc R b:=⟨r,Ioo_subset_Icc_self er⟩
      refine ⟨v,j,?_⟩
      apply mul_left_cancel₀ (D.nonzero x)
      change ((r-R:ℝ):ℂ)*v+(D.index+0*0)*u x=D.scale x*f x-(D.scaledDrift x-D.index)*u x at h
      rw [←D.principal r er,←D.load r er] at h
      linear_combination (norm:=ring) h

theorem sup_multiplication_bound (p : SlabPath R b) : ‖multiplyPath p‖≤‖p‖ :=
  (multiplyPath p).opNorm_le_bound (norm_nonneg _) (fun f=>norm_mul_le _ _)

def perturbedMellin {N : NormalData R b} {z : ℂ} (D : SimpleReduction N z) (re : 0<D.index.re) : Op (SlabPath R b) :=
  (transfer (mellinInverse N.interval.le D.index re) (multiplyPath D.variation) 0 1).comp (multiplyPath D.scale)

theorem SimpleReduction.reference_inverse {N : NormalData R b} {z : ℂ} (D : SimpleReduction N z) (re : 0<D.index.re)
    (half : ‖D.variation‖≤D.index.re/2) :
    Represents N z (perturbedMellin D re) ∧ ‖perturbedMellin D re‖≤(2/D.index.re)*‖D.scale‖ := by
  let A:=mellinInverse N.interval.le D.index re;let M:=multiplyPath D.variation
  have aa:‖A‖≤(D.index.re)⁻¹:=mellinInverse_norm _ _ re
  have ma:‖M‖≤D.index.re/2:=(sup_multiplication_bound _).trans half
  have small:‖A*M‖≤1/2:=by
    apply (norm_mul_le ..).trans
    apply (mul_le_mul aa ma (norm_nonneg _) (inv_nonneg.mpr re.le)).trans_eq
    field_simp [re.ne']
  have un:IsUnit (frozen A M 0 1):=by
    have u:=IsUnit.one_sub_of_norm_lt_one (x:= -(A*M)) (by rw [norm_neg];linarith : ‖-(A*M)‖<1)
    simpa [frozen] using u
  have base:=euler_inverse_represents N.interval D.index re
  have mF (f : SlabPath R b) : multiplyPath D.scale f=D.scale*f:=rfl
  have mU (f : SlabPath R b) : M f=D.variation*f:=rfl
  have peel (f : SlabPath R b) : perturbedMellin D re f=transfer A M 0 1 (multiplyPath D.scale f):=rfl
  have rep:Represents N z (perturbedMellin D re):=by
    intro f u;rw [D.is_euler,base]
    constructor
    · intro e;rw [peel];apply frozen_unique un
      simp only [sub_zero,one_smul,mF,mU];exact e
    · intro eq;rw [eq,peel]
      have u:=frozen_equation un (multiplyPath D.scale f)
      simp only [sub_zero,one_smul,mU,mF] at u ⊢;exact u
  refine ⟨rep,(perturbedMellin D re).opNorm_le_bound (by positivity) ?_⟩
  intro f;let v:=perturbedMellin D re f
  have sol:RegularRow N z f v:=(rep f v).mpr rfl
  have h:=((base _ _).mp ((D.is_euler f v).mp sol))
  have u:‖v‖≤D.index.re⁻¹*(‖D.scale‖*‖f‖+‖D.variation‖*‖v‖):=by
    calc ‖v‖=‖A (D.scale*f-D.variation*v)‖:=congrArg norm h
         _≤_:=A.le_opNorm _
         _≤_:=mul_le_mul aa ((norm_sub_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))) (norm_nonneg _) (inv_nonneg.mpr re.le)
  rw [inv_mul_eq_div] at u
  have h':=(le_div_iff₀ re).mp u
  have t:=mul_le_mul_of_nonneg_right half (norm_nonneg v)
  change ‖v‖≤2/D.index.re*‖D.scale‖*‖f‖
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply (le_div_iff₀ re).mpr;nlinarith

#print axioms SimpleReduction.reference_inverse
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
