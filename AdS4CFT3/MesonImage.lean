import Mathlib.LinearAlgebra.Vandermonde
import AdS4CFT3.MesonProduct
import Mathlib.Analysis.Matrix.Spectrum

/-! # Classical ABJM traceless flavor moment map
This concerns the real image of the moment map on vacuum configurations
and polynomial functions on it, not a noncommutative or quantum OPE. -/
namespace AdS4CFT3.MesonImage
noncomputable section
open ABJM Gravity MesonProduct
open scoped BigOperators ComplexConjugate
def diagonalFields {n : ℕ} (z : Fin n → C4) (a : Fin 4) : ColorMatrix n :=
  Matrix.diagonal (fun r => z r a)
def gram {n : ℕ} (z : Fin n → C4) := mesonMatrix (diagonalFields z)

theorem gram_apply {n : ℕ} (z : Fin n → C4) (a b : Fin 4) :
    gram z a b = ∑ r, z r a * conj (z r b) := by
  simp [gram,mesonMatrix,diagonalFields,Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.trace]

theorem gram_hermitian {n : ℕ} (z : Fin n → C4) : (gram z).IsHermitian := by
  apply Matrix.IsHermitian.ext;intro a b;simp [gram_apply,mul_comm]

theorem projected_hermitian {M : ColorMatrix 4} (h : M.IsHermitian) :
    (adjointProjection M).IsHermitian := by
  have ht : star (Matrix.trace M) = Matrix.trace M := (Matrix.trace_conjTranspose M).symm.trans
    (congrArg Matrix.trace h.eq)
  change (adjointProjection M).conjTranspose=_
  simp [adjointProjection,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,h.eq,ht]

theorem projected_shift (M : ColorMatrix 4) (t : ℂ) :
    adjointProjection (M - t • (1 : ColorMatrix 4))=adjointProjection M := by
  have h : (Matrix.trace (M-t • (1:ColorMatrix 4)))/4 = Matrix.trace M/4-t := by
    simp [Matrix.trace_smul];ring
  rw [adjointProjection,adjointProjection,h,sub_smul];abel

theorem scale_outer {t : ℝ} (ht : 0≤t) (a b : ℂ) :
    ((Real.sqrt t:ℂ)*a)*conj ((Real.sqrt t:ℂ)*b) = (t:ℂ)*(a*conj b) := by
  have h : (Real.sqrt t:ℂ)^2 = (t:ℂ) := by exact_mod_cast Real.sq_sqrt ht
  simp only [map_mul,Complex.conj_ofReal]
  linear_combination (a*conj b)*h

/-- Subtract the least eigenvalue. The remaining positive matrix has one
zero eigenvalue, so the three other weighted eigenvectors are actual
three-brane coordinates, including degeneracies. -/
theorem three_brane_shift (A : ColorMatrix 4) (hA : A.IsHermitian) :
    ∃ (z : Fin 3 → C4) (t : ℝ), gram z = A-(t:ℂ) • (1:ColorMatrix 4) := by
  let eig := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) eig Finset.univ_nonempty
  let t := eig j
  let z (r : Fin 3) (a : Fin 4) : ℂ := (Real.sqrt (eig (j.succAbove r)-t):ℂ) * U.val a (j.succAbove r)
  refine ⟨z,t,?_⟩
  have hs (a b : Fin 4) : A a b = ∑ i, (eig i:ℂ)*(U.val a i * conj (U.val b i)) := by
    have h := congrArg (fun M : ColorMatrix 4 => M a b) hA.spectral_theorem
    change A a b = (U.val * Matrix.diagonal (fun i => (eig i:ℂ)) * star U.val) a b at h
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal,Matrix.star_apply,Complex.star_def] at h
    rw [h];apply Finset.sum_congr rfl;intro i _;ring
  have hu (a b : Fin 4) : (∑ i, U.val a i * conj (U.val b i)) = (1:ColorMatrix 4) a b := by
    have h := congrArg (fun M : ColorMatrix 4 => M a b) ((Unitary.mem_iff.mp U.property).2)
    simpa only [Matrix.mul_apply,Matrix.star_apply,Complex.star_def] using h
  ext a b
  rw [gram_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,hs,← hu,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  let F (i : Fin 4) : ℂ := ((eig i:ℂ)-(t:ℂ))*(U.val a i * conj (U.val b i))
  have hsplit := Fin.sum_univ_succAbove F j
  have hj0 : F j=0 := by simp [F,t]
  rw [hj0,zero_add] at hsplit
  calc
    _ = ∑ r : Fin 3, F (j.succAbove r) := by
      apply Finset.sum_congr rfl;intro r _
      simpa only [z,F,Complex.ofReal_sub] using scale_outer
        (sub_nonneg.mpr (hj (j.succAbove r) (Finset.mem_univ _))) (U.val a _) (U.val b _)
    _ = ∑ i, F i := hsplit.symm
    _ = _ := by simp only [F,sub_mul]

theorem three_brane_image (A : ColorMatrix 4) (hA : A.IsHermitian) (hT : Matrix.trace A=0) :
    ∃ z : Fin 3 → C4, adjointProjection (gram z)=A := by
  obtain ⟨z,t,h⟩ := three_brane_shift A hA
  exact ⟨z,by rw [h,projected_shift,adjointProjection_fixed A hT]⟩

theorem gram_pad {n : ℕ} (z : Fin n → C4) : gram (Fin.cons 0 z) = gram z := by
  ext a b;simp [gram_apply,Fin.sum_univ_succ]

theorem moment_image_iff (n : ℕ) (hn : 3≤n) (A : ColorMatrix 4) :
    (∃ z : Fin n → C4, adjointProjection (gram z)=A) ↔ A.IsHermitian ∧ Matrix.trace A=0 := by
  constructor
  · rintro ⟨z,rfl⟩;exact ⟨projected_hermitian (gram_hermitian z),adjointProjection_traceless _⟩
  · rintro ⟨hA,hT⟩
    induction n,hn using Nat.le_induction with
    | base => exact three_brane_image A hA hT
    | succ n hn ih =>
      obtain ⟨z,hz⟩ := ih
      exact ⟨Fin.cons 0 z,by rw [gram_pad,hz]⟩

/-- Complex bilinear polarization, without conjugating the probing matrix. -/
def pairing (A B : ColorMatrix 4) : ℂ := ∑ i, ∑ j, A i j * B i j

theorem pairing_single (i j : Fin 4) (B : ColorMatrix 4) :
    pairing (Matrix.single i j 1) B = B i j := by
  classical
  simp [pairing,Matrix.single,ite_and,ite_mul]

theorem pairing_left_sub (A B T : ColorMatrix 4) :
    pairing (A-B) T = pairing A T - pairing B T := by
  simp [pairing,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

def coords : Flavor →ₗ[ℂ] MesonProduct.Vector where
  toFun T i := pairing (flavorBasis i).val T.val
  map_add' T U := by ext i;simp [pairing,mul_add,Finset.sum_add_distrib]
  map_smul' c T := by ext i;simp [pairing,Finset.mul_sum,mul_left_comm,mul_comm,mul_assoc]

theorem coords_injective : Function.Injective coords := by
  apply LinearMap.ker_eq_bot.mp;apply LinearMap.ker_eq_bot'.mpr
  intro T h
  have hp (i : Fin 15) : pairing (flavorBasis i).val T.val=0 := congrFun h i
  let L : Flavor →ₗ[ℂ] ℂ := {
    toFun := fun A => pairing A.val T.val
    map_add' := by intro A B;simp [pairing,add_mul,Finset.sum_add_distrib]
    map_smul' := by intro c A;simp [pairing,mul_assoc,Finset.mul_sum] }
  have ha (A : Flavor) : pairing A.val T.val = 0 := by
    change L A=0
    rw [← flavorBasis.sum_repr A,map_sum]
    apply Finset.sum_eq_zero;intro i _
    rw [map_smul,show L (flavorBasis i)=0 from hp i,smul_zero]
  have off (i j : Fin 4) (hij : i≠j) : T.val i j=0 := by
    let U : Flavor := ⟨Matrix.single i j 1,Matrix.trace_single_eq_of_ne i j (1:ℂ) hij⟩
    exact (pairing_single i j T.val).symm.trans (ha U)
  have diag (i : Fin 4) : T.val i i=T.val 0 0 := by
    let U : Flavor := ⟨Matrix.single i i 1-Matrix.single 0 0 1,by change Matrix.trace (Matrix.single i i (1:ℂ)-Matrix.single (0:Fin 4) 0 1)=0;simp⟩
    have hh := ha U
    change pairing (Matrix.single i i 1-Matrix.single 0 0 1) T.val=0 at hh
    rwa [pairing_left_sub,pairing_single,pairing_single,sub_eq_zero] at hh
  have h00 : T.val 0 0=0 := by
    have ht := T.property
    change (∑ i, T.val i i)=0 at ht
    simp_rw [diag] at ht
    simpa using ht
  apply Subtype.ext;ext i j;by_cases hij : i=j
  · subst j;exact (diag i).trans h00
  · exact off i j hij

theorem coords_surjective : Function.Surjective coords := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp coords_injective
  rw [traceless_dimension];simp [MesonProduct.Vector]

theorem pairing_projection (A M : ColorMatrix 4) (ht : Matrix.trace A=0) :
    pairing A (adjointProjection M) = pairing A M := by
  have h (i j : Fin 4) : A i j * (adjointProjection M) i j =
      A i j * M i j - (if j=i then (Matrix.trace M/4)*A i i else 0) := by
    by_cases h : j=i
    · subst j;simp [adjointProjection];ring
    · simp [adjointProjection,Matrix.one_apply,h,Ne.symm h]
  simp only [pairing,h,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hz : (∑ i, (Matrix.trace M/4)*A i i)=0 := by
    rw [← Finset.mul_sum,show (∑ i, A i i)=Matrix.trace A from rfl,ht,mul_zero]
  rw [hz,sub_zero]

def gramFlavor {n : ℕ} (z : Fin n → C4) : Flavor :=
  ⟨adjointProjection (gram z),adjointProjection_traceless _⟩

theorem config_coords {n : ℕ} (k : ℕ) (z : Fin n → C4) :
    configurationFeature k n (diagonalSpectrum k z) = coords (gramFlavor z) := by
  funext f;rw [configurationFeature_diag]
  change _ = pairing (flavorBasis f).val (adjointProjection (gram z))
  rw [pairing_projection _ _ (flavorBasis f).property]
  simp only [feature,flavorPoly_eval,pairing,gram_apply,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;exact Finset.sum_comm

theorem project_add (A B : ColorMatrix 4) : adjointProjection (A+B)=adjointProjection A+adjointProjection B := by
  rw [adjointProjection,adjointProjection,adjointProjection,Matrix.trace_add,add_div,add_smul];abel

theorem project_smul (c : ℂ) (A : ColorMatrix 4) : adjointProjection (c • A) = c • adjointProjection A := by
  rw [adjointProjection,adjointProjection,Matrix.trace_smul,smul_eq_mul,smul_sub,smul_smul,mul_div_assoc]

/-- Split an arbitrary traceless complex flavor matrix into a Hermitian
traceless real part and i times a Hermitian traceless imaginary part. -/
theorem hermitian_parts (T : Flavor) :
    ∃ H K : Flavor, H.val.IsHermitian ∧ K.val.IsHermitian ∧ H + Complex.I • K=T := by
  let U : ColorMatrix 4 := realPart T.val
  let V : ColorMatrix 4 := imaginaryPart T.val
  let H : Flavor := ⟨adjointProjection U,adjointProjection_traceless U⟩
  let K : Flavor := ⟨adjointProjection V,adjointProjection_traceless V⟩
  have hU : U.IsHermitian := (realPart T.val).property
  have hV : V.IsHermitian := (imaginaryPart T.val).property
  refine ⟨H,K,projected_hermitian hU,projected_hermitian hV,?_⟩
  apply Subtype.ext
  have h := congrArg adjointProjection (realPart_add_I_smul_imaginaryPart T.val)
  rw [project_add,project_smul,adjointProjection_fixed T.val T.property] at h
  exact h

theorem pencil_hermitian {H K : Flavor} (hH : H.val.IsHermitian) (hK : K.val.IsHermitian) (t : ℝ) :
    (H.val+(t:ℂ) • K.val).IsHermitian := by
  change (H.val+(t:ℂ) • K.val).conjTranspose=_
  simp [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hH.eq,hK.eq]

theorem observed_hermitian {n : ℕ} (hn : 3≤n) (k : ℕ) (T : Flavor) (hT : T.val.IsHermitian) :
    ∃ X : Sym (Orbifold k) n, configurationFeature k n X = coords T := by
  obtain ⟨z,hz⟩ := (moment_image_iff n hn T.val).mpr ⟨hT,T.property⟩
  exact ⟨diagonalSpectrum k z,(config_coords _ _).trans (congrArg coords (Subtype.ext hz))⟩

/-- Faithfulness in *every polynomial degree*. A holomorphic polynomial in
the 15 complex traceless meson coordinates vanishes on all classical
n-brane vacua, n≥3, iff it is identically zero. The actual image is only a
real form; the proof is Zariski density, not complex surjectivity. -/
theorem no_holomorphic_relations {n : ℕ} (hn : 3≤n) (k : ℕ) (p : MvPolynomial (Fin 15) ℂ) :
    (∀ X : Sym (Orbifold k) n, MvPolynomial.eval (configurationFeature k n X) p = 0) ↔ p=0 := by
  constructor
  · intro h;apply MvPolynomial.funext;intro w
    obtain ⟨T,rfl⟩ := coords_surjective w
    obtain ⟨H,K,hH,hK,hT⟩ := hermitian_parts T
    let y (i : Fin 15) : MvPolynomial Unit ℂ :=
      MvPolynomial.C (coords H i) + MvPolynomial.X () * MvPolynomial.C (coords K i)
    let q := MvPolynomial.aeval y p
    have he (t : ℂ) : MvPolynomial.eval (fun _ : Unit => t) q =
        MvPolynomial.eval (coords (H+t • K)) p := by
      change MvPolynomial.aeval (fun _ : Unit => t) (MvPolynomial.aeval y p) = MvPolynomial.aeval _ p
      rw [MvPolynomial.comp_aeval_apply]
      apply congrArg (fun u : Fin 15 → ℂ => MvPolynomial.aeval u p)
      funext i;simp [y,Pi.smul_apply,smul_eq_mul]
    have hq : q=0 := by
      apply MvPolynomial.funext_set (fun _ : Unit => Set.range ((↑):ℝ→ℂ))
        (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
      intro z hz
      obtain ⟨t,ht⟩ := hz () (Set.mem_univ _)
      have hfun : z = (fun _ : Unit => (t:ℂ)) := funext fun u => by cases u;exact ht.symm
      obtain ⟨X,hX⟩ := observed_hermitian hn k (H+(t:ℂ) • K) (pencil_hermitian hH hK t)
      rw [hfun,he,← hX,h X,map_zero]
    have hI := he Complex.I
    rw [hT,hq,map_zero] at hI
    rw [map_zero];exact hI.symm
  · rintro rfl X;exact map_zero _


end
end AdS4CFT3.MesonImage
#print axioms AdS4CFT3.MesonImage.moment_image_iff
#print axioms AdS4CFT3.MesonImage.no_holomorphic_relations

namespace AdS4CFT3.MesonImage
noncomputable section
open ABJM MesonProduct MvPolynomial
open scoped BigOperators ComplexConjugate Matrix
/-- Krylov matrix on the all-ones column, valid over any commutative ring. -/
def krylov {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => ((A^j.val) *ᵥ (1 : Fin 4 → R)) i

theorem krylov_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 4) (Fin 4) R) : (krylov A).map f = krylov (A.map f) := by
  ext i j;change f (((A^j.val) *ᵥ (1:Fin 4→R)) i) = _
  rw [f.map_mulVec,Matrix.map_pow]
  have he : f ∘ (1:Fin 4→R) = (1:Fin 4→S) := funext fun _ => f.map_one
  rw [he];rfl

theorem gram_mulVec {n : ℕ} (z : Fin n → C4) (v : C4) :
    gram z *ᵥ v = ∑ r, (∑ b, conj (z r b) * v b) • z r := by
  ext a
  simp only [Matrix.mulVec, dotProduct,gram_apply,Finset.sum_mul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro b _;ring

theorem low_rank_krylov {n : ℕ} (hn : n≤2) (z : Fin n → C4) :
    (krylov (adjointProjection (gram z))).det=0 := by
  let Z : Fin (n+1) → C4 := Fin.cons (1 : C4) z
  let S := Submodule.span ℂ (Set.range Z)
  have h1 : (1:C4)∈S := Submodule.subset_span ⟨0,rfl⟩
  have hz (r : Fin n) : z r∈S := Submodule.subset_span ⟨r.succ,by simp [Z]⟩
  let A := adjointProjection (gram z)
  have hs {v : C4} (hv : v∈S) : A *ᵥ v ∈ S := by
    change (gram z - _ • (1 : ColorMatrix 4)) *ᵥ v ∈ S
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,gram_mulVec]
    exact S.sub_mem (S.sum_mem (fun r _ => S.smul_mem _ (hz r))) (S.smul_mem _ hv)
  have hh (d : ℕ) : A^d *ᵥ (1:C4)∈S := by
    induction d with
    | zero => simpa using h1
    | succ d ih => rw [pow_succ',← Matrix.mulVec_mulVec];exact hs ih
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols;intro h
  have hle : Submodule.span ℂ (Set.range (krylov A).col) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hh j.val)
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card h,Fintype.card_fin] at hdim
  have hS : Module.finrank ℂ S ≤ n+1 := (finrank_range_le_card (R:=ℂ) Z).trans_eq (Fintype.card_fin _)
  have hbad : 4 ≤ n+1 := hdim.trans hS
  omega

abbrev FeaturePolynomial := MvPolynomial (Fin 15) ℂ
def coordIso : Flavor ≃ₗ[ℂ] MesonProduct.Vector := LinearEquiv.ofBijective coords
  ⟨coords_injective,coords_surjective⟩

def universalMatrix : Matrix (Fin 4) (Fin 4) FeaturePolynomial := fun a b =>
  ∑ i, MvPolynomial.C ((coordIso.symm (Pi.single i 1)).val a b) * MvPolynomial.X i

theorem universal_eval (w : MesonProduct.Vector) :
    universalMatrix.map (MvPolynomial.eval w) = (coordIso.symm w).val := by
  have hw : (∑ i : Fin 15, w i • (Pi.single i (1:ℂ) : MesonProduct.Vector)) = w := by
    ext j; simp [Pi.single_apply,Finset.sum_apply,mul_ite]
  have h := congrArg coordIso.symm hw
  rw [map_sum] at h
  ext a b;change MvPolynomial.eval w _ = _
  rw [← h]
  simp only [universalMatrix,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,
    Submodule.coe_sum,Matrix.sum_apply,map_smul,SetLike.val_smul,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _;ring

def krylovRelation : FeaturePolynomial := (krylov universalMatrix).det

theorem krylovRelation_eval (T : Flavor) :
    MvPolynomial.eval (coords T) krylovRelation = (krylov T.val).det := by
  rw [krylovRelation,RingHom.map_det]
  change ((krylov universalMatrix).map (MvPolynomial.eval (coords T))).det = _
  rw [krylov_map,universal_eval]
  change (krylov (coordIso.symm (coordIso T)).val).det = _
  rw [coordIso.symm_apply_apply]

theorem krylovRelation_vanishes {n : ℕ} (hn : n≤2) (k : ℕ) (X : Sym (Orbifold k) n) :
    MvPolynomial.eval (configurationFeature k n X) krylovRelation=0 := by
  obtain ⟨z,rfl⟩ := diagonalSpectrum_surjective n k X
  rw [config_coords,krylovRelation_eval]
  exact low_rank_krylov hn z

theorem krylov_diagonal (d : Fin 4 → ℂ) :
    krylov (Matrix.diagonal d) = Matrix.vandermonde d := by
  ext i j;change (((Matrix.diagonal d)^j.val) *ᵥ (1:C4)) i = d i^j.val
  rw [Matrix.diagonal_pow,Matrix.mulVec_diagonal];simp

theorem krylovRelation_nonzero : krylovRelation≠0 := by
  let d : Fin 4 → ℂ := ![-3,-1,1,3]
  have hT : Matrix.trace (Matrix.diagonal d)=0 := by norm_num [d,Fin.sum_univ_succ]
  let T : Flavor := ⟨Matrix.diagonal d,hT⟩
  have h := krylovRelation_eval T
  change _ = (krylov (Matrix.diagonal d)).det at h
  rw [krylov_diagonal] at h
  have hi : Function.Injective d := by intro a b;fin_cases a <;> fin_cases b <;> norm_num [d]
  intro he
  rw [he,map_zero] at h
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hi) h.symm

theorem universal_entry_linear (i j : Fin 4) : (universalMatrix i j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_C_mul_X _ a

theorem universal_power_degree (d : ℕ) (i j : Fin 4) :
    ((universalMatrix^d) i j).IsHomogeneous d := by
  induction d generalizing i j with
  | zero =>
    by_cases h : i=j
    · subst j;simpa only [pow_zero,Matrix.one_apply_eq] using (isHomogeneous_one (Fin 15) ℂ)
    · simpa only [pow_zero,Matrix.one_apply_ne h] using (isHomogeneous_zero (σ:=Fin 15) ℂ 0)
  | succ d h =>
    rw [pow_succ,Matrix.mul_apply]
    exact IsHomogeneous.sum _ _ _ fun i' _ => (h i i').mul (universal_entry_linear i' j)

theorem krylov_column_degree (i j : Fin 4) :
    (krylov universalMatrix i j).IsHomogeneous j.val := by
  change (∑ a, (universalMatrix^j.val) i a * (1:FeaturePolynomial)).IsHomogeneous j.val
  simp only [mul_one]
  exact IsHomogeneous.sum _ _ _ fun a _ => universal_power_degree _ _ _

theorem krylovRelation_homogeneous : krylovRelation.IsHomogeneous 6 := by
  rw [krylovRelation,Matrix.det_apply]
  apply IsHomogeneous.sum;intro s _
  have h := IsHomogeneous.prod Finset.univ (fun j : Fin 4 => krylov universalMatrix (s j) j)
    (fun j : Fin 4 => j.val) (fun j _ => krylov_column_degree (s j) j)
  have hd : (∑ j : Fin 4,j.val)=6 := by decide
  rw [hd] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs|hs
  · simpa only [hs,one_smul] using h
  · simpa [hs,Units.smul_def] using h.neg

theorem krylovRelation_degree : krylovRelation.totalDegree=6 :=
  krylovRelation_homogeneous.totalDegree krylovRelation_nonzero

/-- The rank-three threshold is sharp. For n≤2 a concrete homogeneous
sextic obstructs density; for n≥3 every polynomial is detected. No minimal
degree or ideal-generation assertion about the sextic is implicit. -/
theorem polynomial_faithful_iff (k n : ℕ) :
    (∀ p : FeaturePolynomial,
      (∀ X : Sym (Orbifold k) n, MvPolynomial.eval (configurationFeature k n X) p=0) → p=0) ↔
      3≤n := by
  constructor
  · intro h;by_contra hn
    exact krylovRelation_nonzero (h krylovRelation (krylovRelation_vanishes (by omega) k))
  · intro hn p h;exact (no_holomorphic_relations hn k p).mp h


end
end AdS4CFT3.MesonImage
#print axioms AdS4CFT3.MesonImage.krylovRelation_degree
#print axioms AdS4CFT3.MesonImage.polynomial_faithful_iff
