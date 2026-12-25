import AdS4CFT3.D4CollectiveColorBilinear
import AdS4CFT3.D4CollectiveSecondWard

/-! # Double Ward replacements on actual finite-color determinants

Independently mark two flavor sources in a chiral determinant, extract
their mixed response, and contract both antisymmetric Ward parameters.
The X_k X_l factors are essential, including when k = l: adjointness
to differentiation exactly supplies the falling multiplicity m(m-1).
There is no implicit division by two in the ordered-marker convention.
The Hessian of one determinant has **one** determinant charge, not two.
This is the pure two-fermion coefficient; no identification of all
other terms in a supercharge anticommutator is made. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSecondColorWard
open MvPolynomial Matrix
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (Two Four divergence x)
open D4CollectiveSecondWard (raw alternated)
open D4CollectiveColorBilinear (Ins Tensor measure kernel)
open D4CollectiveApolar (pair)
open DibaryonDeterminant (Fields matrixAt matrixPol)
open D4CollectiveColorWard (gauge)
open D4CollectiveColorHessian (Mat)

def coefficient {d : ℕ} (a : Two) (Y : Ins d) : ℂ :=
  ∑ i,∑ j,pair (a i j) (kernel Y.1 (Y.2.1 i) (Y.2.2 j))

def ward {d : ℕ} (p : Four) (Y : Ins d) : ℂ :=
  ∑ i,∑ j,∑ l,∑ k,pair (alternated p k i l j)
    (X k*(X l*kernel Y.1 (Y.2.1 i) (Y.2.2 j)))

theorem lowering (p q : P) (k : F) : pair p (X k*q)=pair (pderiv k p) q := by
  rw [D4CollectiveApolar.symmetric,mul_comm (X k),D4CollectiveApolar.ladder,
    D4CollectiveApolar.symmetric q]

theorem both (p q : P) (k l : F) :
    pair p (X k*(X l*q))=pair (pderiv l (pderiv k p)) q := by rw [lowering,lowering]

theorem ordered (d : ℕ) (p : Four) (Y : Ins d) : ward p Y=coefficient (raw (alternated p)) Y := by
  simp only [ward,coefficient,raw,divergence,map_sum,D4CollectiveApolar.sum_left,both]

theorem coefficient_add {d : ℕ} (a b : Two) (Y : Ins d) :
    coefficient (a+b) Y=coefficient a Y+coefficient b Y := by
  simp [coefficient,D4CollectiveApolar.add_left,Finset.sum_add_distrib]

theorem coefficient_scale {d : ℕ} (c : ℂ) (a : Two) (Y : Ins d) :
    coefficient (c • a) Y=c*coefficient a Y := by
  simp [coefficient,MvPolynomial.smul_eq_C_mul,D4CollectiveApolar.scalar_left,Finset.mul_sum]

theorem raw_scale (c : ℂ) (a : Four) :
    raw (alternated (c • a))=c • raw (alternated a) := by
  funext i j
  change (∑ l,pderiv l (∑ k,pderiv k (alternated (c • a) k i l j)))=_
  simp only [alternated,Pi.smul_apply,← smul_sub,map_smul,← Finset.smul_sum,raw,divergence]
  simp only [MvPolynomial.smul_eq_C_mul,pderiv_C_mul,← Finset.mul_sum]

def scaleSinglet (d : ℕ) := ((d:ℂ)+4)*((d:ℂ)+3)
def scaleTriplet (d : ℕ) := ((d:ℂ)+5)*((d:ℂ)+2)

theorem generate_singlet {d : ℕ} (s : Two) (deg : ∀ i j,(s i j).IsHomogeneous d)
    (Dz : D4CollectiveSecondWard.leftClosed s) (sy : ∀ i j,s i j=s j i) :
    ∃ p : Four, (∀ i j k l,(p i j k l).IsHomogeneous (d+2)) ∧
      (∀ i j k l,p i j k l=p k l i j) ∧ raw (alternated p)=s := by
  let c:=scaleSinglet d
  have nz:c≠0 := D4CollectiveCurvatureSpace.normalization_ne d
  refine ⟨c⁻¹ • D4CollectiveSecondWard.source s,?_,?_,?_⟩
  · intro i j k l; exact (H (d+2)).smul_mem _ (D4CollectiveSecondWard.source_degree deg _ _ _ _)
  · intro i j k l; simp only [Pi.smul_apply,D4CollectiveSecondWard.source,sy l j]; ring_nf
  · have gen : raw (alternated (D4CollectiveSecondWard.source s))=c • s := by
      funext i j; rw [D4CollectiveSecondWard.symmetric_ward deg Dz sy]
      simp only [c,scaleSinglet,Pi.smul_apply,MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_ofNat]
    rw [raw_scale,gen,inv_smul_smul₀ nz]

theorem generate_triplet {d : ℕ} (s : Two) (deg : ∀ i j,(s i j).IsHomogeneous d)
    (Dz : D4CollectiveSecondWard.leftClosed s) (sy : ∀ i j,s i j= -s j i) :
    ∃ p : Four, (∀ i j k l,(p i j k l).IsHomogeneous (d+2)) ∧
      (∀ i j k l,p i j k l= -p k l i j) ∧ raw (alternated p)=s := by
  let c:=scaleTriplet d
  have nz:c≠0 := mul_ne_zero (by exact_mod_cast (by omega : d+5≠0)) (by exact_mod_cast (by omega : d+2≠0))
  refine ⟨c⁻¹ • D4CollectiveSecondWard.source s,?_,?_,?_⟩
  · intro i j k l; exact (H (d+2)).smul_mem _ (D4CollectiveSecondWard.source_degree deg _ _ _ _)
  · intro i j k l
    simp only [Pi.smul_apply,D4CollectiveSecondWard.source,sy l j,mul_neg,smul_neg,neg_neg]
    rw [mul_comm (x k) (x i)]
  · have gen : raw (alternated (D4CollectiveSecondWard.source s))=c • s := by
      funext i j; rw [D4CollectiveSecondWard.triplet_ward deg Dz sy]
      simp only [c,scaleTriplet,Pi.smul_apply,MvPolynomial.smul_eq_C_mul,map_mul,map_add,map_natCast,map_ofNat]
    rw [raw_scale,gen,inv_smul_smul₀ nz]

theorem degree {d : ℕ} (p : Four) (deg : ∀ i j k l,(p i j k l).IsHomogeneous (d+2)) (i j : F) :
    (raw (alternated p) i j).IsHomogeneous d := by
  have a (i j k l : F) : (alternated p i j k l).IsHomogeneous (d+2) :=
    (H (d+2)).sub_mem ((H (d+2)).sub_mem (deg _ _ _ _) (deg _ _ _ _))
      ((H (d+2)).sub_mem (deg _ _ _ _) (deg _ _ _ _))
  have b (l : F) : (divergence (fun k=>alternated p k i l j)).IsHomogeneous (d+1) := by
    simpa using D4CollectiveDoubleKoszul.div_hom (fun k=>a k i l j)
  simpa only [raw,Nat.add_sub_cancel] using D4CollectiveDoubleKoszul.div_hom b

theorem exchange (p : Four) :
    raw (alternated (fun a b c d=>p c d a b))=fun i j=>raw (alternated p) j i := by
  have eq : alternated (fun a b c d=>p c d a b)=fun i j k l=>alternated p k l i j := by
    funext i j k l; unfold alternated; abel
  rw [eq]; exact funext fun i=>funext fun j=>D4CollectiveSecondWard.transpose_potential _ i j

theorem eval_gauge {n : ℕ} (l r : Mat n ℂ) (A : Fields n) (z : F→ℂ) :
    matrixAt (gauge l r A) z=l*matrixAt A z*r := by
  have e:=congrArg (eval z).mapMatrix (D4CollectiveColorWard.gauge_pencil l r A)
  have fix (B : Mat n ℂ) : (eval z).mapMatrix (C.mapMatrix B)=B := by ext; simp
  simpa only [map_mul,fix,D4CollectiveColorBilinear.eval_pencil] using e

theorem transformed_kernel {n : ℕ} (l r U V : Mat n ℂ) (A : Fields n) :
    kernel (gauge l r A) (l*U*r) (l*V*r)=C (l.det*r.det)*kernel A U V := by
  apply MvPolynomial.funext; intro z
  rw [D4CollectiveColorBilinear.evaluated,eval_gauge,D4CollectiveColorHessian.gauge,
    map_mul,eval_C,D4CollectiveColorBilinear.evaluated]

def gaugeExperiment {d : ℕ} (l r : Mat (d+2) ℂ) (Y : Ins d) : Ins d :=
  (gauge l r Y.1,gauge l r Y.2.1,gauge l r Y.2.2)

theorem gauge_character {d : ℕ} (l r : Mat (d+2) ℂ) (s : Two) (Y : Ins d) :
    coefficient s (gaugeExperiment l r Y)=l.det*r.det*coefficient s Y := by
  unfold coefficient; simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  change pair (s i j) (kernel (gauge l r Y.1) (l*Y.2.1 i*r) (l*Y.2.2 j*r))=_
  rw [transformed_kernel,D4CollectiveApolar.scalar_right]

end AdS4CFT3.D4CollectiveSecondColorWard
#print axioms AdS4CFT3.D4CollectiveSecondColorWard.ordered
#print axioms AdS4CFT3.D4CollectiveSecondColorWard.gauge_character
