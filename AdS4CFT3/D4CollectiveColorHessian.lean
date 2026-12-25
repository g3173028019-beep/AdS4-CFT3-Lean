import AdS4CFT3.D4CollectiveColorJet

/-! # The nonsingular-and-singular second dibaryon determinant jet

The polarized determinant is multilinear in its color columns. Its
mixed Hessian thus sums *ordered distinct-column* replacements; two
marks in the same column give zero. This is verified as an actual
complex derivative of the first determinant derivative at every
background matrix, not a log-det or inverse-matrix formula. We prove
exchange symmetry, marker bilinearity, polynomial base change, and
the determinant gauge character. The two marker fields represent
the coefficient of two independently ordered Grassmann sources;
fermionic symmetry of a spin/flavor channel is imposed separately. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveColorHessian
open Matrix
open D4CollectiveColorJet (jet by_columns)
variable {R : Type*} [CommRing R]
abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

def columnPair {n : ℕ} (Z U V : Mat n R) (i j : Fin n) : R :=
  if i=j then 0 else ((Z.updateCol i (U.col i)).updateCol j (V.col j)).det

def hessian {n : ℕ} (Z U V : Mat n R) : R := ∑ i,∑ j,columnPair Z U V i j

theorem flip_column {n : ℕ} (Z U V : Mat n R) (i j : Fin n) :
    columnPair Z U V i j=columnPair Z V U j i := by
  by_cases e:i=j
  · subst j; simp [columnPair]
  · rw [columnPair,columnPair,if_neg e,if_neg (Ne.symm e),Matrix.updateCol_comm _ e]

theorem symmetric {n : ℕ} (Z U V : Mat n R) : hessian Z U V=hessian Z V U := by
  unfold hessian; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; exact flip_column _ _ _ _ _

theorem add_right {n : ℕ} (Z U V W : Mat n R) :
    hessian Z U (V+W)=hessian Z U V+hessian Z U W := by
  simp only [hessian,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases e:i=j
  · simp [columnPair,e]
  · simp only [columnPair,if_neg e]
    exact Matrix.det_updateCol_add _ j _ _

theorem scale_right {n : ℕ} (Z U V : Mat n R) (c : R) :
    hessian Z U (c • V)=c*hessian Z U V := by
  simp only [hessian,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases e:i=j
  · simp [columnPair,e]
  · simp only [columnPair,if_neg e]
    exact Matrix.det_updateCol_smul _ j _ _

theorem add_left {n : ℕ} (Z U V W : Mat n R) :
    hessian Z (U+V) W=hessian Z U W+hessian Z V W := by
  rw [symmetric,add_right,symmetric Z W U,symmetric Z W V]

theorem scale_left {n : ℕ} (Z U V : Mat n R) (c : R) :
    hessian Z (c • U) V=c*hessian Z U V := by
  rw [symmetric,scale_right,symmetric Z V]

theorem zero_right {n : ℕ} (Z U : Mat n R) : hessian Z U 0=0 := by
  simpa using scale_right Z U (0:Mat n R) 0

theorem zero_left {n : ℕ} (Z U : Mat n R) : hessian Z 0 U=0 := by rw [symmetric,zero_right]

theorem mapped {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (Z U V : Mat n R) :
    f (hessian Z U V)=hessian (f.mapMatrix Z) (f.mapMatrix U) (f.mapMatrix V) := by
  simp only [hessian,map_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases e : i=j
  · simp [e,columnPair]
  · simp only [columnPair,if_neg e,RingHom.map_det]
    exact congrArg Matrix.det <| by
      change (((Z.updateCol i (U.col i)).updateCol j (V.col j)).map f)=_
      rw [Matrix.map_updateCol,Matrix.map_updateCol]; rfl

theorem row_of_differentiated_minor {n : ℕ} (Z U V : Mat n R) (i : Fin n) :
    jet (Z.updateCol i (U.col i)) (V.updateCol i 0)=∑ j,columnPair Z U V i j := by
  rw [by_columns]
  apply Finset.sum_congr rfl; intro j _
  by_cases e:i=j
  · subst j; rw [columnPair,if_pos rfl]
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro a; simp
  · simp only [columnPair,if_neg e]
    congr 1
    apply congrArg (fun c=>(Z.updateCol i (U.col i)).updateCol j c)
    funext a; exact Matrix.updateCol_ne (Ne.symm e)

theorem vary_untouched {n : ℕ} (Z U V : Mat n ℂ) (s : ℂ) (i : Fin n) :
    (Z+s • V).updateCol i (U.col i)=Z.updateCol i (U.col i)+s • V.updateCol i 0 := by
  apply Matrix.ext; intro a b
  by_cases e:b=i
  · subst b; simp
  · simp [Matrix.updateCol_ne e]

theorem actual {n : ℕ} (Z U V : Mat n ℂ) :
    HasDerivAt (fun s:ℂ=>jet (Z+s • V) U) (hessian Z U V) 0 := by
  have derivative (i : Fin n) : HasDerivAt (fun s:ℂ=>((Z+s • V).updateCol i (U.col i)).det)
      (∑ j,columnPair Z U V i j) 0 := by
    simp only [vary_untouched,← row_of_differentiated_minor]
    exact D4CollectiveColorJet.actual _ _
  simp only [by_columns,hessian]
  exact HasDerivAt.fun_sum (fun i _=>derivative i)

theorem mixed_derivative {n : ℕ} (Z U V : Mat n ℂ) :
    deriv (fun s:ℂ=>deriv (fun t:ℂ=>(Z+s • V+t • U).det) 0) 0=hessian Z U V := by
  have inner (s : ℂ) : deriv (fun t:ℂ=>(Z+s • V+t • U).det) 0=jet (Z+s • V) U :=
    (D4CollectiveColorJet.actual _ _).deriv
  simp only [inner,(actual _ _ _).deriv]

theorem gauge {n : ℕ} (l r Z U V : Mat n ℂ) :
    hessian (l*Z*r) (l*U*r) (l*V*r)=l.det*r.det*hessian Z U V := by
  have eq (s : ℂ) : jet (l*Z*r+s • (l*V*r)) (l*U*r)=l.det*r.det*jet (Z+s • V) U := by
    rw [← D4CollectiveColorJet.cap_covariance l r (Z+s • V) U]
    simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have D:=actual (l*Z*r) (l*U*r) (l*V*r)
  rw [funext eq] at D
  exact D.unique ((actual Z U V).const_mul _)

end AdS4CFT3.D4CollectiveColorHessian
#print axioms AdS4CFT3.D4CollectiveColorHessian.mixed_derivative
#print axioms AdS4CFT3.D4CollectiveColorHessian.gauge
