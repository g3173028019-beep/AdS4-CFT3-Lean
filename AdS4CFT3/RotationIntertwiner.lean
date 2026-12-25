import AdS4CFT3.BoundaryFischer
import AdS4CFT3.PolynomialChain
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Finite spatial rotations on both sides of scalar reconstruction
Real orthogonal matrices act by genuine coordinate substitution on
Cartesian boundary translations and by pullback on the real unit sphere.
The invariant trace operator |P|² Δ_P furnishes spin projectors. -/
namespace AdS4CFT3.RotationIntertwiner
open MvPolynomial Dictionary CartesianHarmonics BoundaryFischer Matrix
open scoped BigOperators
noncomputable section

abbrev O3 := Matrix.orthogonalGroup (Fin 3) ℝ
def coefR : ℝ →+* CPoly := (C : ℂ →+* CPoly).comp Complex.ofRealHom

private theorem rows (A : O3) (i j : Fin 3) :
    ∑ t : Fin 3,A.val i t*A.val j t=if i=j then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j)
    ((Matrix.mem_orthogonalGroup_iff _ _).mp A.property)
  simpa [Matrix.mul_apply,Matrix.one_apply] using h

private theorem cols (A : O3) (i j : Fin 3) :
    ∑ t : Fin 3,A.val t i*A.val t j=if i=j then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j)
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp A.property)
  simpa [Matrix.mul_apply,Matrix.one_apply] using h

private theorem contract {R : Type*} [CommRing R] (a : Fin 3→Fin 3→R)
    (ha : ∀ i j,∑ t,a t i*a t j=if i=j then 1 else 0) (v : Fin 3→Fin 3→R) :
    ∑ t,∑ i,∑ j,(a t i*a t j)*v i j=∑ i,v i i := by
  calc
    _ = ∑ i,∑ t,∑ j,(a t i*a t j)*v i j := Finset.sum_comm
    _ = ∑ i,∑ j,(∑ t,a t i*a t j)*v i j := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by simp [ha,ite_mul,Finset.sum_ite_eq]

private theorem norm_eq {R : Type*} [CommRing R] (a : Fin 3→Fin 3→R)
    (ha : ∀ i j,∑ t,a t i*a t j=if i=j then 1 else 0) (x : Fin 3→R) :
    ∑ t,(∑ j,a t j*x j)^2=∑ j,(x j)^2 := by
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Eq.trans _ (contract a ha (fun i j => x i*x j))
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

def rotatedVar (A : O3) (i : Fin 3) : CPoly := ∑ j,coefR (A.val i j)*X j
def pull (A : O3) : CPoly →ₐ[ℂ] CPoly := aeval (rotatedVar A)

def rotateSphere (A : O3) (x : TwoSphere) : TwoSphere :=
  ⟨fun i => ∑ j,A.val i j*x.val j,(norm_eq A.val (cols A) x.val).trans x.property⟩

theorem pull_sphere (A : O3) (p : CPoly) (x : TwoSphere) :
    restrictSphere (pull A p) x=restrictSphere p (rotateSphere A x) := by
  change aeval (fun j => (x.val j:ℂ)) (aeval (rotatedVar A) p)=
    aeval (fun i => ((∑ j,A.val i j*x.val j:ℝ):ℂ)) p
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => (aeval (fun j => (x.val j:ℂ))) (rotatedVar A i))=
      (fun i => ((∑ j,A.val i j*x.val j:ℝ):ℂ)) := by
    funext i; simp [rotatedVar,coefR]
  rw [h]

private theorem cols_poly (A : O3) (i j : Fin 3) :
    ∑ t,coefR (A.val t i)*coefR (A.val t j)=if i=j then 1 else 0 := by
  simpa [apply_ite] using congrArg coefR (cols A i j)

private theorem rows_poly (A : O3) (i j : Fin 3) :
    ∑ t,coefR (A.val i t)*coefR (A.val j t)=if i=j then 1 else 0 := by
  simpa [apply_ite] using congrArg coefR (rows A i j)

theorem pull_radius (A : O3) : pull A radius=radius := by
  have hr : radius=∑ j : Fin 3, X j^2 := by simp [radius,Fin.sum_univ_three]
  rw [hr,map_sum]; simp only [map_pow,pull,aeval_X,rotatedVar]
  exact norm_eq _ (cols_poly A) _

private theorem derivative_pull (A : O3) (p : CPoly) (t : Fin 3) :
    pderiv t (pull A p)=∑ i,coefR (A.val i t)*pull A (pderiv i p) := by
  rw [pull,ABJM.pderiv_aeval_rule]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp [rotatedVar,coefR,pderiv_X,Pi.single_apply,mul_ite]

theorem pull_laplacian (A : O3) (p : CPoly) :
    AngularCasimir.flatLaplacian (pull A p)=pull A (AngularCasimir.flatLaplacian p) := by
  have d2 (t : Fin 3) : pderiv t (pderiv t (pull A p)) =
      ∑ i,∑ j,(coefR (A.val i t)*coefR (A.val j t))*pull A (pderiv j (pderiv i p)) := by
    rw [derivative_pull,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change pderiv t (C _ * pull A _) = _
    rw [pderiv_C_mul,derivative_pull,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (mul_assoc _ _ _).symm
  unfold AngularCasimir.flatLaplacian
  simp only [d2,map_sum]
  exact contract (fun t i => coefR (A.val i t)) (rows_poly A)
    (fun i j => pull A (pderiv j (pderiv i p)))

#print axioms pull_laplacian

private theorem radius_homogeneous : radius.IsHomogeneous 2 :=
  (((isHomogeneous_X_pow (0:Fin 3) 2).add (isHomogeneous_X_pow 1 2)).add (isHomogeneous_X_pow 2 2))

private theorem dr (i : Fin 3) : pderiv i radius=2*X i := by
  fin_cases i <;> simp [radius,pderiv_X]

private theorem lap_radius (p : CPoly) : AngularCasimir.flatLaplacian (radius*p)=
    6*p+4*(∑ i : Fin 3,X i*pderiv i p)+radius*AngularCasimir.flatLaplacian p := by
  have h (i : Fin 3) : pderiv i (pderiv i (radius*p))=
      2*p+4*X i*pderiv i p+radius*pderiv i (pderiv i p) := by
    have h2 : pderiv i (2:CPoly)=0 := (pderiv i).map_natCast 2
    simp [dr,h2]; ring
  simp only [AngularCasimir.flatLaplacian,h,Fin.sum_univ_three]; ring

/-- The invariant degree-preserving operator |P|²Δ_P. -/
def traceL : Module.End ℂ CPoly where
  toFun p := radius*AngularCasimir.flatLaplacian p
  map_add' p q := by simp [AngularCasimir.flatLaplacian,map_add,Finset.sum_add_distrib,mul_add]
  map_smul' a p := by simp [AngularCasimir.flatLaplacian,Algebra.smul_def,←Finset.mul_sum]; ring

theorem traceL_natural (A : O3) (p : CPoly) : traceL (pull A p)=pull A (traceL p) := by
  change radius*AngularCasimir.flatLaplacian (pull A p)=pull A (radius*AngularCasimir.flatLaplacian p)
  rw [pull_laplacian,map_mul,pull_radius]

def eigen (k l : ℕ) : ℂ := (k:ℂ)*(k+1)-(l:ℂ)*(l+1)

theorem trace_harmonic (h : CPoly) (l : ℕ) (hh : h.IsHomogeneous l)
    (hz : AngularCasimir.flatLaplacian h=0) (n : ℕ) :
    traceL (radius^n*h)=eigen (2*n+l) l • (radius^n*h) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]; change radius*AngularCasimir.flatLaplacian h=_
    simp [hz,eigen]
  | succ n ih =>
    let p := radius^n*h
    have hp : p.IsHomogeneous (2*n+l) := (radius_homogeneous.pow n).mul hh
    have hE := hp.sum_X_mul_pderiv
    change (∑ i : Fin 3,X i*pderiv i p)=(2*n+l) • p at hE
    change radius*AngularCasimir.flatLaplacian p=eigen (2*n+l) l • p at ih
    rw [pow_succ',mul_assoc]
    change radius*AngularCasimir.flatLaplacian (radius*p)=eigen _ _ • (radius*p)
    rw [lap_radius,hE,ih,nsmul_eq_mul]
    simp only [Algebra.smul_def,eigen,map_sub,map_mul,map_add,map_natCast,map_one]
    push_cast; ring

theorem trace_atom (b : Mode) :
    traceL (atom b)=eigen b.level b.spin • atom b :=
  trace_harmonic _ _ (forward_homogeneous (homogeneous_complex _ _ (FullModeBridge.mode_weight_bound b)))
    (cartesian_harmonic_eigenvalue _ _ (FullModeBridge.mode_weight_bound b)).2.1 _

private theorem eigen_injective (k : ℕ) : Function.Injective (eigen k) := by
  intro l j hj
  unfold eigen at hj
  have h : ((l:ℂ)-(j:ℂ))*((l:ℂ)+(j:ℂ)+1)=0 := by linear_combination -hj
  have hpos : (l:ℂ)+(j:ℂ)+1≠0 := by exact_mod_cast (by omega : l+j+1≠0)
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hpos)

/-- Lagrange projector for spin ℓ among the degree-k eigenvalues. -/
def lagrange (k l : ℕ) : Polynomial ℂ :=
  ∏ j ∈ (Finset.range (k+1)).erase l,
    Polynomial.C ((eigen k l-eigen k j)⁻¹)*(Polynomial.X-Polynomial.C (eigen k j))

private theorem eval_lagrange (k l j : ℕ) (hj : j≤k) :
    (lagrange k l).eval (eigen k j) = if j=l then 1 else 0 := by
  classical
  rw [lagrange,Polynomial.eval_prod]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X]
  split_ifs with he
  · subst j
    apply Finset.prod_eq_one
    intro j hj
    exact inv_mul_cancel₀ (sub_ne_zero.mpr ((eigen_injective k).ne (Finset.ne_of_mem_erase hj).symm))
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he,Finset.mem_range.mpr (by omega)⟩)
    simp

def project (k l : ℕ) : Module.End ℂ CPoly := Polynomial.aeval traceL (lagrange k l)

theorem project_atom (b : Mode) (l : ℕ) :
    project b.level l (atom b)=if b.spin=l then atom b else 0 := by
  have h := Module.End.aeval_apply_of_mem_apply_eq_smul (p:=lagrange b.level l) (trace_atom b)
  have hb : b.spin≤b.level := by simp [Mode.level]
  rw [eval_lagrange _ _ _ hb] at h
  simpa [project,ite_smul] using h

#print axioms project_atom

private theorem powers_natural (A : O3) (n : ℕ) (p : CPoly) :
    (traceL^n) (pull A p)=pull A ((traceL^n) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change traceL ((traceL^n) (pull A p))=pull A (traceL ((traceL^n) p))
    rw [ih,traceL_natural]

theorem project_natural (A : O3) (k l : ℕ) (p : CPoly) :
    project k l (pull A p)=pull A (project k l p) := by
  suffices H : ∀ f : Polynomial ℂ,Polynomial.aeval traceL f (pull A p)=pull A (Polynomial.aeval traceL f p) from H _
  intro f
  induction f using Polynomial.induction_on' with
  | add f g ih jh => simp only [map_add,LinearMap.add_apply,ih,jh]
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    change c • ((traceL^n) (pull A p))=pull A (c • ((traceL^n) p))
    rw [powers_natural,map_smul]

theorem restrict_radius (x : TwoSphere) : restrictSphere radius x=1 := by
  have hx : (x.val 0)^2+(x.val 1)^2+(x.val 2)^2=1 := by simpa [Fin.sum_univ_three] using x.property
  change eval (fun j => (x.val j:ℂ)) (X 0^2+X 1^2+X 2^2)=1
  simp; exact_mod_cast hx

theorem restrict_atom (b : Mode) (x : TwoSphere) :
    restrictSphere (atom b) x=FullModeBridge.angular b x := by
  have h := restrict_radius x
  unfold restrictSphere at h
  simp [atom,FullModeBridge.angular,restrictSphere,h]

def envelope {Δ : ℝ} (hΔ : 1/2<Δ) (k l : ℕ) (t ρ : ℝ) : ℂ :=
  GlobalWave.phase (Δ+(k:ℝ)) t * (GlobalWave.radialMode Δ l
    (ModeIndependence.chosen Δ hΔ (radialRepresentative ((k-l)/2) l)) ρ:ℂ)

/-- A single reconstruction operator at global energy Δ+k for all m.
Its spin decomposition uses only the invariant trace operator; it
never measures m or chooses an azimuthal axis. -/
def reconstruct {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) :
    CPoly →ₗ[ℂ] (ℝ→ℝ→TwoSphere→ℂ) where
  toFun p t ρ x := ∑ l∈Finset.range (k+1),envelope hΔ k l t ρ*restrictSphere (project k l p) x
  map_add' p q := by funext t ρ x; simp [restrictSphere,mul_add,Finset.sum_add_distrib]
  map_smul' a p := by
    funext t ρ x
    change (∑ l∈Finset.range (k+1), envelope hΔ k l t ρ*restrictSphere (project k l (a • p)) x)=
      a*(∑ l∈Finset.range (k+1),envelope hΔ k l t ρ*restrictSphere (project k l p) x)
    simp only [map_smul]
    simp [restrictSphere,Algebra.smul_def,Finset.mul_sum,mul_left_comm]

/-- Intertwining with every member of the actual real orthogonal matrix
group, hence in particular all of SO(3), not only the axial subgroup. -/
theorem reconstruct_rotation {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (A : O3) (p : CPoly)
    (t ρ : ℝ) (x : TwoSphere) :
    reconstruct hΔ k (pull A p) t ρ x=reconstruct hΔ k p t ρ (rotateSphere A x) := by
  change (∑ l∈Finset.range (k+1),envelope hΔ k l t ρ*restrictSphere (project k l (pull A p)) x)=
    ∑ l∈Finset.range (k+1),envelope hΔ k l t ρ*restrictSphere (project k l p) (rotateSphere A x)
  simp only [project_natural,pull_sphere]

theorem reconstruct_atom {Δ : ℝ} (hΔ : 1/2<Δ) (b : Mode) :
    reconstruct hΔ b.level (atom b)=ModeIndependence.wave Δ (uniform hΔ) b := by
  funext t ρ x
  change (∑ l∈Finset.range (b.level+1),envelope _ _ _ _ _*restrictSphere (project b.level l (atom b)) x)=_
  simp_rw [project_atom]
  rw [Finset.sum_eq_single b.spin]
  · simp only [restrict_atom,↓reduceIte]
    have he : (b.level-b.spin)/2=b.radial := by unfold Mode.level; omega
    simp [envelope,he,ModeIndependence.wave,GlobalWave.separated,uniform]
  · intro j _ hj; simp [Ne.symm hj,restrictSphere]
  · intro hn; exfalso; apply hn
    exact Finset.mem_range.mpr (by unfold Mode.level; omega)

theorem reconstruct_fischerBulk {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) (p : rawSpan k m) :
    reconstruct hΔ k p.val=(fischerBulk hΔ k m p).val := by
  let a := (atoms_independent k m).linearCombinationEquiv
  let e := LinearEquiv.ofEq (rawSpan k m) (adaptedSpan k m) (fischer_sector k m).symm
  let c := a.symm (e p)
  have he : Finsupp.linearCombination ℂ (fun i => atom (ModeIndependence.indexMode k m i)) c=p.val :=
    congrArg Subtype.val (a.apply_symm_apply (e p))
  change reconstruct hΔ k p.val=Finsupp.linearCombination ℂ (indexedWave hΔ k m) c
  rw [←he,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
  unfold Finsupp.sum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  have hk : (ModeIndependence.indexMode k m i).level=k :=
    (sectorEquiv k m ((sectorEquivFin k m).symm i)).property.1
  congr 1
  simpa only [hk,indexedWave] using reconstruct_atom hΔ (ModeIndependence.indexMode k m i)

#print axioms reconstruct_rotation
#print axioms reconstruct_fischerBulk
end
end AdS4CFT3.RotationIntertwiner

