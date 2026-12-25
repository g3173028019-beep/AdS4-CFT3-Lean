import AdS4CFT3.BallGenerators
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Cyclic compact-picture scalar conformal map
Integer-indexed coefficient families embed finite polynomial energy
states. Commuting AdS raising operators allow *actual polynomial
functional calculus*; application to the scalar primary defines the
boundary PBW map without assuming an intertwiner or its coefficients.
The resulting states have finite, nonnegative energy grades. -/
namespace AdS4CFT3.BallPBW
open MvPolynomial CartesianHarmonics BallGenerators
open scoped BigOperators
noncomputable section

abbrev G := ℤ→CPoly

def U (Δ : ℂ) (i : Fin 3) : Module.End ℂ G where
  toFun f n := raise Δ ((n-1:ℤ):ℂ) i (f (n-1))
  map_add' f g := by funext n; exact raise_add _ _ _ _ _
  map_smul' a f := by
    funext n
    change raise Δ ((n-1:ℤ):ℂ) i (a • f (n-1))=a • raise Δ ((n-1:ℤ):ℂ) i (f (n-1))
    rw [Algebra.smul_def,Algebra.smul_def]; exact raise_C _ _ _ _ _
def L (i : Fin 3) : Module.End ℂ G where
  toFun f n := lower ((n+1:ℤ):ℂ) i (f (n+1))
  map_add' f g := by funext n; exact lower_add _ _ _ _
  map_smul' a f := by
    funext n
    change lower ((n+1:ℤ):ℂ) i (a • f (n+1))=a • lower ((n+1:ℤ):ℂ) i (f (n+1))
    rw [Algebra.smul_def,Algebra.smul_def]; exact lower_C _ _ _ _
def energy (Δ : ℂ) : Module.End ℂ G where
  toFun f n := C (Δ+(n:ℂ))*f n
  map_add' f g := by funext n; exact mul_add _ _ _
  map_smul' a f := by funext n; change _*(a • f n)=a • (_*f n); simp [Algebra.smul_def,mul_left_comm]
def rotation (i j : Fin 3) : Module.End ℂ G where
  toFun f n := J i j (f n)
  map_add' f g := by funext n; exact J_add _ _ _ _
  map_smul' a f := by
    funext n
    change J i j (a • f n)=a • J i j (f n)
    rw [Algebra.smul_def,Algebra.smul_def]; exact J_C _ _ _ _

theorem U_commute (Δ : ℂ) (i j : Fin 3) : Commute (U Δ i) (U Δ j) := by
  apply LinearMap.ext; intro f; funext n
  change raise Δ ((n-1:ℤ):ℂ) i (raise Δ ((n-1-1:ℤ):ℂ) j (f (n-1-1)))=_
  have h := raising_commute Δ ((n-1-1:ℤ):ℂ) i j (f (n-1-1))
  have hn : ((n-1-1:ℤ):ℂ)+1=((n-1:ℤ):ℂ) := by push_cast; ring
  rw [hn] at h; exact h

private abbrev upAlgebra (Δ : ℂ) := Algebra.adjoin ℂ (Set.range (U Δ))

private abbrev commAlg (Δ : ℂ) : CommRing (upAlgebra Δ) :=
  { (inferInstance : Ring (upAlgebra Δ)) with
    mul_comm := fun x y => by
      let H := Algebra.isMulCommutative_adjoin ℂ (s:=Set.range (U Δ))
        (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact U_commute Δ i j)
      exact H.is_comm.comm x y }

def action (Δ : ℂ) : CPoly →ₐ[ℂ] Module.End ℂ G := by
  letI := commAlg Δ
  let v : Fin 3→upAlgebra Δ := fun i => ⟨U Δ i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  exact (upAlgebra Δ).val.comp (aeval (R:=ℂ) v)

theorem action_X (Δ : ℂ) (i : Fin 3) : action Δ (X i)=U Δ i := by
  unfold action; simp

def vacuum : G := fun n => if n=0 then 1 else 0

def embed (Δ : ℂ) : CPoly →ₗ[ℂ] G where
  toFun p := action Δ p vacuum
  map_add' p q := by simp
  map_smul' a p := by simp

theorem embed_X (Δ : ℂ) (d : Fin 3) (p : CPoly) : embed Δ (X d*p)=U Δ d (embed Δ p) := by
  change action Δ (X d*p) vacuum=_
  rw [map_mul,action_X]; rfl

theorem embed_C (Δ a : ℂ) : embed Δ (C a)=a • vacuum := by
  change action Δ (algebraMap ℂ CPoly a) vacuum=_
  rw [AlgHom.commutes,Module.algebraMap_end_apply]

theorem LU (Δ : ℂ) (i j : Fin 3) (f : G) :
    L i (U Δ j f)=U Δ j (L i f)+(if i=j then (2:ℂ) • energy Δ f else 0)-(2:ℂ) • rotation i j f := by
  funext n
  change lower ((n+1:ℤ):ℂ) i (raise Δ ((n+1-1:ℤ):ℂ) j (f (n+1-1)))=
    raise Δ ((n-1:ℤ):ℂ) j (lower ((n-1+1:ℤ):ℂ) i (f (n-1+1)))+_ - _
  simp only [add_sub_cancel_right,sub_add_cancel,Int.cast_add,Int.cast_sub,Int.cast_one]
  have h := lower_raise Δ (n:ℂ) i j (f n)
  by_cases hij : i=j <;> simp only [hij,↓reduceIte,Pi.smul_apply] at h ⊢ <;>
    simp only [energy,rotation,LinearMap.coe_mk,AddHom.coe_mk,Algebra.smul_def,map_mul,map_ofNat,
      Pi.zero_apply] at * <;> linear_combination h

theorem energy_U (Δ : ℂ) (i : Fin 3) (f : G) :
    energy Δ (U Δ i f)=U Δ i (energy Δ f)+U Δ i f := by
  funext n
  change C (Δ+(n:ℂ))*raise Δ ((n-1:ℤ):ℂ) i (f (n-1))=
    raise Δ ((n-1:ℤ):ℂ) i (C (Δ+((n-1:ℤ):ℂ))*f (n-1))+_
  rw [raise_C]
  change _ = _ + raise Δ ((n-1:ℤ):ℂ) i (f (n-1))
  simp [map_add,map_sub]; ring

theorem rotation_U (Δ : ℂ) (i j d : Fin 3) (f : G) :
    rotation i j (U Δ d f)=U Δ d (rotation i j f)+(if j=d then U Δ i f else 0)-
      (if i=d then U Δ j f else 0) := by
  funext n
  have h := rotation_raise Δ ((n-1:ℤ):ℂ) i j d (f (n-1))
  by_cases hj : j=d <;> by_cases hi : i=d <;> simp only [hi,hj,↓reduceIte,delta,one_mul,
    zero_mul,sub_zero,add_zero] at h ⊢ <;> exact h

#print axioms embed_X
#print axioms LU

theorem vac_L (i : Fin 3) : L i vacuum=0 := by
  funext n
  change lower ((n+1:ℤ):ℂ) i ((if n+1=0 then (1:CPoly) else 0))=0
  by_cases h : n+1=0
  · simp [h,lower,E]
  · simp [h,lower,E]
theorem vac_J (i j : Fin 3) : rotation i j vacuum=0 := by
  funext n
  change J i j ((if n=0 then (1:CPoly) else 0))=0
  by_cases h : n=0
  · subst n; simp [J,AngularCasimir.planeRotation]
  · simp [h,J,AngularCasimir.planeRotation]
theorem vac_E (Δ : ℂ) : energy Δ vacuum=Δ • vacuum := by
  funext n
  change C (Δ+(n:ℂ))*(if n=0 then (1:CPoly) else 0)=Δ • (if n=0 then (1:CPoly) else 0)
  by_cases h : n=0
  · subst n; simp [Algebra.smul_def]
  · simp [h,Algebra.smul_def]

def bdD (Δ : ℂ) (p : CPoly) := C Δ*p+E p
def bdK (Δ : ℂ) (i : Fin 3) (p : CPoly) : CPoly :=
  2*(C Δ*pderiv i p+E (pderiv i p))-X i*AngularCasimir.flatLaplacian p

theorem bdD_X (Δ : ℂ) (i : Fin 3) (p : CPoly) :
    bdD Δ (X i*p)=X i*bdD Δ p+X i*p := by simp only [bdD,E_X_mul]; ring

theorem lap_X (i : Fin 3) (p : CPoly) :
    AngularCasimir.flatLaplacian (X i*p)=2*pderiv i p+X i*AngularCasimir.flatLaplacian p := by
  have h (j : Fin 3) : pderiv j (pderiv j (X i*p))=
      (if j=i then 2*pderiv i p else 0)+X i*pderiv j (pderiv j p) := by
    by_cases he : i=j
    · subst j; simp [two_mul,add_assoc,add_comm]
    · simp [he,Ne.symm he]
  unfold AngularCasimir.flatLaplacian
  simp only [h,Finset.sum_add_distrib,←Finset.mul_sum]
  simp

theorem bdK_X (Δ : ℂ) (i j : Fin 3) (p : CPoly) :
    bdK Δ i (X j*p)=X j*bdK Δ i p+(if i=j then 2*bdD Δ p else 0)-2*J i j p := by
  by_cases hi : i=j
  · subst j
    rw [bdK,lap_X,pderiv_mul,pderiv_X_self,one_mul,E_add,E_X_mul]
    simp only [bdK,bdD,J,AngularCasimir.planeRotation,↓reduceIte]; ring
  · rw [bdK,lap_X,pderiv_mul,pderiv_X_of_ne (Ne.symm hi),zero_mul,zero_add,E_X_mul]
    simp only [bdK,J,AngularCasimir.planeRotation,hi,↓reduceIte]; ring

theorem bdJ_X (i j d : Fin 3) (p : CPoly) :
    J i j (X d*p)=X d*J i j p+(if j=d then X i*p else 0)-(if i=d then X j*p else 0) := by
  rw [J_X,delta,delta]; split_ifs <;> ring

theorem embed_C_mul (Δ a : ℂ) (p : CPoly) : embed Δ (C a*p)=a • embed Δ p := by
  rw [C_mul',map_smul]

/-- Every finite PBW state transforms under the concrete infinitesimal
spatial rotations, not just its Casimir or axial eigenvalue. -/
theorem J_intertwine (Δ : ℂ) (i j : Fin 3) (p : CPoly) :
    rotation i j (embed Δ p)=embed Δ (J i j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed_C,map_smul,vac_J,J,AngularCasimir.planeRotation]
  | add p q hp hq => rw [map_add,map_add,hp,hq,J_add,map_add]
  | mul_X p d hp =>
    rw [mul_comm p,embed_X,rotation_U,hp,bdJ_X,map_sub,map_add,embed_X]
    split_ifs <;> simp [embed_X]

/-- Compact energy acts by Δ plus the boundary polynomial Euler degree. -/
theorem D_intertwine (Δ : ℂ) (p : CPoly) :
    energy Δ (embed Δ p)=embed Δ (bdD Δ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h : bdD Δ (C c)=C (Δ*c) := by simp [bdD,E,map_mul]
    rw [embed_C,map_smul,vac_E,h,embed_C,smul_smul,mul_comm]
  | add p q hp hq =>
    have h : bdD Δ (p+q)=bdD Δ p+bdD Δ q := by simp [bdD,mul_add,E_add]; ring
    rw [map_add,map_add,hp,hq,h,map_add]
  | mul_X p d hp => rw [mul_comm p,embed_X,energy_U,hp,bdD_X,map_add,embed_X,embed_X]

/-- Full noncompact lowering intertwining of the actual cyclic map,
not an assumption on or fit to low levels. -/
theorem K_intertwine (Δ : ℂ) (i : Fin 3) (p : CPoly) :
    L i (embed Δ p)=embed Δ (bdK Δ i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [embed_C,bdK,AngularCasimir.flatLaplacian,E,vac_L]
  | add p q hp hq =>
    have h : bdK Δ i (p+q)=bdK Δ i p+bdK Δ i q := by
      simp [bdK,AngularCasimir.flatLaplacian,map_add,E_add,mul_add,Finset.sum_add_distrib]; ring
    rw [map_add,map_add,hp,hq,h,map_add]
  | mul_X p d hp =>
    rw [mul_comm p,embed_X,LU,hp,D_intertwine,J_intertwine,bdK_X,map_sub,map_add,embed_X]
    have h (q : CPoly) : embed Δ (2*q)=(2:ℂ) • embed Δ q := by
      rw [←show C (2:ℂ)=(2:CPoly) from map_ofNat _ _,embed_C_mul]
    by_cases hi : i=d <;> simp only [hi,↓reduceIte,h,map_zero]

#print axioms J_intertwine
#print axioms D_intertwine
#print axioms K_intertwine
end
end AdS4CFT3.BallPBW

