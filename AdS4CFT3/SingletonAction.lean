import AdS4CFT3.SingletonQuotient

/-! # Operators on the actual endpoint quotient
The shortened singleton is not merely a list of spherical multiplicities:
the special conformal, momentum, rotation and energy generators are genuine
endomorphisms of its trace quotient. -/
namespace AdS4CFT3.SingletonAction
open MvPolynomial CartesianHarmonics BoundaryFischer BallGenerators BallPBW BallRank BallEquation Singleton SingletonQuotient
noncomputable section
abbrev Q := CPoly ⧸ nullIdeal

def PE (i : Fin 3) : Module.End ℂ CPoly := Algebra.lmul ℂ CPoly (X i)
def KE (Δ : ℂ) (i : Fin 3) : Module.End ℂ CPoly where
  toFun := bdK Δ i
  map_add' p q := by
    change 2*(C Δ*pderiv i (p+q)+E (pderiv i (p+q)))-X i*lap (p+q)=_
    rw [map_add,E_add,lap_add];simp only [bdK,lap];ring
  map_smul' c p := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change 2*(C Δ*pderiv i (C c*p)+E (pderiv i (C c*p)))-X i*lap (C c*p)=C c*bdK Δ i p
    simp only [pderiv_mul,pderiv_C,zero_mul,zero_add,E_C_mul,lap_C,bdK,lap];ring
def DE (Δ : ℂ) : Module.End ℂ CPoly where
  toFun := bdD Δ
  map_add' p q := by simp only [bdD,E_add];ring
  map_smul' c p := by
    rw [Algebra.smul_def,Algebra.smul_def];change bdD Δ (C c*p)=C c*bdD Δ p
    rw [bdD,E_C_mul,bdD];ring
def JE (i j : Fin 3) : Module.End ℂ CPoly where
  toFun := J i j
  map_add' := J_add i j
  map_smul' c p := by rw [Algebra.smul_def,Algebra.smul_def]; exact J_C i j c p

/-- Descend any trace-ideal preserving boundary operator. -/
def descend (T : Module.End ℂ CPoly) (h : ∀ p : CPoly,radius∣T (radius*p)) : Module.End ℂ Q :=
  nullIdeal.mapQ nullIdeal T (by
    intro p hp
    change p∈Ideal.span ({radius}:Set CPoly) at hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    exact Ideal.mem_span_singleton.mpr (h q))

@[simp] theorem descend_mk (T : Module.End ℂ CPoly) (h) (p : CPoly) :
    descend T h (nullIdeal.mkQ p)=nullIdeal.mkQ (T p) := rfl

def mom (i : Fin 3) := descend (PE i) (fun p => ⟨X i*p,P_radius i p⟩)
def special (i : Fin 3) := descend (KE dim i) (((special_preserves_iff dim).mpr rfl) i)
def energy := descend (DE dim) (fun p => ⟨bdD (dim+2) p,D_radius dim p⟩)
def rotation (i j : Fin 3) := descend (JE i j) (fun p => ⟨J i j p,J_radius i j p⟩)


@[simp] theorem mom_mk (i : Fin 3) (p : CPoly) : mom i (nullIdeal.mkQ p)=nullIdeal.mkQ (X i*p) :=
  descend_mk (PE i) _ p
@[simp] theorem special_mk (i : Fin 3) (p : CPoly) : special i (nullIdeal.mkQ p)=nullIdeal.mkQ (bdK dim i p) :=
  descend_mk (KE dim i) _ p
@[simp] theorem energy_mk (p : CPoly) : energy (nullIdeal.mkQ p)=nullIdeal.mkQ (bdD dim p) :=
  descend_mk (DE dim) _ p
@[simp] theorem rotation_mk (i j : Fin 3) (p : CPoly) : rotation i j (nullIdeal.mkQ p)=nullIdeal.mkQ (J i j p) :=
  descend_mk (JE i j) _ p

theorem special_momentum (i j : Fin 3) (v : Q) :
    special i (mom j v)-mom j (special i v)=(if i=j then 2•energy v else 0)-2•rotation i j v := by
  obtain ⟨p,rfl⟩ := nullIdeal.mkQ_surjective v
  simp only [mom_mk,special_mk,energy_mk,rotation_mk,bdK_X,←two_nsmul,map_sub,map_add,map_nsmul]
  by_cases hij : i=j <;> simp only [hij,ite_true,ite_false,map_zero,map_nsmul,two_mul,map_add] <;> abel

/-- All endpoint images of the mass-shell relation P² vanish, even on
non-homogeneous states. -/
theorem trace_constraint (v : Q) :
    mom 0 (mom 0 v)+mom 1 (mom 1 v)+mom 2 (mom 2 v)=0 := by
  obtain ⟨p,rfl⟩ := nullIdeal.mkQ_surjective v
  simp only [mom_mk]
  rw [←map_add,←map_add,show X 0*(X 0*p)+X 1*(X 1*p)+X 2*(X 2*p)=radius*p by unfold radius;ring]
  exact (Submodule.Quotient.mk_eq_zero nullIdeal).mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

#print axioms special_momentum
#print axioms trace_constraint
end
end AdS4CFT3.SingletonAction

