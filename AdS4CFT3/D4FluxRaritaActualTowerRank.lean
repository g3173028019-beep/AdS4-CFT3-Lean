import AdS4CFT3.D4FluxRaritaActualMonogenicRank
import AdS4CFT3.D4FluxRaritaExactPolynomialMultiplicity
import AdS4CFT3.D4FluxRaritaHomogeneousSphereRestriction

/-! # Exact chiral ranks of the actual real-sphere polynomial families

The ordinary monogenic rank is now in the same actual Fock polynomial
system, by the homogeneous shell count and the finite Dirac primitive.
No separate assumption relating two different polynomial realizations
is needed. The injective restriction theorem transfers the
transverse chiral kernel to the physical sphere without loss of
dimension. The standard smooth completeness of the spherical
harmonic expansion is not asserted here. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaActualTowerRank
open D4FluxRaritaActualPolynomialOps
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaActualMonogenicRank (monogenic_rank)
open D4FluxRaritaChiralKernelRank
open D4FluxRaritaPolynomialGrades (hom mono)
open D4FluxRaritaExactPolynomialMultiplicity
open D4FluxRaritaHomogeneousSphereRestriction
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)

theorem choose6 (p:ℕ):((8*(p+6).choose 6:ℕ):ℚ)=spinorRank p:=by
  have H:=Nat.descFactorial_eq_factorial_mul_choose (p+6) 6
  have E:(p+6).descFactorial 6=(p+1)*(p+2)*(p+3)*(p+4)*(p+5)*(p+6):=by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,
      show p+6-5=p+1 by omega,show p+6-4=p+2 by omega,
      show p+6-3=p+3 by omega,show p+6-2=p+4 by omega,
      show p+6-1=p+5 by omega,Nat.sub_zero,mul_one]
    ring
  rw [E] at H
  have Q:=congrArg (fun n:ℕ=>(n:ℚ)) H
  push_cast at Q ⊢
  norm_num [Nat.factorial] at Q
  unfold spinorRank
  linarith

abbrev Kernel (p:ℕ) (b:Bool):=LinearMap.ker (chiralTangent grading b (p:ℂ))
theorem kernel_rank {p:ℕ} (hp:0<p) (b:Bool):
    (Module.finrank ℂ (Kernel p b):ℚ)=transverseRank p:=by
  have plus:((p+1:ℕ):ℂ)=(p:ℂ)+1:=by push_cast;rfl
  have minus:((p-1:ℕ):ℂ)=(p:ℂ)-1:=by push_cast [show 1≤p by omega];rfl
  haveI :FiniteDimensional ℂ (CM grading b ((p:ℂ)+1)):=by
    rw [←plus];infer_instance
  haveI :FiniteDimensional ℂ (CM grading b ((p:ℂ)-1)):=by
    rw [←minus];infer_instance
  apply rank_from_ordinary grading b p
  · rw [monogenic_rank,choose6]
  · rw [←plus,monogenic_rank,choose6];push_cast;rfl
  · rw [monogenic_rank,choose6]
  · rw [←minus,monogenic_rank,choose6];push_cast [show 1≤p by omega];rfl

abbrev Spin:=Bool→Ket→ℂ
def valueMap (p:ℕ) (b:Bool):Kernel p b→ₗ[ℂ] (Sphere→Axis→Spin) where
  toFun w n a:=value (complexify n.1) ((w.1 a).1)
  map_add' w v:=by
    funext n a
    simp only [Submodule.coe_add,Pi.add_apply,value_add]
  map_smul' r w:=by
    funext n a
    simp only [Submodule.coe_smul,Pi.smul_apply,value_smul,RingHom.id_apply]
theorem valueMap_inj (p:ℕ) (b:Bool):Function.Injective (valueMap p b):=by
  intro w v H
  apply Subtype.ext
  funext a
  apply Subtype.ext
  apply field_injective p
    (((CM_mem grading b (p:ℂ) _).mp (w.1 a).2).1.1)
    (((CM_mem grading b (p:ℂ) _).mp (v.1 a).2).1.1)
  intro n
  exact congrFun (congrFun H n) a
theorem field_rank {p:ℕ} (hp:0<p) (b:Bool):
    (Module.finrank ℂ (LinearMap.range (valueMap p b)):ℚ)=transverseRank p:=by
  rw [LinearMap.finrank_range_of_inj (valueMap_inj p b),kernel_rank hp]
end AdS4CFT3.D4FluxRaritaActualTowerRank
#print axioms AdS4CFT3.D4FluxRaritaActualTowerRank.field_rank
