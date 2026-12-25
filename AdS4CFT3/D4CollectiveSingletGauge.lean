import AdS4CFT3.D4CollectiveSecondWard
import AdS4CFT3.D4CollectiveCurvatureMultiplicity

/-! # The gauge-fixed boundary two-Goldstino singlet symbol

The two-Ward flavor symbol is a symmetric degree-d tensor with
vanishing flavor divergence. The earlier bulk potential parameterizes
the double bivector singlet only *modulo* x⊙v. Here we identify the
unique representative in the divergence-free boundary gauge, via
the actual normalized double divergence. In particular the canonical
section and its inverse are explicit and no appeal to equal ranks
is needed; the zero-flux exceptions are kept outside N=d+2. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveSingletGauge
open MvPolynomial
open D4CollectiveSymmetricCore (F P H)
open D4CollectiveDoubleKoszul (Two divergence potential doubleWedge)
open D4CollectiveSecondWard (leftClosed)
open D4CollectiveCurvatureSpace (space phi phi_sym phi_hom curvature synth synth_value
  normalization normalization_ne reconstruct)
open D4CollectiveCurvatureMultiplicity (phi_add phi_smul phi_injective gauge)

def fixed (d : ℕ) : Submodule ℂ (Fin 10→H d) where
  carrier := {v | leftClosed (phi v)}
  zero_mem' := by
    intro j; apply D4CollectiveDoubleKoszul.div_zero
    intro i
    change (D4CollectiveSymmetricCore.unpack (0:Fin 10→H d) i j).1=0
    fin_cases i <;> fin_cases j <;> rfl
  add_mem' := by
    intro a b ha hb j
    simp only [phi_add,D4CollectiveDoubleKoszul.div_add,ha j,hb j,add_zero]
  smul_mem' := by
    intro c a ha j
    simp only [phi_smul,MvPolynomial.smul_eq_C_mul,D4CollectiveSecondWard.div_multiple,ha j,mul_zero]

def toDouble (d : ℕ) : fixed d →ₗ[ℂ] space (d+2) :=
  (curvature d).comp (fixed d).subtype

theorem in_gauge (d : ℕ) (t : space (d+2)) : synth d t∈fixed d := by
  intro j
  change divergence (fun i=>phi (synth d t) i j)=0
  simp only [synth_value]
  exact D4CollectiveSecondWard.potential_left t.2.alternating j

theorem returned (d : ℕ) (v : fixed d) :
    synth d (toDouble d v)=normalization d • v.1 := by
  apply phi_injective; funext i j
  rw [synth_value,phi_smul]
  change potential (doubleWedge (phi v.1)) i j=_
  rw [D4CollectiveSecondWard.symmetric_recovery (phi_hom v.1) v.2 (phi_sym v.1),
    MvPolynomial.smul_eq_C_mul]
  simp only [normalization,map_mul,map_add,map_natCast,map_ofNat]

theorem injective (d : ℕ) : Function.Injective (toDouble d) := by
  intro a b eq
  have h := congrArg (synth d) eq
  rw [returned,returned] at h
  apply Subtype.ext
  simpa only [inv_smul_smul₀ (normalization_ne d)] using
    congrArg ((normalization d)⁻¹ • ·) h

def extract (d : ℕ) (t : space (d+2)) : fixed d :=
  ⟨(normalization d)⁻¹ • synth d t,(fixed d).smul_mem _ (in_gauge d t)⟩

theorem restored (d : ℕ) (t : space (d+2)) : toDouble d (extract d t)=t := by
  change curvature d ((normalization d)⁻¹ • synth d t)=_
  rw [map_smul,reconstruct,inv_smul_smul₀ (normalization_ne d)]

def equivalence (d : ℕ) : fixed d ≃ₗ[ℂ] space (d+2) where
  toLinearMap := toDouble d
  invFun := extract d
  left_inv v := injective d (restored d _)
  right_inv := restored d

theorem unique_lift (d : ℕ) (t : space (d+2)) :
    ∃! v : Fin 10→H d,leftClosed (phi v) ∧ curvature d v=t := by
  refine ⟨(extract d t).1,⟨(extract d t).2,restored d t⟩,?_⟩
  intro v hv
  exact congrArg Subtype.val (injective d
    (a₁:=⟨v,hv.1⟩) (a₂:=extract d t) (hv.2.trans (restored d t).symm))

/-- Project away exactly the gauge ambiguity x⊙v from an arbitrary
potential without choosing a projective coordinate or inner product. -/
def projection (d : ℕ) : (Fin 10→H d) →ₗ[ℂ] fixed d :=
  (equivalence d).symm.toLinearMap.comp (curvature d)

theorem projected (d : ℕ) (a : Fin 10→H d) :
    curvature d (projection d a).1=curvature d a :=
  (equivalence d).apply_symm_apply _

theorem fixes (d : ℕ) (s : fixed d) : projection d s.1=s :=
  (equivalence d).symm_apply_apply _

theorem idempotent (d : ℕ) (a : Fin 10→H d) : projection d (projection d a).1=projection d a :=
  fixes _ _

theorem exact_residual (d : ℕ) (a : Fin 10→H (d+1)) :
    ∃! v : F→H d, a=(projection (d+1) a).1+gauge d v := by
  have e : a-(projection (d+1) a).1∈LinearMap.ker (curvature (d+1)) := by
    rw [LinearMap.mem_ker]; simp only [map_sub,projected,sub_self]
  rw [← D4CollectiveCurvatureMultiplicity.exact] at e
  obtain ⟨v,hv⟩:=e
  refine ⟨v,?_,?_⟩
  · change a=_; rw [hv]; abel
  · intro w hw; apply D4CollectiveCurvatureMultiplicity.gauge_injective
    rw [hv]; exact eq_sub_of_add_eq' hw.symm

theorem no_degree_zero_redundancy (a : Fin 10→H 0) : (projection 0 a).1=a :=
  D4CollectiveCurvatureMultiplicity.curvature_zero_injective (projected 0 a)

end AdS4CFT3.D4CollectiveSingletGauge
#print axioms AdS4CFT3.D4CollectiveSingletGauge.equivalence
#print axioms AdS4CFT3.D4CollectiveSingletGauge.exact_residual
