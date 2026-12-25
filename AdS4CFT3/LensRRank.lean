import AdS4CFT3.LensTraceSplit
import AdS4CFT3.SuperalgebraGenerated
/-! Lower bound for the *geometric field span*, not just its abstract
even Lie algebra: its action on the fixed spinors recovers all independent
skew coordinates. -/
noncomputable section
namespace AdS4CFT3.LensRRank
open LensUnitary InternalKillingBracket KillingSuperalgebra FockSpinMetric BivectorLift
open Orthosymplectic SuperalgebraGenerated Matrix
def core (k : ℕ) (q : ℤ) : Submodule ℝ Map :=
  Submodule.span ℝ (Set.range fun t:Odd (Label k q)×Odd (Label k q)=>physical t.1 t.2)

def basisSpin (k : ℕ) (q : ℤ) (i : Label k q) : RealSpin k q := (coords k q).symm (e i)

def spinM (k : ℕ) (q : ℤ) : Map→ₗ[ℝ]Internal (Label k q) where
  toFun A i j := h (basisSpin k q i).val (liftMap A (basisSpin k q j).val)
  map_add' A B := by ext i j;simp only [map_add,LinearMap.add_apply,Matrix.add_apply,hadd];rfl
  map_smul' t A := by ext i j;simp only [map_smul,LinearMap.smul_apply,Matrix.smul_apply,RingHom.id_apply,smul_eq_mul,hsmul];rfl

theorem spinM_field {k q} (Q P : Odd (Label k q)) : spinM k q (physical Q P)=ri Q P := by
  ext i j
  change h (basisSpin k q i).val (lift (physical Q P) (basisSpin k q j).val) =_
  rw [internal_Dirac_bracket]
  change (∑ s,inner ℝ ((basisSpin k q i).val s) (((coords k q).symm (_ *ᵥ coords k q (basisSpin k q j))).val s))=_
  rw [←metric_coords];simp only [basisSpin,LinearEquiv.apply_symm_apply]
  change e i ⬝ᵥ ((ri Q P) *ᵥ e j)=_
  simp [e,Matrix.mulVec_single]

theorem realizes {k q} (D : Internal (Label k q)) (hD : D.transpose= -D) :
    ∃ A∈core k q,spinM k q A=D := by
  let target := ((core k q).map (spinM k q)).comap (LinearMap.fst ℝ (Internal (Label k q)) GravitinoClifford.RMat)
  have hle : generated (Label k q)≤target := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨Q,P⟩,rfl⟩
    exact ⟨physical Q P,Submodule.subset_span ⟨(Q,P),rfl⟩,spinM_field Q P⟩
  exact hle (all_internal D hD)

abbrev Pairs (n : ℕ) := {a : Fin n×Fin n // a.1<a.2}

def skewFill {n : ℕ} (f : Pairs n→ℝ) : Internal (Fin n) := fun i j =>
  if hij : i < j then f ⟨(i,j),hij⟩ else if hji : j < i then -(f ⟨(j,i),hji⟩) else 0

private theorem fill_skew {n : ℕ} (f : Pairs n→ℝ) :
    (skewFill f : Internal (Fin n)).transpose= -(skewFill f : Internal (Fin n)) := by
  ext i j;change skewFill f j i= -skewFill f i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [skewFill,h,not_lt_of_gt h]
  · simp [skewFill]
  · simp [skewFill,h,not_lt_of_gt h]

def extract (k : ℕ) (q : ℤ) : core k q→ₗ[ℝ](Pairs (N k q)→ℝ) where
  toFun A p := spinM k q A.val p.val.1 p.val.2
  map_add' A B := by funext p;simp
  map_smul' t A := by funext p;simp

theorem extract_onto (k : ℕ) (q : ℤ) : Function.Surjective (extract k q) := by
  intro f;obtain ⟨A,hA,he⟩:=realizes (k:=k) (q:=q) (skewFill f) (fill_skew f)
  refine ⟨⟨A,hA⟩,?_⟩;funext p;change spinM k q A p.val.1 p.val.2=_
  rw [he];simp [skewFill,p.property]

theorem geometric_rank (k : ℕ) (q : ℤ) : Fintype.card (Pairs (N k q)) ≤ Module.finrank ℝ (core k q) := by
  simpa using (extract k q).finrank_le_finrank_of_surjective (extract_onto k q)

theorem rank6 {k : ℕ} (hk : 2<k) : 15≤Module.finrank ℝ (core k 0) := by
  letI : NeZero k:=⟨by omega⟩
  have h:=geometric_rank k 0
  rw [N_standard,if_neg (not_le.mpr hk),show Fintype.card (Pairs 6)=15 by decide] at h
  exact h

theorem rank8 (k : ℕ) [NeZero k] (hk : k≤2) : 28≤Module.finrank ℝ (core k 0) := by
  have h:=geometric_rank k 0
  rw [N_standard,if_pos hk,show Fintype.card (Pairs 8)=28 by decide] at h
  exact h
end AdS4CFT3.LensRRank
#print axioms AdS4CFT3.LensRRank.geometric_rank
