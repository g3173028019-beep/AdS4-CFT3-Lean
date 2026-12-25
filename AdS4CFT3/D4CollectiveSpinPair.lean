import AdS4CFT3.D4CollectiveTransitionCore

/-! # The external-spin ladders at the second occupation

For a three-dimensional internal Goldstino fiber E, the bidegrees of
two occupied generators are (Λ²E, E⊗E, Λ²E). A p↑∧q↓ term contributes
p∧q to the upper or lower equal-spin weight. Raising two down-spins
in a wedge gives p↑∧q↓−q↑∧p↓, with a fixed factor of two after
antisymmetrization. These factors determine the external sl₂ action;
they also prove that the three equal-transition vector channels and
one symmetric channel exhaust the space. All transformations are
algebraic. No unitarity of a local chart transition is imposed.
-/
noncomputable section
namespace AdS4CFT3.D4CollectiveSpinPair
open D4CollectiveTransitionCore (V M cof tensorChange symmetric alternating antisymCoordinates)

abbrev Pair := V × M × V
abbrev Triplet := V × V × V
abbrev Singlet := {s : M // s.transpose=s}

def wedgeMatrix (v : V) : M :=
  !![0,v 2,-v 1; -v 2,0,v 0; v 1,-v 0,0]

theorem wedge_zero : wedgeMatrix 0=0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wedgeMatrix]

theorem coords_zero : antisymCoordinates 0=0 := by
  funext i; simp [antisymCoordinates]

theorem wedge_add (v w : V) : wedgeMatrix (v+w)=wedgeMatrix v+wedgeMatrix w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wedgeMatrix,add_comm]

theorem wedge_smul (c : ℂ) (v : V) : wedgeMatrix (c • v)=c • wedgeMatrix v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wedgeMatrix]

theorem coords_add (s t : M) :
    antisymCoordinates (s+t)=antisymCoordinates s+antisymCoordinates t := by
  funext i; simp only [antisymCoordinates,Matrix.add_apply,Pi.add_apply]; abel

theorem coords_smul (c : ℂ) (t : M) : antisymCoordinates (c • t)=c • antisymCoordinates t := by
  funext i; simp [antisymCoordinates,smul_eq_mul]; ring

theorem coords_wedge (v : V) : antisymCoordinates (wedgeMatrix v)=(2:ℂ) • v := by
  funext i; fin_cases i <;> simp [wedgeMatrix,antisymCoordinates,smul_eq_mul] <;> ring

theorem wedge_coords (t : M) :
    wedgeMatrix ((2:ℂ)⁻¹ • antisymCoordinates t)=alternating t := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wedgeMatrix,antisymCoordinates,alternating,smul_eq_mul] <;> ring

theorem wedge_change (a : M) (v : V) :
    tensorChange a a (wedgeMatrix v)=wedgeMatrix ((cof a).mulVec v) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tensorChange,Matrix.mul_apply,Matrix.mulVec,dotProduct,
      wedgeMatrix,cof,Fin.sum_univ_three] <;> ring

theorem coords_sym (s : Singlet) : antisymCoordinates s.1=0 := by
  funext i; change s.1 (i+1) (i+2)-s.1 (i+2) (i+1)=0
  have h := congrArg (fun (t:M)=>t (i+2) (i+1)) s.2
  exact sub_eq_zero.mpr h

theorem symmetric_of_fixed (s : Singlet) : symmetric s.1=s.1 := by
  rw [symmetric,s.2]; ext i j; simp [smul_eq_mul]; ring

theorem symmetric_wedge (v : V) : symmetric (wedgeMatrix v)=0 := by
  have e : (wedgeMatrix v).transpose= -wedgeMatrix v := by
    ext i j; change wedgeMatrix v j i= -(wedgeMatrix v i j)
    fin_cases i <;> fin_cases j <;> simp [wedgeMatrix]
  rw [symmetric,e,add_neg_cancel,smul_zero]

theorem symmetric_add (a b : M) : symmetric (a+b)=symmetric a+symmetric b := by
  ext i j; simp [symmetric,smul_eq_mul]; ring

def toWeights (p : Pair) : Triplet × Singlet :=
  ((p.1,(2:ℂ)⁻¹ • antisymCoordinates p.2.1,p.2.2),
    ⟨symmetric p.2.1,(D4CollectiveTransitionCore.trans_split p.2.1).1⟩)

def fromWeights (p : Triplet × Singlet) : Pair :=
  (p.1.1,p.2.1+wedgeMatrix p.1.2.1,p.1.2.2)

theorem all_components (p : Pair) : fromWeights (toWeights p)=p := by
  rcases p with ⟨u,t,v⟩
  change (u,symmetric t+wedgeMatrix ((2:ℂ)⁻¹ • antisymCoordinates t),v)=(u,t,v)
  rw [wedge_coords,D4CollectiveTransitionCore.sym_split]

theorem independent (p : Triplet × Singlet) : toWeights (fromWeights p)=p := by
  rcases p with ⟨⟨u,v,w⟩,s⟩
  apply Prod.ext
  · change (u,(2:ℂ)⁻¹ • antisymCoordinates (s.1+wedgeMatrix v),w)=(u,v,w)
    rw [coords_add,coords_sym,zero_add,coords_wedge,inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]
  · apply Subtype.ext
    change symmetric (s.1+wedgeMatrix v)=s.1
    rw [symmetric_add,symmetric_of_fixed,symmetric_wedge,add_zero]

def decomposition : Pair ≃ Triplet × Singlet :=
  ⟨toWeights,fromWeights,all_components,independent⟩

def raise (p : Pair) : Pair := (antisymCoordinates p.2.1,wedgeMatrix p.2.2,0)
def lower (p : Pair) : Pair := (0,wedgeMatrix p.1,antisymCoordinates p.2.1)
def weight (p : Pair) : Pair := ((2:ℂ) • p.1,0,(-2:ℂ) • p.2.2)

theorem comm_raise_lower (p : Pair) : raise (lower p)-lower (raise p)=weight p := by
  rcases p with ⟨u,t,v⟩
  simp [raise,lower,weight,coords_wedge,neg_smul]

theorem comm_weight_raise (p : Pair) : weight (raise p)-raise (weight p)=(2:ℂ) • raise p := by
  rcases p with ⟨u,t,v⟩
  unfold raise weight
  dsimp only [Prod.fst,Prod.snd]
  rw [wedge_smul]
  simp [coords_zero,neg_smul]

theorem comm_weight_lower (p : Pair) : weight (lower p)-lower (weight p)=(-2:ℂ) • lower p := by
  rcases p with ⟨u,t,v⟩
  simp [lower,weight,coords_zero,wedge_smul,neg_smul]

theorem singlet_annihilated (s : Singlet) :
    raise (0,s.1,0)=0 ∧ lower (0,s.1,0)=0 ∧ weight (0,s.1,0)=0 := by
  simp [raise,lower,weight,coords_sym,wedge_zero]

/-- Starting at the bottom equal-spin state gives exactly three states
and the second raised norm is twice the top amplitude. -/
theorem triplet_chain (v : V) :
    raise (0,0,v)=(0,wedgeMatrix v,0) ∧
      raise (raise (0,0,v))=((2:ℂ) • v,0,0) ∧ raise (raise (raise (0,0,v)))=0 := by
  simp [raise,coords_zero,coords_wedge,wedge_zero]

def change (a : M) (p : Pair) : Pair :=
  ((cof a).mulVec p.1,tensorChange a a p.2.1,(cof a).mulVec p.2.2)

/-- The action on the spin index and the change of the moving internal
frame commute, so projecting to triplet/singlet is a global operation. -/
theorem raise_change (a : M) (p : Pair) : raise (change a p)=change a (raise p) := by
  simp [raise,change,D4CollectiveTransitionCore.antisym_action,wedge_change]

theorem lower_change (a : M) (p : Pair) : lower (change a p)=change a (lower p) := by
  simp [lower,change,D4CollectiveTransitionCore.antisym_action,wedge_change]

theorem weights_change (a : M) (p : Pair) :
    (toWeights (change a p)).1 =
      ((cof a).mulVec (toWeights p).1.1,
       (cof a).mulVec (toWeights p).1.2.1,
       (cof a).mulVec (toWeights p).1.2.2) ∧
    (toWeights (change a p)).2.1 = tensorChange a a (toWeights p).2.1 := by
  simp [toWeights,change,D4CollectiveTransitionCore.antisym_action,Matrix.mulVec_smul,
    D4CollectiveTransitionCore.symmetric_stable]

/-- In the D4 application a itself is the cofactor transition of W.
Hence the entire external triplet has internal transition det(A)A,
and the singlet has the symmetric square of cof(A). -/
theorem d4_weights_change (a : M) (p : Pair) :
    (toWeights (change (cof a) p)).1=
      (a.det • a.mulVec (toWeights p).1.1,
       a.det • a.mulVec (toWeights p).1.2.1,
       a.det • a.mulVec (toWeights p).1.2.2) := by
  rw [(weights_change _ _).1,D4CollectiveTransitionCore.cof_twice,Matrix.smul_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec]

end AdS4CFT3.D4CollectiveSpinPair
#print axioms AdS4CFT3.D4CollectiveSpinPair.comm_raise_lower
#print axioms AdS4CFT3.D4CollectiveSpinPair.d4_weights_change
