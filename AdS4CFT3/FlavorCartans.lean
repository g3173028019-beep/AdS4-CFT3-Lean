import AdS4CFT3.ProtectedCartan
/-! The full Cartan of geometric SU(4) for the standard lens spin structure.
At k>2 the three orthogonal Majorana two-planes exhaust the six Killing
spinors. These are computed spin weights, not a chosen abstract relabelling. -/
noncomputable section
namespace AdS4CFT3.FlavorCartans
open HopfClifford HopfSpinCover HopfMajorana BivectorLift TrialityTable SphereSpinConnection
open FockSpinMetric KillingSuperalgebra LensUnitary SpinTriality InternalKillingBracket
open Orthosymplectic BPSSquares Matrix
open scoped ComplexConjugate
abbrev A := Fin 3
def lo : A→State := ![{0,1},{0,2},{0,3}]
def hi (a : A) : State := (lo a)ᶜ
def zsign (a : A) (j : Slot) : ℤ := if j∈lo a then 1 else -1
def rate (a : A) (j : Slot) : ℝ := (zsign a j:ℝ)/2
def orbital (a : A) : Map := ∑ j,rate a j • BivectorLift.generator (SpinCartan.planeId j)
private theorem lh : ∀ a, lo a≠hi a := by decide
private theorem cards : ∀ a, (lo a).card=2 ∧ (hi a).card=2 := by decide
private theorem cmp : ∀ a (s:State), (sᶜ=lo a ↔ s=hi a) ∧ (sᶜ=hi a ↔ s=lo a) := by decide
private theorem signs : ∀ a,dualSign (hi a)=dualSign (lo a) ∧ dualSign (lo a)*dualSign (lo a)=1 := by decide
private theorem hcompl (a : A) : (hi a)ᶜ=lo a := compl_compl _
def ε (a : A) : ℂ := (dualSign (lo a):ℂ)
@[simp] theorem e_real (a : A) : conj (ε a)=ε a := by simp [ε]
private theorem esq (a : A) : ε a*ε a=1 := by unfold ε;exact_mod_cast (signs a).2

private theorem checked_weights : ∀ a (s:State),Even s.card →
    ∑ j,zsign a j*occupancy j s=if s=lo a then (-4:ℤ) else if s=hi a then 4 else 0 := by decide

private theorem lift_formula (a : A) (v : Spinor) (s : State) :
    lift (orbital a) v s=(Complex.I/4*v s)*∑ j,(zsign a j:ℂ)*(occupancy j s:ℂ) := by
  change liftMap (∑ j,rate a j • BivectorLift.generator (SpinCartan.planeId j)) v s=_
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,
    Pi.smul_apply,show ∀ j,liftMap (BivectorLift.generator (SpinCartan.planeId j))=(1/2:ℂ) • bivector j from SpinCartan.basicLift,Complex.real_smul,smul_eq_mul,bivector_action,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;simp only [rate,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_intCast];ring

theorem action (a : A) (v : Spinor) (hv : chirality v=v) (s:State) :
    lift (orbital a) v s=(if s=lo a then -Complex.I else if s=hi a then Complex.I else 0)*v s := by
  rw [lift_formula]
  by_cases hs:Even s.card
  · have hh:=congrArg (fun z:ℤ=>(z:ℂ)) (checked_weights a s hs)
    push_cast at hh;rw [hh];split_ifs <;> norm_num <;> ring
  · have h:=congrFun hv s;rw [chirality_action,if_neg hs,neg_one_mul] at h
    have hz:v s=0:=by linear_combination -(1/2:ℂ)*h
    simp [hz]

def pair (a : A) (z : ℂ) (s : State) : ℂ :=
  if s=lo a then z else if s=hi a then ε a*conj z else 0

theorem pair_mem (k : ℕ) (a : A) (z : ℂ) : pair a z∈majorana (fixedChiral k 0) := by
  rw [majorana_iff,mem_fixed];refine ⟨⟨?_,?_⟩,?_⟩
  · funext s;rw [chirality_action];by_cases hl:s=lo a
    · subst s;simp [(cards a).1]
    · by_cases hh:s=hi a
      · subst s;simp [(cards a).2]
      · simp [pair,hl,hh]
  · intro g;funext s;change (g.val:ℂ)^0*((g.val:ℂ)^HopfClifford.weight s*pair a z s)=_
    by_cases hl:s=lo a
    · subst s;simp [HopfClifford.weight,(cards a).1]
    · by_cases hh:s=hi a
      · subst s;simp [HopfClifford.weight,(cards a).2]
      · simp [pair,hl,hh]
  · funext s;change (dualSign s:ℂ)*conj (pair a z sᶜ)=pair a z s
    by_cases hl:s=lo a
    · subst s;change ε a*conj (pair a z (hi a))=_
      simp [pair,lh a,Ne.symm (lh a),←mul_assoc,esq]
    · by_cases hh:s=hi a
      · subst s;simp [pair,hcompl,(signs a).1,Ne.symm (lh a),ε]
      · simp [pair,(cmp a s).1,(cmp a s).2,hl,hh]

theorem high_coord (a : A) (v : Spinor) (hv : HopfMajorana.charge v=v) :
    v (hi a)=ε a*conj (v (lo a)) := by
  have he:=congrFun hv (hi a)
  change (dualSign (hi a):ℂ)*conj (v (hi a)ᶜ)=_ at he
  rw [hcompl,(signs a).1] at he;exact he.symm

theorem pair_metric (a : A) (z : ℂ) (v : Spinor) (hv : HopfMajorana.charge v=v) :
    h (pair a z) v=2*(conj z*v (lo a)).re := by
  rw [h_eq];have ht:hc (pair a z) v=conj z*v (lo a)+z*conj (v (lo a)) := by
    unfold hc
    have re (s:State) : conj (pair a z s)*v s=
        (if s=lo a then conj z*v s else 0)+(if s=hi a then ε a*z*v s else 0) := by
      by_cases hl:s=lo a
      · subst s;simp [pair,lh a]
      · by_cases hh:s=hi a <;> simp [pair,hh,hl,Ne.symm (lh a)]
    simp only [re,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,high_coord a v hv]
    rw [show ε a*z*(ε a*conj (v (lo a)))=(ε a*ε a)*(z*conj (v (lo a))) by ring,esq,one_mul]
  rw [ht];simp [Complex.mul_re];ring

def spin (k : ℕ) (a : A) (z : ℂ) : RealSpin k 0 := SpinCartan.c • (⟨pair a z,pair_mem k a z⟩:RealSpin k 0)
def first (k : ℕ) (a : A) := spin k a 1
def second (k : ℕ) (a : A) := spin k a Complex.I
def basis (k : ℕ) (a : A) : Frame (Label k 0) := ![coords k 0 (first k a),coords k 0 (second k a)]

theorem pair_coords (k : ℕ) (a : A) (w : RealSpin k 0) :
    h (first k a).val w.val=2*SpinCartan.c*(w.val (lo a)).re ∧
    h (second k a).val w.val=2*SpinCartan.c*(w.val (lo a)).im := by
  have e (z : ℂ) : h (SpinCartan.c • pair a z) w.val=SpinCartan.c*(2*(conj z*w.val (lo a)).re) := by
    rw [h_comm,hsmul,h_comm,pair_metric a z _ (fixed_realWeyl w).2]
  constructor
  · change h (SpinCartan.c • pair a 1) w.val=_
    rw [e];simp;ring
  · change h (SpinCartan.c • pair a Complex.I) w.val=_
    rw [e];simp [Complex.mul_re];ring

theorem orthonormal (k : ℕ) (a : A) : basis k a*(basis k a).transpose=1 := by
  have mm (u v : RealSpin k 0) : (∑ i,coords k 0 u i*coords k 0 v i)=h u.val v.val:=metric_coords _ _ _ _
  have e:=pair_coords k a (first k a);have f:=pair_coords k a (second k a)
  have l₁:(first k a).val (lo a)=(SpinCartan.c:ℂ):=by simp [first,spin,pair,Complex.real_smul]
  have l₂:(second k a).val (lo a)=(SpinCartan.c:ℂ)*Complex.I:=by simp [second,spin,pair,Complex.real_smul]
  rw [l₁] at e;rw [l₂] at f
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.mul_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one,SpinCartan.c_square] at e f
  ext i j;rw [Matrix.mul_apply];simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [basis,Matrix.one_apply,mm,e.1,e.2,f.1,f.2]

theorem orthogonal (k : ℕ) (a b : A) (hab : a≠b) : basis k a*(basis k b).transpose=0 := by
  have hd:∀ a b:A,a≠b→lo a≠lo b ∧ lo a≠hi b := by decide
  have l₁:(first k b).val (lo a)=0:=by simp [first,spin,pair,(hd a b hab).1,(hd a b hab).2]
  have l₂:(second k b).val (lo a)=0:=by simp [second,spin,pair,(hd a b hab).1,(hd a b hab).2]
  have e:=pair_coords k a (first k b);have f:=pair_coords k a (second k b)
  rw [l₁] at e;rw [l₂] at f;simp at e f
  have mm (u v : RealSpin k 0) : (∑ i,coords k 0 u i*coords k 0 v i)=h u.val v.val:=metric_coords _ _ _ _
  ext i j;rw [Matrix.mul_apply];simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [basis,mm,e.1,e.2,f.1,f.2]

end AdS4CFT3.FlavorCartans
#print axioms AdS4CFT3.FlavorCartans.orthogonal
