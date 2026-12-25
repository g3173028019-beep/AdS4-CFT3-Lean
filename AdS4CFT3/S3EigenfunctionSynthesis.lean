import AdS4CFT3.S3SymmetricOperators
/-! # Finite synthesis and intertwining for the true angular eigenfunctions
A shell is synthesized into *actual* differentiable quaternion fields in either
Cartesian spinor or spherical vector polarizations. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Synthesis
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.Angular AdS4CFT3.OneLoop.MatrixModes
open Matrix Complex
abbrev Ix (n l:ℕ):=Fin n × Fin (l+1)
abbrev Fld (n:ℕ):=Fin n→H→ℂ
abbrev CFld (n:ℕ):=Fin n→CC
abbrev Op (n:ℕ):=Fld n→H→Fin n→ℂ
def DO:Op 2:=geometricDirac
def CO:Op 3:=fun A=>geoCurl (fromCart A)
def stdB {n:ℕ} (s k:Fin n):ℂ:=if s=k then 1 else 0
def column {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) (b:Ix n l) : Fld n :=
  fun k q=>B b.1 k*physicalY m b.2 q
def field {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) (v:Ix n l→ℂ) : Fld n :=
  fun k q=>∑b,v b*column B m b k q
def continuousField {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) (v:Ix n l→ℂ) : CFld n :=
  fun k=>∑b,(v b*B b.1 k) • Y l (b.2,m)
theorem field_restrict {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) (v:Ix n l→ℂ) (k:Fin n) (q:S3) :
    field B m v k q.val=continuousField B m v k q := by
  simp [field,column,continuousField,physicalY_restrict,sum_apply,smul_apply,mul_assoc]
theorem py_diff {l:ℕ} (m r:Fin (l+1)) (q:H) : DifferentiableAt ℝ (physicalY m r) q :=
  by
    unfold physicalY weighted
    exact DifferentiableAt.fun_sum fun i _ => (mode_diff 1 (node i) r.val (l-r.val) q).const_mul (weight l m.val i)
theorem field_diff {n l:ℕ} (B:Fin n→Fin n→ℂ) (m:Fin (l+1)) (v:Ix n l→ℂ) (k:Fin n) :
    Differentiable ℝ (field B m v k) := fun q =>
  DifferentiableAt.fun_sum fun b _ => ((py_diff m b.2 q).const_mul _).const_mul _
theorem formal_E_sum {ι:Type*} [Fintype ι] (w:ι→ℂ) (f:ι→H→ℂ) {q:H}
    (hf:∀i,DifferentiableAt ℝ (f i) q) (j:Fin 3) :
    E j (fun p=>∑i,w i*f i p) q=∑i,w i*E j (f i) q := by
  unfold E;rw [fderiv_fun_sum (fun i _ => (hf i).const_mul (w i))]
  simp only [sum_apply];apply Finset.sum_congr rfl;intro i _
  rw [((hf i).hasFDerivAt.const_mul (w i)).fderiv];simp
def opLinear {n:ℕ} (T:Op n) := ∀{ι:Type} [Fintype ι] (w:ι→ℂ) (f:ι→Fld n) {q:H},‖q‖=1→
  (∀i k,DifferentiableAt ℝ (f i k) q)→∀k,
    T (fun j p=>∑i,w i*f i j p) q k=∑i,w i*T (f i) q k
private theorem dirac_components (F:Fld 2) {q:H} (hq:‖q‖=1) : DO F q=
  ![I*E 0 (F 1) q+E 1 (F 1) q+I*E 2 (F 0) q+3/2*F 0 q,
    I*E 0 (F 0) q-E 1 (F 0) q-I*E 2 (F 1) q+3/2*F 1 q] := by
  funext k;fin_cases k <;> simp [DO,geometricDirac,round_spin_connection hq,clif,Fin.sum_univ_three,
    mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply] <;> ring
theorem dirac_linear : opLinear DO := by
  intro ι _ w f q hq hf k
  simp_rw [dirac_components _ hq]
  fin_cases k <;> simp [formal_E_sum _ _ (fun i=>hf i _),Finset.mul_sum,←Finset.sum_neg_distrib,
    ←Finset.sum_add_distrib,←Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring
theorem curl_linear : opLinear CO := by
  intro ι _ w f q hq hf k
  have hn:q≠0:=by intro e;simp [e] at hq
  have hL (j:Fin 3):DifferentiableAt ℝ (fun p=>∑i,w i*f i j p) q:=
    DifferentiableAt.fun_sum fun i _=>(hf i j).const_mul _
  unfold CO;rw [fromCart_curl hn hL]
  simp_rw [fromCart_curl hn (hf _)]
  fin_cases k <;> simp [cartCurl,formal_E_sum _ _ (fun i=>hf i _),Finset.mul_sum,
    ←Finset.sum_neg_distrib,←Finset.sum_add_distrib,←Finset.sum_sub_distrib] <;>
    apply Finset.sum_congr rfl <;> intro i _ <;> ring
def columnLaw {n l:ℕ} (T:Op n) (B:Fin n→Fin n→ℂ) (A:Matrix (Ix n l) (Ix n l) ℂ) :=
  ∀ (m:Fin (l+1)) (b:Ix n l) {q:H},‖q‖=1→∀k,T (column B m b) q k=∑c,A c b*column B m c k q
theorem dirac_column (l:ℕ) : columnLaw DO stdB (diracMatrix l) := by
  intro m b q hq k
  have hc : column stdB m b=spinVec b.1 (physicalY m b.2) := by
    funext a p;rcases b with ⟨s,r⟩;fin_cases s <;> fin_cases a <;> simp [column,stdB,spinVec,up,down]
  rw [hc]
  change geometricDirac (spinVec b.1 (physicalY m b.2)) q k=_
  rw [dirac_on_spectator m b hq]
  rw [Fintype.sum_prod_type]
  simp [column,stdB,ite_mul,mul_ite,Finset.sum_ite_eq']
theorem curl_column (l:ℕ) : columnLaw CO vectorBasis (Vector.curlMatrix l) := by
  intro m b q hq k
  change geoCurl (polarForm b.1 (physicalY m b.2)) q k=_
  rw [curl_on_spectator m b.2 b.1 hq,Fintype.sum_prod_type]
  fin_cases k <;> simp [basisMix,curlRow,column,vectorBasis,Fin.sum_univ_three,
    Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib] <;>
    try ring_nf <;>
    simp [Finset.sum_sub_distrib,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc] <;> ring
theorem field_intertwines {n l:ℕ} {T:Op n} {B:Fin n→Fin n→ℂ} {A:Matrix (Ix n l) (Ix n l) ℂ}
    (hT:opLinear T) (hA:columnLaw T B A) (m:Fin (l+1)) (v:Ix n l→ℂ) {q:H} (hq:‖q‖=1) (k:Fin n) :
    T (field B m v) q k=field B m (A*ᵥv) k q := by
  unfold field
  rw [hT v (column B m) hq (fun b j=>(py_diff m b.2 q).const_mul _) k]
  simp_rw [hA m _ hq k]
  simp only [Finset.mul_sum,mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring
#print axioms dirac_column
#print axioms curl_column
#print axioms field_intertwines
end AdS4CFT3.OneLoop.S3Synthesis
