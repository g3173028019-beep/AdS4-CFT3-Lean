import AdS4CFT3.MonopoleProductOperator
import AdS4CFT3.MonopoleWeyl
/-! A concrete compact 4+7 test: a gauge-coupled complex Dirac probe
on (S²_p × S²_q) × (S⁷/μₖ). All exterior masses, multiplicities,
kernels and Weyl convergence are derived; the general product-η
theorem needs no arbitrary four-dimensional spectral data here. -/
noncomputable section
namespace AdS4CFT3.MonopoleProductData
open MonopoleIndex MonopoleWeakDirac MonopoleWeyl CompactFourKK
open scoped TensorProduct
abbrev Up (p:ℤ):=kernel true (p-1)
abbrev Dn (p:ℤ):=kernel false (p+1)
instance up_finite (p:ℤ):FiniteDimensional ℂ (Up p):=by
  unfold Up;by_cases h:0≤p-1
  · rw [show p-1=((p-1).toNat:ℤ) by omega,up_nonnegative];infer_instance
  · rw [up_negative (by omega)];infer_instance
instance dn_finite (p:ℤ):FiniteDimensional ℂ (Dn p):=by
  unfold Dn;by_cases h:p+1≤0
  · rw [show p+1= -((-(p+1)).toNat:ℤ) by omega,down_nonpositive];infer_instance
  · rw [down_positive (by omega)];infer_instance
/-- Finite tensor products of the *full* chiral kernels. -/
abbrev ZeroPlus (p q:ℤ):=((Up p)⊗[ℂ](Up q))×((Dn p)⊗[ℂ](Dn q))
abbrev ZeroMinus (p q:ℤ):=((Up p)⊗[ℂ](Dn q))×((Dn p)⊗[ℂ](Up q))
theorem dimensions (p q:ℤ):
    Module.finrank ℂ (ZeroPlus p q)=mPlus p*mPlus q+mMinus p*mMinus q ∧
    Module.finrank ℂ (ZeroMinus p q)=mPlus p*mMinus q+mMinus p*mPlus q:=by
  constructor <;>simp [ZeroPlus,ZeroMinus,Module.finrank_prod,mPlus,mMinus]
theorem index (p q:ℤ):(Module.finrank ℂ (ZeroPlus p q):ℤ)-Module.finrank ℂ (ZeroMinus p q)=p*q:=by
  rw [(dimensions p q).1,(dimensions p q).2];push_cast
  calc
    _=((mPlus p:ℤ)-mMinus p)*((mPlus q:ℤ)-mMinus q):=by ring
    _=_:=by rw [chiral_index,chiral_index]
def zeros (p:ℤ):ℕ:=mPlus p+mMinus p
abbrev Label (p q:ℤ):=((Slot p×Slot q)×Fin 2) ⊕ ((Slot p×Fin (zeros q)) ⊕ (Slot q×Fin (zeros p)))
def mu (p q:ℤ) (R T:ℝ):Label p q→ℝ:=
  Sum.elim (fun i=>energy (mass p R i.1.1) (mass q T i.1.2))
    (Sum.elim (fun i=>mass p R i.1) (fun j=>mass q T j.1))
theorem mu_pos (p q:ℤ) {R T:ℝ} (hr:0<R) (ht:0<T) (i:Label p q):0<mu p q R T i:=by
  rcases i with i|i|j
  · exact (pos p hr i.1.1).trans_le (energy_ge_left (pos p hr i.1.1).le)
  · exact pos p hr i.1
  · exact pos q ht j.1
private theorem repeat_sum {ι:Type*} {a:ι→ℝ} (n:ℕ) (h:Summable a) (ha:∀i,0≤a i):Summable fun i:ι×Fin n=>a i.1:=by
  apply (summable_prod_of_nonneg (fun x=>ha x.1)).mpr
  refine ⟨fun _=>(hasSum_fintype _).summable,?_⟩
  simpa [tsum_fintype,nsmul_eq_mul] using h.mul_left (n:ℝ)
set_option maxHeartbeats 900000 in
theorem power_sum (p q:ℤ) {R T x:ℝ} (hr:0<R) (ht:0<T) (hx:4<x):
    Summable (fun i:Label p q=>(1/mu p q R T i)^x):=by
  have a:=repeat_sum 2 (paired p q hr ht hx) (fun i=>Real.rpow_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) _)
  have b:=repeat_sum (zeros q) (sphere p hr (x:=x) (by linarith)) (fun i=>Real.rpow_nonneg (one_div_nonneg.mpr (pos p hr i).le) _)
  have c:=repeat_sum (zeros p) (sphere q ht (x:=x) (by linarith)) (fun i=>Real.rpow_nonneg (one_div_nonneg.mpr (pos q ht i).le) _)
  let f:((Slot p×Slot q)×Fin 2)→ℝ:=fun i=>(1/energy (mass p R i.1.1) (mass q T i.1.2))^x
  let g:(Slot p×Fin (zeros q))→ℝ:=fun i=>(1/mass p R i.1)^x
  let h:(Slot q×Fin (zeros p))→ℝ:=fun i=>(1/mass q T i.1)^x
  have s1:Summable (Sum.elim g h):=Summable.sum _ b c
  have s2:Summable (Sum.elim f (Sum.elim g h)):=Summable.sum _ a s1
  apply s2.congr;intro i;rcases i with i|i|j <;>rfl
def data (p q:ℤ) (R T:ℝ) (hr:0<R) (ht:0<T):CompactFourKK.Data (Label p q) where
  mass:=mu p q R T
  pos:=mu_pos p q hr ht
  summable:=fun _ h=>power_sum p q hr ht h
  zPlus:=Module.finrank ℂ (ZeroPlus p q)
  zMinus:=Module.finrank ℂ (ZeroMinus p q)
theorem data_index (p q:ℤ) {R T:ℝ} (hr:0<R) (ht:0<T):
    chiralIndex (data p q R T hr ht)=p*q:=index p q

def eta (p q:ℤ) {R T:ℝ} (hr:0<R) (ht:0<T) (k:ℕ) [NeZero k] (t:ℤ) (L:ℝ):ℂ→ℂ:=
  productEta (data p q R T hr ht) k t L
theorem eta_factor (p q:ℤ) {R T:ℝ} (hr:0<R) (ht:0<T) (k:ℕ) [NeZero k] (t:ℤ) (L:ℝ) (s:ℂ):
    eta p q hr ht k t L s=(p:ℂ)*q*LensEtaImages.eta k t L s:=by
  rw [eta,productEta,data_index,Int.cast_mul]
theorem phase_factor (p q:ℤ) {R T:ℝ} (hr:0<R) (ht:0<T) (k:ℕ) [NeZero k] (t:ℤ) (L:ℝ):
    Complex.exp (-Complex.I*(Real.pi:ℂ)*eta p q hr ht k t L 0/2)=LensParityPhase.phase k t L^(p*q):=by
  rw [eta,CompactFourKK.phase,data_index]
theorem spin_ratio (p q:ℤ) {R T:ℝ} (hr:0<R) (ht:0<T) (m:ℕ) [NeZero m] (L:ℝ):
    Complex.exp (-Complex.I*(Real.pi:ℂ)*eta p q hr ht (2*m) m L 0/2) /
    Complex.exp (-Complex.I*(Real.pi:ℂ)*eta p q hr ht (2*m) 0 L 0/2)=
    Complex.exp (-(Real.pi:ℂ)*Complex.I*(p:ℂ)*q*(m:ℂ)*((m:ℂ)^2+2)/48):=by
  rw [phase_factor,phase_factor,←div_zpow,LensParityPhase.relative,←Complex.exp_int_mul];congr 1;push_cast;ring
theorem real_projective_test (p q:ℤ) {R T:ℝ} (hr:0<R) (ht:0<T) (L:ℝ):
    Complex.exp (-Complex.I*(Real.pi:ℂ)*eta p q hr ht 2 0 L 0/2)=Complex.exp ((Real.pi:ℂ)*Complex.I*(p:ℂ)*q/32) ∧
    Complex.exp (-Complex.I*(Real.pi:ℂ)*eta p q hr ht 2 1 L 0/2)=Complex.exp (-(Real.pi:ℂ)*Complex.I*(p:ℂ)*q/32):=by
  rw [phase_factor,phase_factor,(LensParityPhase.projective_seven L).1,(LensParityPhase.projective_seven L).2,←Complex.exp_int_mul,←Complex.exp_int_mul]
  constructor <;>congr 1 <;>push_cast <;>ring
end AdS4CFT3.MonopoleProductData
#print axioms AdS4CFT3.MonopoleProductData.power_sum
#print axioms AdS4CFT3.MonopoleProductData.real_projective_test
