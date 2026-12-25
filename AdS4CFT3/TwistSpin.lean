import AdS4CFT3.TwistContact

/-! # Nonzero, exchange parity, and actual rotation weights of contact primaries
All eigen-equations are on the actual algebraic two-particle tensor.
The pointwise contact zero thus does not arise from using a zero ket. -/
namespace AdS4CFT3.TwistSpin
open CartesianHarmonics TwistBasis TwistContact BallGenerators MvPolynomial
open scoped BigOperators TensorProduct
noncomputable section

def ev (x y : Fin 3→ℂ) : Pair →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    (TensorProduct.map (aeval x).toLinearMap (aeval y).toLinearMap)

theorem ev_basis (x y : Fin 3→ℂ) (Δ : ℝ) (k m : ℕ) :
    ev x y (basisPair Δ k m)=aeval x (Q Δ k)*aeval y (Q Δ m) := by
  simp [ev,basisPair]

def axial : Fin 3→ℂ := ![1,0,0]
theorem eval_u : aeval (0:Fin 3→ℂ) u=0 ∧ aeval axial u=1 := by simp [u,forward,forwardVar,axial]
theorem ev_nonzero {Δ : ℝ} (hΔ : 0<Δ) (l : ℕ) :
    ev 0 axial (ket Δ l)=1/(amp0 Δ l:ℂ) := by
  unfold ket;rw [map_sum,Finset.sum_eq_single 0]
  · simp only [map_smul,ev_basis,Q,map_pow,eval_u.1,eval_u.2,map_smul,smul_eq_mul]
    simp [c,amp0,BallJacobi.rising]
  · intro k hk hn;simp only [map_smul,ev_basis,Q,map_pow,eval_u.1,eval_u.2,map_smul,smul_eq_mul,zero_pow hn,mul_zero,zero_mul]
  · simp

theorem ket_ne {Δ : ℝ} (hΔ : 0<Δ) (l : ℕ) : ket Δ l≠0 := by
  intro hh;have hp:=(ev_nonzero hΔ l).symm;rw [hh,map_zero] at hp
  exact (one_div_ne_zero (by exact_mod_cast (amp0_pos hΔ l).ne' : (amp0 Δ l:ℂ)≠0)) hp

theorem Jpow (i j : Fin 3) (p : CPoly) (k : ℕ) :
    J i j (p^k)=(k:CPoly)*p^(k-1)*J i j p := by
  unfold J AngularCasimir.planeRotation;rw [pderiv_pow,pderiv_pow];ring

theorem Ju : J 0 1 u=C Complex.I*u ∧ J 0 2 u+C Complex.I*J 1 2 u=0 := by
  have h0 : ξ 0=1:=rfl
  have h1 : ξ 1=Complex.I:=rfl
  have h2 : ξ 2=0:=rfl
  have hI : (C Complex.I:CPoly)^2= -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
  have hu : u=X 0+C Complex.I*X 1 := by simp [u,forward,forwardVar]
  unfold J AngularCasimir.planeRotation;simp only [du,h0,h1,h2,map_zero,map_one,mul_zero,mul_one,sub_zero,zero_sub]
  rw [hu];constructor
  · linear_combination (norm:=ring) -(X 1)*hI
  · linear_combination (norm:=ring) -(X 2)*hI

def high : Module.End ℂ CPoly := SingletonAction.JE 0 2+Complex.I • SingletonAction.JE 1 2

theorem atom_high (Δ : ℝ) (k : ℕ) : high (Q Δ k)=0 := by
  rw [Q,map_smul]
  change _ • (J 0 2 (u^k)+Complex.I • J 1 2 (u^k))=0
  rw [←C_mul' (a:=Complex.I) (p:=J 1 2 (u^k))]
  rw [Jpow,Jpow,show (k:CPoly)*u^(k-1)*J 0 2 u+C Complex.I*((k:CPoly)*u^(k-1)*J 1 2 u)=
    (k:CPoly)*u^(k-1)*(J 0 2 u+C Complex.I*J 1 2 u) by ring,Ju.2,mul_zero,smul_zero]

theorem atom_weight (Δ : ℝ) (k : ℕ) :
    SingletonAction.JE 0 1 (Q Δ k)=(Complex.I*k) • Q Δ k := by
  rw [Q,map_smul,smul_comm]
  congr 1;change J 0 1 (u^k)=_
  rw [Jpow,Ju.1,←C_mul',map_mul,map_natCast]
  cases k with
  | zero=>simp
  | succ n=>rw [Nat.succ_sub_one,pow_succ];ring

theorem tensor_high (Δ : ℝ) (l : ℕ) : diagonal high (ket Δ l)=0 := by
  simp [ket,diagonal,basisPair,TensorProduct.map_tmul,atom_high]

theorem tensor_weight (Δ : ℝ) (l : ℕ) :
    diagonal (SingletonAction.JE 0 1) (ket Δ l)=(Complex.I*l) • ket Δ l := by
  unfold ket;rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro k hk
  have hkl : k≤l := by simpa using hk
  rw [map_smul,smul_comm (Complex.I*l),diagonal,LinearMap.add_apply,basisPair,TensorProduct.map_tmul,TensorProduct.map_tmul,
    LinearMap.id_apply,LinearMap.id_apply,atom_weight,atom_weight,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,←add_smul,
    Nat.cast_sub hkl]
  congr 2;ring

/-- A true nonzero primary with highest SO(3) rotation weight l, not a
formal spin label. Even l gives the symmetric identical-boson wave. -/
theorem selection {Δ : ℝ} (hΔ : 0<Δ) {l : ℕ} (hl : 0<l) (he : Even l) :
    ket Δ l≠0 ∧ (∀ i,diagonal (SingletonAction.KE (Δ:ℂ) i) (ket Δ l)=0) ∧
    diagonal high (ket Δ l)=0 ∧ diagonal (SingletonAction.JE 0 1) (ket Δ l)=(Complex.I*l) • ket Δ l ∧
    (∀ p q, wavePair Δ l p q=wavePair Δ l q p) ∧ (∀ p,wavePair Δ l p p=0) :=
  ⟨ket_ne hΔ l,fun i=>is_primary hΔ i l,tensor_high Δ l,tensor_weight Δ l,even_exchange hΔ he,node hΔ hl⟩

#print axioms selection
end
end AdS4CFT3.TwistSpin
