import AdS4CFT3.StripEdgeParticle
/-! # Exact rescaled determinant chart at the imaginary source edge -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def dil {n:ℕ} (T:ℝ) (y:Vec n):Vec n:=(2*T) • y
def phase (k:ℕ) (T:ℝ) {n:ℕ} (y:Vec n) (i j:Fin n):=T*((y j-y i)/k)
def shape {n:ℕ} (k:ℕ) (a T:ℝ) (y:Vec n):=
  (∏i,soft T (y i))*pairProd (fun i j=>core a (phase k T y i j))
def coef (k n:ℕ) (a:ℝ):=((4*π*(k:ℝ))⁻¹)^n*(cosh a)⁻¹^n
lemma arg {k n:ℕ} (hk:0<k) (T:ℝ) (y:Vec n) (i j:Fin n):
    (dil T y j-dil T y i)/(2*(k:ℝ))=phase k T y i j:=by
  have hk':(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  unfold dil phase;simp only [Pi.smul_apply,smul_eq_mul];field_simp <;> ring
lemma links {k n:ℕ} (hk:0<k) (a T:ℝ) (y:Vec n):
    pairProd (fun i j=>tanh ((dil T y j-dil T y i)/(2*(k:ℝ))))^2*
      Mirror.pairWeight (Mirror.scaled k (dil T y)) (sinh a^2)=
        pairProd (fun i j=>core a (phase k T y i j)):=by
  have hk':(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have he (i j:Fin n):Mirror.h (Mirror.scaled k (dil T y) i-Mirror.scaled k (dil T y) j)=
      (cosh (phase k T y i j)^2)⁻¹:=by
    unfold Mirror.h Mirror.scaled;rw [←arg hk]
    rw [show (dil T y i/↑k-dil T y j/↑k)/2= -((dil T y j-dil T y i)/(2*(k:ℝ))) by field_simp;ring,cosh_neg]
  simp only [arg hk,Mirror.pairWeight,pairProd,he,←Finset.prod_pow,←Finset.prod_mul_distrib,core_identity]
lemma singles {k n:ℕ} (hk:0<k) {T:ℝ} (hT:T≠0) (y:Vec n):
    exp ((1-1/T)*total (dil T y)/2)*(∏i,weight k (dil T y i))=
       ((4*π*(k:ℝ))⁻¹)^n*(∏i,soft T (y i)):=by
  have he:exp ((1-1/T)*total (dil T y)/2)=∏i,exp ((1-1/T)*(dil T y i)/2):=by rw [←exp_sum,←Finset.sum_div,←Finset.mul_sum];rfl
  rw [he,←Finset.prod_mul_distrib]
  have h (i:Fin n):exp ((1-1/T)*dil T y i/2)*weight k (dil T y i)=(4*π*(k:ℝ))⁻¹*soft T (y i):=by
    unfold weight;rw [←soft_eq hT];change _= (4*π*(k:ℝ))⁻¹*(exp ((1-1/T)*(2*T*y i)/2)*boltz (2*T*y i));unfold dil;simp only [Pi.smul_apply,smul_eq_mul];ring
  simp_rw [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
theorem chart {k n:ℕ} (hk:0<k) {T:ℝ} (hT:T≠0) (a:ℝ) (y:Vec n):
    Mixed.mask (1-1/T) a k (dil T y)=coef k n a*shape k a T y:=by
  have he:=RealMass.mask_eq k (dil T y) (2*a)
  rw [show 2*a/2=a by ring] at he
  unfold Mixed.mask Tilt.maskedMinor;rw [←he,minor_eq_reduced hk,reducedIntegrand,Mirror.mask,show 2*a/2=a by ring]
  unfold coef shape
  calc _= (exp ((1-1/T)*total (dil T y)/2)* ∏i,weight k (dil T y i))*(cosh a)⁻¹^n*
      (pairProd (fun i j=>tanh ((dil T y j-dil T y i)/(2*(k:ℝ))))^2*Mirror.pairWeight (Mirror.scaled k (dil T y)) (sinh a^2)):=by ring
       _=_:=by rw [singles hk hT,links hk];ring
end AdS4CFT3.MassGas.Edge
