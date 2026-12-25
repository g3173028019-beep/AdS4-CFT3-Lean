import AdS4CFT3.ToricKahler
/-! Exact (nonperturbative in flux amplitude) Born--Infeld
determinant on projective Kähler toric charts. This is a finite
metric+two-form computation, not the string quantum effective action. -/
noncomputable section
namespace AdS4CFT3.ProjectiveDBI
open ToricGram ToricLift ToricKahler Matrix MeasureTheory Set
open scoped BigOperators
abbrev Sq (n:ℕ):=Matrix (Fin n) (Fin n) ℝ
def A {n:ℕ} (t:Vec n) (f:ℝ):Matrix (Fin n⊕Fin n) (Fin n⊕Fin n) ℝ:=
  fromBlocks ((1/4:ℝ) • Rad t) ((f/2) • (1:Sq n)) ((-f/2) • (1:Sq n)) (Ang t)
def elimination {n:ℕ} (t:Vec n) (f:ℝ):Matrix (Fin n⊕Fin n) (Fin n⊕Fin n) ℝ:=
  fromBlocks (1:Sq n) ((-2*f) • Ang t) 0 (1:Sq n)
theorem triangular {n:ℕ} (t:Vec n) (f:ℝ) (ht:∀i,t i≠0) (h0:head t≠0):A t f*elimination t f=
    fromBlocks ((1/4:ℝ) • Rad t) 0 ((-f/2) • (1:Sq n)) ((1+f^2) • Ang t):=by
  rw [A,elimination,fromBlocks_multiply]
  simp only [Matrix.mul_one,Matrix.mul_zero,add_zero,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,inverse t ht h0,smul_smul]
  congr 1 <;> module
theorem determinant {n:ℕ} (t:Vec n) (f:ℝ) (ht:∀i,t i≠0) (h0:head t≠0):
    (A t f).det=((1+f^2)/4)^n:=by
  have e:(elimination t f).det=1:=by rw [elimination,det_fromBlocks_zero₂₁];simp
  calc (A t f).det=(A t f*elimination t f).det:=by rw [Matrix.det_mul,e,mul_one]
       _=_:=by
         rw [triangular t f ht h0,det_fromBlocks_zero₁₂,det_smul,det_smul,Fintype.card_fin]
         have one:(Rad t).det*(Ang t).det=1:=by rw [←Matrix.det_mul,inverse t ht h0,Matrix.det_one]
         rw [show (1+f^2)/4=(1/4:ℝ)*(1+f^2) by ring,mul_pow]
         linear_combination ((1/4:ℝ)^n*(1+f^2)^n)*one
theorem exact_density (t:Vec 2) (f:ℝ) (ht:∀i,0<t i) (h0:0<head t):Real.sqrt (A t f).det=(1+f^2)/4:=by
  rw [determinant t f (fun i=>(ht i).ne') h0.ne',Real.sqrt_sq (by positivity)]
def volume4 (f:ℝ):ℝ:=(2*Real.pi)^2*∫x in Ioo (0:ℝ) 1,∫y in Ioo (0:ℝ) (1-x),Real.sqrt (A ![x,y] f).det
theorem fluxed_volume (f:ℝ):volume4 f=(1+f^2)*ToricVolume.cp2:=by
  have cut (x:ℝ) (h:x∈Ioo (0:ℝ) 1):
      (∫y in Ioo (0:ℝ) (1-x),Real.sqrt (A ![x,y] f).det)=(1+f^2)*∫y in Ioo (0:ℝ) (1-x),ToricVolume.jac ![x,y]:=by
    rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioo;intro y hy
    dsimp only;rw [exact_density ![x,y] f (by intro i;fin_cases i <;> simp [h.1,hy.1]) (by simp [head,Fin.sum_univ_two];linarith [hy.2]),ToricVolume.simplex_2 h.1 hy.1 (by linarith [hy.2])];ring
  unfold volume4 ToricVolume.cp2;rw [setIntegral_congr_fun measurableSet_Ioo cut,integral_const_mul];ring
end AdS4CFT3.ProjectiveDBI
#print axioms AdS4CFT3.ProjectiveDBI.determinant
#print axioms AdS4CFT3.ProjectiveDBI.fluxed_volume
