import AdS4CFT3.MassGasCanonical

/-! # Fourier mirror of the one-mass canonical determinant
Interchange two independent absolutely integrable hyperbolic Fourier factors.
The mass, previously a phase, is now a *real shift* of the Cauchy matrix. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mirror
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter
open scoped Topology

def chars {n:ℕ} (x y:Vec n) := ∏i,char (x i) (y i)
lemma chars_dot {n:ℕ} (x y:Vec n) : chars x y=char (∑i,x i*y i) 1 := by
  unfold chars char;rw [←Complex.exp_sum];congr 1
  simp only [mul_one,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
lemma phase_switch {n:ℕ} (a d:ℝ) (ρ:Perm n) (q p:Vec n) :
    twist d q*chars (relFreq a ρ q) p=chars (fun i=>relFreq a ρ.symm p i+d) q := by
  rw [chars_dot,chars_dot,show twist d q=char (∑i,d*q i) 1 by unfold twist total char;rw [←Finset.mul_sum,mul_one],char_add]
  apply congrArg (fun t=>char t 1)
  have hh: (∑ i,q (ρ i)*p i)=∑i,q i*p (ρ.symm i) := by
    simpa using Equiv.sum_comp ρ (fun i=>q i*p (ρ.symm i))
  simp only [relFreq,add_mul,Finset.sum_add_distrib,div_mul_eq_mul_div,sub_mul,Finset.sum_div,Finset.sum_sub_distrib]
  simp_rw [mul_comm (p _) (q _)]
  simp only [←Finset.sum_div,Finset.sum_sub_distrib];rw [hh];ring

lemma chars_inverse {n:ℕ} (v:Vec n) :
    (∫ x:Vec n,dualSingle x*chars v x)=∏i,(boltz (v i):ℂ) := by
  simp only [dualSingle,chars,←Finset.prod_mul_distrib]
  let f (i:Fin n) (t:ℝ) := (fourierWeight t:ℂ)*char (v i) t
  change (∫ x:Vec n,∏i,f i (x i))=_
  rw [integral_fintype_prod_volume_eq_prod];simp [f,sech_inverse]

def shifted {n:ℕ} (a d:ℝ) (ρ:Perm n) (p:Vec n) :=
  dualSingle p*∏i,(boltz (relFreq a ρ.symm p i+d):ℂ)
lemma shifted_int {n:ℕ} (a d:ℝ) (ρ:Perm n) : Integrable (shifted a d ρ) := by
  have hI:Integrable (@dualSingle n) := Integrable.fintype_prod (f:=fun (_:Fin n) t=>(fourierWeight t:ℂ))
     (fun _=>Complex.ofRealCLM.integrable_comp fourierWeight_integrable)
  apply hI.norm.mono'
  · have hc:Continuous (shifted a d ρ) := by unfold shifted relFreq dualSingle boltz;fun_prop (disch:=intros;positivity)
    exact hc.aestronglyMeasurable
  · exact .of_forall fun x=>by
      rw [shifted,norm_mul,norm_prod]
      simpa using mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>boltz_bound _)) (norm_nonneg (dualSingle x))

lemma shift_term {n:ℕ} (d a:ℝ) (ρ:Perm n) : reducedTerm d a ρ=∫p:Vec n,shifted a d ρ p := by
  let F (q p:Vec n) := (dualSingle q*dualSingle p)*(twist d q*chars (relFreq a ρ q) p)
  have hF:Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (show Integrable (@dualW n) (volume.prod volume) from by simpa only [←Measure.volume_eq_prod] using (@dualW_integrable n)).norm.mono'
    · have hc:Continuous (Function.uncurry F) := by unfold F Function.uncurry relFreq chars char dualSingle; have ht:=@twist_cont n d;fun_prop
      exact hc.aestronglyMeasurable
    · exact .of_forall fun x=>by simp [Function.uncurry,F,dualW,chars,norm_prod,char_norm]
  have hq (q:Vec n) : (∫p:Vec n,F q p)=twist d q*(dualSingle q*∏i,(boltz (relFreq a ρ q i):ℂ)) := by
    simp_rw [show ∀p:Vec n,F q p=(twist d q*dualSingle q)*(dualSingle p*chars (relFreq a ρ q) p) by intro;unfold F;ring,integral_const_mul,chars_inverse];ring
  have hp (p:Vec n) : (∫q:Vec n,F q p)=shifted a d ρ p := by
    simp_rw [show ∀q:Vec n,F q p=dualSingle p*(dualSingle q*chars (fun i=>relFreq a ρ.symm p i+d) q) by intro q;unfold F;rw [phase_switch];ring,integral_const_mul,chars_inverse];rfl
  unfold reducedTerm;simp_rw [←hq];rw [integral_integral_swap hF];simp_rw [hp]

def nodes {n:ℕ} (a:ℝ) (p:Vec n) : DVec n := (fun i=>p i/(2*a),fun i=>p i/(2*a))
lemma sum_shifted {n:ℕ} (a d:ℝ) (p:Vec n) :
    (∑ ρ:Perm n,sgn ρ*shifted a d ρ p)=dualSingle p*(hyperRatio (move d (nodes a p)).1 (nodes a p).2:ℂ) := by
  have h (ρ:Perm n) : (∏i,(boltz (relFreq a ρ.symm p i+d):ℂ))=links ρ (move d (nodes a p)) := by
    have h':=Equiv.prod_comp ρ (fun i=>(boltz (relFreq a ρ.symm p i+d):ℂ))
    rw [←h'];unfold links
    apply Finset.prod_congr rfl;intro i _;congr 2
    simp only [relFreq,Equiv.symm_apply_apply,link,move,nodes];ring
  have he: (nodes a p).2=(move d (nodes a p)).2 := rfl
  change _=dualSingle p*(hyperRatio (move d (nodes a p)).1 (move d (nodes a p)).2:ℂ)
  rw [hyperRatio_sum]
  simp only [shifted,h,mul_left_comm (sgn _) (dualSingle p),Finset.mul_sum]

lemma mirror_sum {n:ℕ} (a d:ℝ) :
    (∑ρ:Perm n,sgn ρ*reducedTerm d a ρ) =
    ∫p:Vec n,dualSingle p*(hyperRatio (move d (nodes a p)).1 (nodes a p).2:ℂ) := by
  simp_rw [shift_term,←integral_const_mul]
  rw [←integral_finsetSum _ (fun ρ _=>(shifted_int a d ρ).const_mul _)]
  simp_rw [sum_shifted]

end AdS4CFT3.MassGas.Mirror
