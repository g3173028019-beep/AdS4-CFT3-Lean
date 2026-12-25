import AdS4CFT3.MirrorTransform
/-! # Two independent sources in the exact mirror Cauchy transform
A real Cartan character d and a real displacement t of the chiral links
can be present simultaneously. Both Fourier copies are integrable before
interchange. Exchanging them interchanges d and t and reverses the
permutation. Its sign is unchanged; consequently this is an equality of
the complete alternating canonical sums at finite N, not their norms. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real MeasureTheory Filter Finset
variable {n:ℕ}

def entry (a d t:ℝ)(ρ:Perm n)(q:Vec n):ℂ:=twist d q*shifted a t ρ q
def alt (n:ℕ)(a d t:ℝ):ℂ:=∑ρ:Perm n,sgn ρ*∫q:Vec n,entry a d t ρ q
def joint (a d t:ℝ)(ρ:Perm n)(q p:Vec n):ℂ:=
  (dualSingle q*dualSingle p)*(twist d q*(twist t p*chars (relFreq a ρ.symm q) p))

theorem entry_integrable (a d t:ℝ)(ρ:Perm n):Integrable (entry a d t ρ):=by
  apply (shifted_int a t ρ).norm.mono'
  · have hc:Continuous (entry a d t ρ):=by
      unfold entry shifted relFreq dualSingle boltz;have ht:=@twist_cont n d;fun_prop (disch:=intros;positivity)
    exact hc.aestronglyMeasurable
  · exact .of_forall fun q=>by simp [entry]

theorem joint_integrable (a d t:ℝ)(ρ:Perm n):Integrable (Function.uncurry (joint a d t ρ)) (volume.prod volume):=by
  apply (show Integrable (@dualW n) (volume.prod volume) from by simpa only [←Measure.volume_eq_prod] using (@dualW_integrable n)).norm.mono'
  · have hc:Continuous (Function.uncurry (joint a d t ρ)):=by
      unfold joint Function.uncurry chars relFreq char dualSingle;have hd:=@twist_cont n d;have ht:=@twist_cont n t;fun_prop
    exact hc.aestronglyMeasurable
  · exact .of_forall fun w=>by simp [joint,Function.uncurry,dualW,chars,norm_prod,char_norm]

theorem common_translation_character (u p:Vec n)(t:ℝ):
    twist t p*chars u p=chars (fun i=>u i+t) p:=by
  rw [twist_prod,chars,chars,←Finset.prod_mul_distrib]
  apply prod_congr rfl;intro i _;rw [char_add,add_comm]

theorem first_slice (a d t:ℝ)(ρ:Perm n)(q:Vec n):
    (∫p:Vec n,joint a d t ρ q p)=entry a d t ρ q:=by
  have eq(p:Vec n):joint a d t ρ q p=(twist d q*dualSingle q)*(dualSingle p*
      chars (fun i=>relFreq a ρ.symm q i+t) p):=by
    unfold joint;rw [common_translation_character];ring
  simp_rw [eq,integral_const_mul,chars_inverse];unfold entry shifted;ring

theorem second_slice (a d t:ℝ)(ρ:Perm n)(p:Vec n):
    (∫q:Vec n,joint a d t ρ q p)=entry a t d ρ.symm p:=by
  have eq(q:Vec n):joint a d t ρ q p=(twist t p*dualSingle p)*(dualSingle q*
      chars (fun i=>relFreq a ρ p i+d) q):=by
    have h:=phase_switch a d ρ.symm q p
    simp only [Equiv.symm_symm] at h
    unfold joint;rw [←h];ring
  simp_rw [eq,integral_const_mul,chars_inverse];unfold entry shifted;simp only [Equiv.symm_symm];ring

theorem exchanged_permutation (a d t:ℝ)(ρ:Perm n):
    (∫q:Vec n,entry a d t ρ q)=∫p:Vec n,entry a t d ρ.symm p:=by
  simp_rw [←first_slice a d t ρ,←second_slice a d t ρ]
  exact integral_integral_swap (joint_integrable a d t ρ)

theorem full_signed_exchange (n:ℕ)(a d t:ℝ):alt n a d t=alt n a t d:=by
  unfold alt
  have e:=Equiv.sum_comp (Equiv.inv (Perm n)) (fun ρ:Perm n=>sgn ρ*∫q:Vec n,entry a t d ρ q)
  change (∑ρ:Perm n,sgn ρ.symm*∫q:Vec n,entry a t d ρ.symm q)=_ at e
  simpa only [exchanged_permutation a d t,sgn,Equiv.Perm.sign_symm] using e

theorem actual_displaced_density (n:ℕ)(a d t:ℝ):
    alt n a d t=∫q:Vec n,twist d q*(dualSingle q*(hyperRatio (move t (nodes a q)).1 (nodes a q).2:ℂ)):=by
  unfold alt
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ (fun ρ _=>(entry_integrable a d t ρ).const_mul _)]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro q
  change (∑ρ:Perm n,sgn ρ*entry a d t ρ q)=twist d q*(dualSingle q*(hyperRatio (move t (nodes a q)).1 (nodes a q).2:ℂ))
  rw [←sum_shifted a t q]
  simp only [entry,Finset.mul_sum];apply sum_congr rfl;intro ρ _;ring

#print axioms joint_integrable
#print axioms full_signed_exchange
#print axioms actual_displaced_density
end AdS4CFT3.MassGas.TwoSource
