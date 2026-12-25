import AdS4CFT3.TwoSourceAbel
import AdS4CFT3.MixedPressure
/-! # Equality of the original finite-rank two-matrix integral and the Fermi gas
The first determinant shift is real; the second is anywhere inside its
full complex convergence strip. This covers the independent two-real- and
mixed-source canonical ensembles, before taking a large-rank limit. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma real_entry (d t:ℝ):entry (d:ℂ) t=(boltz (t+d):ℂ):=by simp [entry,boltzC,boltz] <;> push_cast <;> rfl
lemma raw_integrable {n:ℕ} {e:ℂ} (he:|e.im|<π) (d a:ℝ) (ρ:Perm n):
    Integrable (fun q:Vec n=>single e q*∏i,entry (d:ℂ) (relFreq a ρ q i)):=by
  simp_rw [real_entry]
  apply (single_int he).norm.mono'
  · have hc:Continuous (fun q:Vec n=>single e q*∏i,(boltz (relFreq a ρ q i+d):ℂ)):=by
      have h:=@single_cont n e;unfold relFreq boltz;fun_prop (disch:=intros;positivity)
    exact hc.aestronglyMeasurable
  · apply Eventually.of_forall;intro q;rw [norm_mul,norm_prod]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _=>norm_nonneg _) (fun _ _=>boltz_bound _))
lemma sum_links {n:ℕ} (a d:ℝ) (q:Vec n):
    (∑ρ:Perm n,sgn ρ*(∏i,entry (d:ℂ) (relFreq a ρ q i)))=
      (hyperRatio (move d (Mirror.nodes a q)).1 (Mirror.nodes a q).2:ℂ):=by
  let x:Vec n:=fun i=>q i/(2*a)
  have h:=Matrix.det_apply' (hyperMatrix (fun i=>x i+d) x)
  rw [hyperbolic_cauchy] at h
  have he(i j:Fin n):x i+d-x j=(q i-q j)/(2*a)+d:=by unfold x;ring
  simp_rw [real_entry]
  change _=(hyperRatio (fun i=>x i+d) x:ℂ)
  simpa [sgn,hyperMatrix,relFreq,he] using (congrArg Complex.ofReal h).symm
lemma sum_terms {n:ℕ} {e:ℂ} (he:|e.im|<π) (d a:ℝ) :
    (∑ρ:Perm n,sgn ρ*raw2 (d:ℂ) e a ρ)=∫q:Vec n,single e q*(hyperRatio (move d (Mirror.nodes a q)).1 (Mirror.nodes a q).2:ℂ) := by
  unfold raw2
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ (fun ρ _=>(raw_integrable he d a ρ).const_mul _)]
  simp_rw [mul_left_comm (sgn _) (single e _),←Finset.mul_sum,sum_links]
lemma single_normal {n:ℕ} (e:ℂ) (q:Vec n):
    single e q=(∏i,(boltz (((2*π) • q) i):ℂ))*Complex.exp (e*(total q)*Complex.I):=by
  unfold single aux cx fourierWeight total
  rw [Finset.prod_mul_distrib,←Complex.exp_sum]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
lemma rescale {k n:ℕ} (hk:0<k) (d:ℝ) (e:ℂ) (q:Vec n):
    single e q*(hyperRatio (move d (Mirror.nodes (csLevel k) q)).1 (Mirror.nodes (csLevel k) q).2:ℂ)=
     (2*(π:ℂ)*k)^n*fredIntegrand k d (-e/(π:ℂ)) ((2*π) • q):=by
  let x:Vec n:=(2*π) • q
  have hπ:(π:ℂ)≠0:=by exact_mod_cast pi_pos.ne'
  have hk':(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have hp:(2*(π:ℂ)*k)^n≠0:=pow_ne_zero _ (by exact mul_ne_zero (mul_ne_zero (by norm_num) hπ) hk')
  have ht:total x=(2*π)*total q := by simp [x,total,Finset.mul_sum]
  have hx:(Mirror.nodes (csLevel k) q).1=Mirror.scaled k x := by
    funext i;unfold Mirror.nodes csLevel Mirror.scaled;dsimp [x];field_simp [Real.pi_pos.ne'];ring
  have hphase:-Complex.I*(-e/(π:ℂ))*(total x)/2=e*(total q)*Complex.I:=by rw [ht];push_cast;field_simp <;> ring
  rw [single_normal,fredIntegrand]
  change _=(2*(π:ℂ)*k)^n*(Complex.exp (-Complex.I*(-e/(π:ℂ))*(total x)/2)*_*_*_)
  rw [hphase]
  change ((∏i,(boltz (x i):ℂ))*_)*(hyperRatio (fun i=>(Mirror.nodes (csLevel k) q).1 i+d) (Mirror.nodes (csLevel k) q).1:ℂ)=_
  rw [hx];field_simp [hp] <;> ring
lemma original_fredholm {k:ℕ} (hk:0<k) (n:ℕ) (d:ℝ) {e:ℂ} (he:|e.im|<π):
    Tendsto (original k n d e) (𝓝[>] 0) (𝓝 (fredholm k n d (-e/(π:ℂ)))) := by
  have h:=original_to_terms hk n (d:=(d:ℂ)) (by simpa using pi_pos) he
  rw [sum_terms he,sr,←mul_assoc,norm_cancel hk] at h
  simpa [fredholm,div_eq_inv_mul] using h
where
  sr:(∫q:Vec n,single e q*(hyperRatio (move d (Mirror.nodes (csLevel k) q)).1 (Mirror.nodes (csLevel k) q).2:ℂ))=
       (((2*(π:ℂ))⁻¹)^n*(2*(π:ℂ)*k)^n)*(∫x:Vec n,fredIntegrand k d (-e/(π:ℂ)) x):=by
    simp_rw [rescale hk,integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume (fredIntegrand k d (-e/(π:ℂ))) _ (hR:=by positivity),Module.finrank_pi,Fintype.card_fin,Complex.real_smul]
    push_cast;rw [inv_pow];ring
end AdS4CFT3.MassGas.Mixed
