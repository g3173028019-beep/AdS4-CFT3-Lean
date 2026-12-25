import AdS4CFT3.D4FluxActualTensorVectorDecomposition

/-! # Genuine normal-contraction section by the symmetric gradient

For a degree n+1 divergence-free harmonic vector U the
symmetric derivative is an actual harmonic, symmetric,
tracefree, divergence-free rank-two field of degree n.
Its normal contraction is n U+grad(x·U). On the tangential
sector this is n U; on gradients of degree n+2 harmonic
scalars it is (2n+2)U. Consequently normal contraction is onto
the actual divergence-free harmonic vector space for n>0. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorSymmetricGradient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorVectorDecomposition
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial

def symGrad (u:VecField):Field:=fun ij=>pderiv ij.1 (u ij.2)+pderiv ij.2 (u ij.1)
theorem symGrad_sym (u:VecField):symmetric (symGrad u):=fun i j=>add_comm _ _
theorem symGrad_harmonic {n:ℕ} {u:VecField} (hu:vH (n+1) u):
    tensorHarmonic n (symGrad u):=by
  rintro ⟨i,j⟩
  exact h_add (grad_top_h (hu j) i) (grad_top_h (hu i) j)
theorem symGrad_trace (u:VecField):traceField (symGrad u)=(2:ℂ) • vD u:=by
  simp [traceField,symGrad,vD,Finset.sum_add_distrib,two_smul]
theorem symGrad_div (u:VecField) (j:Axis):
    divergence (symGrad u) j=scalarLap (u j)+pderiv j (vD u):=by
  simp only [divergence,symGrad,map_add,Finset.sum_add_distrib,scalarLap_apply,vD,map_sum]
  rw [show (∑ i:Axis,pderiv i (pderiv j (u i)))=∑i:Axis,pderiv j (pderiv i (u i)) from
    Finset.sum_congr rfl (fun i _=>pderiv_comm i j (u i))]
theorem symGrad_normal {n:ℕ} {u:VecField} (hu:vH (n+1) u):
    (fun j=>normal (symGrad u) j)=(n:ℂ) • u+grad (vN u):=by
  funext j
  change (∑i:Axis,X i*(pderiv i (u j)+pderiv j (u i)))=(n:ℂ) • u j+pderiv j (vN u)
  rw [vN_derivative]
  simp only [mul_add,Finset.sum_add_distrib]
  change scalarEuler (u j)+_ = _
  rw [(hu j).1,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  abel
theorem symGrad_normal_tangent {n:ℕ} {u:VecField} (hu:vH (n+1) u) (hn:vN u=0):
    (fun j=>normal (symGrad u) j)=(n:ℂ) • u:=by
  rw [symGrad_normal hu,hn]
  have E:grad (0:P)=0:=by funext i;exact map_zero _
  rw [E,add_zero]
theorem symGrad_normal_gradient {n:ℕ} {f:P} (hf:scalarHarmonic (n+2) f):
    (fun j=>normal (symGrad (grad f)) j)=(2*((n:ℂ)+1)) • grad f:=by
  rw [symGrad_normal (grad_top_h hf),normal_grad,hf.1]
  funext j
  change (n:ℂ) • pderiv j f+pderiv j (((n+2:ℕ):ℂ) • f)=(2*((n:ℂ)+1)) • pderiv j f
  rw [show pderiv j (((n+2:ℕ):ℂ) • f)=((n+2:ℕ):ℂ) • pderiv j f by
    rw [smul_eq_C_mul,pderiv_C_mul,←smul_eq_C_mul],Nat.cast_add]
  module

def Good (n:ℕ) (T:Field):Prop:=
  tensorHarmonic n T∧symmetric T∧traceField T=0∧∀j,divergence T j=0
theorem symGrad_good {n:ℕ} {u:VecField} (hu:vH (n+1) u) (hd:vD u=0):Good n (symGrad u):=by
  refine ⟨symGrad_harmonic hu,symGrad_sym u,by rw [symGrad_trace,hd,smul_zero],?_⟩
  intro j
  rw [symGrad_div,(hu j).2,hd,map_zero,zero_add]
theorem normal_surjective {n:ℕ} (hn:0<n) {u:VecField} (hu:vH (n+1) u) (hd:vD u=0):
    ∃T:Field,Good n T∧(fun j=>normal T j)=u:=by
  obtain ⟨t,f,ht,td,tn,hf,E⟩:=div_free_split hu hd
  let a:ℂ:=(n:ℂ)⁻¹
  let b:ℂ:=(2*((n:ℂ)+1))⁻¹
  let w:VecField:=a • t+b • grad f
  have hw:vH (n+1) w:=fun j=>h_add (h_smul _ (ht j)) (h_smul _ (grad_top_h hf j))
  have hwd:vD w=0:=by
    simp only [w,vD_add,vD_smul,td,div_grad,hf.2,smul_zero,zero_add]
  refine ⟨symGrad w,symGrad_good hw hwd,?_⟩
  have A:(n:ℂ)≠0:=by exact_mod_cast (Nat.ne_of_gt hn)
  have B:2*((n:ℂ)+1)≠0:=by
    apply mul_ne_zero (by norm_num)
    exact_mod_cast (by omega:n+1≠0)
  rw [symGrad_normal hw,E]
  have HF:vN w=b • (((n+2:ℕ):ℂ) • f):=by
    rw [show w=a • t+b • grad f from rfl,vN_add,vN_smul,vN_smul,tn,smul_zero,zero_add,normal_grad,hf.1]
  rw [HF]
  funext j
  change (n:ℂ) • (a • t j+b • pderiv j f)+pderiv j (b • (((n+2:ℕ):ℂ) • f))=t j+pderiv j f
  have P (c:ℂ) (g:P):pderiv j (c • g)=c • pderiv j g:=by
    rw [smul_eq_C_mul,pderiv_C_mul,←smul_eq_C_mul]
  rw [P,P,smul_add,smul_smul,smul_smul,smul_smul]
  rw [show (n:ℂ)*a=1 from mul_inv_cancel₀ A,one_smul,add_assoc,←add_smul]
  rw [show (n:ℂ)*b+b*((n+2:ℕ):ℂ)=1 by
    conv_lhs=>rw [Nat.cast_add,Nat.cast_ofNat,show (n:ℂ)*b+b*((n:ℂ)+2)=b*(2*((n:ℂ)+1)) by ring]
    exact inv_mul_cancel₀ B,one_smul]

theorem normal_harmonic {n:ℕ} {T:Field} (h:Good n T):
    vH (n+1) (fun j=>normal T j):=by
  intro j
  exact normal_h (fun i=>h.1 (i,j)) (h.2.2.2 j)
theorem normal_divergence {n:ℕ} {T:Field} (h:Good n T):
    vD (fun j=>normal T j)=0:=by
  simp only [vD,normal_derivative]
  rw [Finset.sum_add_distrib,←traceField,h.2.2.1,zero_add,Finset.sum_comm]
  simp only [←Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  have E:(∑j:Axis,pderiv j (T (i,j)))=divergence T i:=by
    simp only [divergence]
    exact Finset.sum_congr rfl (fun j _=>congrArg (pderiv j) (h.2.1 i j))
  rw [E,h.2.2.2 i,mul_zero]
theorem normal_kernel {n:ℕ} {T:Field} (h:Good n T):
    tensorTT n T↔(fun j=>normal T j)=0:=by
  constructor
  · intro H
    exact funext H.2.2.2
  · intro H
    exact ⟨h.1,h.2.1,h.2.2.1,fun j=>congrFun H j⟩
end AdS4CFT3.D4FluxActualTensorSymmetricGradient
#print axioms AdS4CFT3.D4FluxActualTensorSymmetricGradient.normal_surjective
#print axioms AdS4CFT3.D4FluxActualTensorSymmetricGradient.normal_kernel
