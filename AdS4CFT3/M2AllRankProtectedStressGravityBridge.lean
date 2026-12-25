import AdS4CFT3.M2AllRankMassHessianWard
import AdS4CFT3.CenteredStressLimit
import AdS4CFT3.RealMassModel
/-! # Original protected matrix insertion and the independent graviton stress limit
The protected operator is measured by its actual two-Wick matrix
color contraction; the older large-N Hessian is an independent, positive
spectral/contact calculation. All equalities are at zero physical FI
before taking rank to infinity. This module links the old proof chain
without replacing a finite-N derivative by a derivative of a limit. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.M2AllRankOrdered
open Finset Real Oscillatory QuantumGas MassGas MeasureTheory Filter
open M2FIRankTwo (sech)

private theorem color_pair_split {n:ℕ}(f:Fin n→Fin n→ℝ)(flip:∀i j,f i j=f j i):
    (∑i,∑j,f i j)=(∑i,f i i)+2*pairSum f:=by
  induction n with
  | zero=>simp [pairSum]
  | succ n ih=>
    rw [pairSum_succ];simp only [Fin.sum_univ_succ,Finset.sum_add_distrib]
    have e:(∑i:Fin n,f i.succ 0)=∑i:Fin n,f 0 i.succ:=sum_congr rfl (fun i _=>flip _ _)
    rw [e,ih (fun i j=>f i.succ j.succ) (fun i j=>flip _ _)];ring

theorem microscopic_pair_observable {n:ℕ}(x:Vec n):
    quadraticWick x=(n:ℝ)/2+Mirror.pairObs 1 x:=by
  let f(i j:Fin n):ℝ:=sech ((x i-x j)/2)^2
  have flip(i j:Fin n):f i j=f j i:=by
    simp only [f,sech,show (x j-x i)/2= -((x i-x j)/2) by ring,Real.cosh_neg]
  have e:=color_pair_split f flip
  have term:Mirror.pairObs 1 x=pairSum f:=by
    simp only [Mirror.pairObs,Mirror.h,Mirror.scaled,Nat.cast_one,div_one,f,sech,inv_pow]
  have diag(i:Fin n):f i i=1:=by simp [f,sech]
  simp only [diag,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  rw [quadratic_integrand,Fintype.sum_prod_type,term]
  change (∑i,∑j,f i j)/2=_;rw [e];ring

theorem zero_FI_is_original_ensemble {n:ℕ}(F:Vec n→ℝ):
    normalized 0 (fun x=>(F x:ℂ))=((∫x,F x ∂ensemble 1 n:ℝ):ℂ):=by
  have raw:(∫x:Vec n,(minor 1 x:ℂ)*(F x:ℂ))=↑(∫x:Vec n,minor 1 x*F x):=by simp_rw [←Complex.ofReal_mul,integral_complex_ofReal]
  have un(x:Vec n):twist 0 x=1:=by simp [twist,char]
  have f(x:Vec n):minor 1 x/mass 1 n*F x=(minor 1 x*F x)/mass 1 n:=by ring
  rw [ensemble_integral (by decide:0<1)];simp only [smul_eq_mul,f,integral_div]
  simp only [normalized,unnormalized,gasWeight,partition,zero_mul,mul_zero,neg_zero,zero_div,un,one_mul,
    integral_complex_ofReal,raw,Complex.ofReal_div]
  change _=(↑(∫x:Vec n,minor 1 x*F x):ℂ)/↑(mass 1 n)
  have fact:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  have nz:(mass 1 n:ℂ)≠0:=by exact_mod_cast (mass_pos (by decide:0<1) n).ne'
  change ((n.factorial:ℂ)⁻¹*↑(∫x:Vec n,minor 1 x*F x))/((n.factorial:ℂ)⁻¹*↑(mass 1 n))=_
  field_simp [fact,nz]

theorem original_stress_norm (n:ℕ):
    normalized 0 (fun x:Vec n=>(quadraticWick x:ℂ))=((n:ℂ)/2+(Mirror.pairMean 1 n:ℂ)):=by
  rw [zero_FI_is_original_ensemble]
  letI:=probability (by decide:0<1) n
  simp_rw [microscopic_pair_observable,integral_add (integrable_const _) (Mirror.pair_int (by decide:0<1)),
    integral_const,probReal_univ,one_smul];push_cast;rfl

theorem physical_partition_ne_at_real_FI (n:ℕ)(ζ:ℝ):partition 1 n (2*ζ)≠0:=by
  rw [RealMass.physical_partition (by decide:0<1)];exact_mod_cast (RealMass.Zpos (by decide:0<1) _ n).ne'

theorem protected_stress_finite_ward (n:ℕ):
    deriv (deriv (MassGas.free 1 n)) 0=(π^2/2)*
      (normalized 0 (fun x:Vec n=>(quadraticWick x:ℂ))).re:=by
  rw [Centered.hessian_pair (by decide:0<1),original_stress_norm]
  push_cast;norm_num;ring

theorem measured_stress_large_rank:
    Tendsto (fun n:ℕ=>(normalized 0 (fun x:Vec n=>(quadraticWick x:ℂ))).re/Tilt.size n)
      atTop (𝓝 (2*sqrt 2/(3*π))):=by
  have lim:=(Centered.hessian_limit (by decide:0<1)).const_mul (2/π^2)
  have c:2/π^2*Tilt.rate 1=2*sqrt 2/(3*π):=by
    unfold Tilt.rate;norm_num;field_simp [π_pos.ne'];ring
  rw [c] at lim;apply lim.congr;intro n;rw [protected_stress_finite_ward]
  field_simp [π_pos.ne']

/-- c_T=32G with a unit elementary symplectic-jump scalar; after the
standard supersymmetric Ward normalization the N=1 theory has c_T=16. -/
theorem stress_normalization_from_Ward {n:ℕ}{c:ℝ}(W:MassWard 1 n c):
    c=32*(normalized 0 (fun x:Vec n=>(quadraticWick x:ℂ))).re:=by
  rw [W,protected_stress_finite_ward];field_simp [π_pos.ne'];ring

#print axioms protected_stress_finite_ward
#print axioms measured_stress_large_rank
end AdS4CFT3.M2AllRankOrdered
