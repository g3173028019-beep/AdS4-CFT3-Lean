import AdS4CFT3.TwistedABJMPairedTrueVacuumGerms
/-! # Microscopic first derivatives of the occupied roots transverse to the exact surface
A pole-free pair contributes r/(b−r)−r/(a−r), evaluated at its
undeformed relative root. The derivative of the moving root ratio cancels
between numerator and denominator; holding the roots fixed without
checking this would give no justification for a susceptibility of the
actual continued Bethe vacuum. The two node responses are the row and
column sums of the same matrix. Their total difference therefore
vanishes, in agreement with the fixed relative determinant Gauss law. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Filter
variable {N k:ℕ}
def pairedNormalScore (a b r:ℂ):ℂ:=r/(b-r)-r/(a-r)

theorem normal_deformed_fraction {a b:ℂ}(na:a≠0)(nb:b≠0)(t r:ℂ):
    matter (deformPair a b t) r=
      ((a-Complex.exp t*r)*(b-Complex.exp (-t)*r))/((a-r)*(b-r)):=by
  change (a*b)*(((1-a⁻¹*Complex.exp t*r)*(1-b⁻¹*Complex.exp (-t)*r))/((a-r)*(b-r)))=_
  rw [←mul_div_assoc];congr 1;field_simp [na,nb]

theorem varying_holonomy_normal_scattering {a b:ℂ}(na:a≠0)(nb:b≠0){r:ℂ→ℂ}{v:ℂ}
    (dr:HasDerivAt r v 0)(reg:regular (reciprocalFlavor a b) (r 0)):
    HasDerivAt (fun t=>matter (deformPair a b t) (r t)) (pairedNormalScore a b (r 0)) 0:=by
  have ⟨sa,sb⟩:=(reciprocal_regular_iff a b na nb _).mp reg
  have da:a-r 0≠0:=sub_ne_zero.mpr sa.symm
  have db:b-r 0≠0:=sub_ne_zero.mpr sb.symm
  have expA:=Complex.hasDerivAt_exp (0:ℂ)
  have expB:=((hasDerivAt_id' (0:ℂ)).neg).cexp
  have dn:=(((expA.mul dr).const_sub a).mul ((expB.mul dr).const_sub b))
  have dd:=(dr.const_sub a).mul (dr.const_sub b)
  rw [show (fun t=>matter (deformPair a b t) (r t))=(fun t=>
      ((a-Complex.exp t*r t)*(b-Complex.exp (-t)*r t))/((a-r t)*(b-r t))) from
        funext (fun t=>normal_deformed_fraction na nb t (r t))]
  apply (dn.div dd (mul_ne_zero da db)).congr_deriv
  simp only [Pi.mul_apply,Pi.neg_apply,neg_zero,Complex.exp_zero,id_eq,one_mul,neg_mul,mul_one,pairedNormalScore]
  field_simp [da,db] <;>ring

private theorem horizontal_score_sum (G:ℂ→PairedLogSpace N)(g:HasDerivAt G (deriv G 0) 0)(g0:G 0=0)
    (q:Fin N⊕Fin N)(F:Fin N→ℂ→ℂ)(S:Fin N→ℂ)(v:∀j,HasDerivAt (F j) (S j) 0)(at0:∀j,F j 0=1)
    (eq:(fun t=>Complex.exp (G t q)*∏j:Fin N,F j t)=ᶠ[𝓝 0](fun _=>1)):
    deriv G 0 q= -(∑j,S j):=by
  have coord:HasDerivAt (fun t=>G t q) (deriv G 0 q) 0:=
    (ContinuousLinearMap.proj q:PairedLogSpace N→L[ℂ]ℂ).hasFDerivAt.comp_hasDerivAt 0 g
  have p:HasDerivAt (fun t=>∏j:Fin N,F j t) (∑j,S j) 0:=by
    simpa only [at0,prod_const_one,one_smul] using HasDerivAt.fun_finsetProd (u:=univ) (fun j _=>v j)
  have D:=(coord.cexp.mul p).deriv
  have W:deriv (fun t=>Complex.exp (G t q)*∏j:Fin N,F j t) 0=0:=eq.deriv_eq.trans (deriv_const _ _)
  change deriv (fun t=>Complex.exp (G t q)*∏j:Fin N,F j t) 0=_ at D
  rw [W,g0] at D
  simp only [Pi.zero_apply,Complex.exp_zero,one_mul,at0,prod_const_one,mul_one] at D
  linear_combination -D

theorem actual_log_drift_of_every_root {a b τ:ℂ}(hk:0<k)(na:a≠0)(nb:b≠0)(x y:Fin N→ℂ)
    (nx:∀i,x i≠0)(X:∀i,x i^k=1)(Y:∀j,τ*y j^k=1)(R:∀i j,regular (reciprocalFlavor a b) (y j/x i))
    {G:ℂ→PairedLogSpace N}(H:PairedPhysicalGerm k a b τ x y G):
    (∀i,deriv G 0 (.inl i)= -(∑j:Fin N,pairedNormalScore a b (y j/x i)))∧
    (∀j,deriv G 0 (.inr j)= -(∑i:Fin N,pairedNormalScore a b (y j/x i))):=by
  let r(i j:Fin N)(t:ℂ):ℂ:=movedPairRatio k x y (G t) i j
  let F(i j:Fin N)(t:ℂ):ℂ:=matter (deformPair a b t) (r i j t)
  have dG:=H.2.1.differentiableAt
  have r0(i j):r i j 0=y j/x i:=by simp [r,movedPairRatio,shiftedLower,shiftedUpper,H.1]
  have dr(i j):DifferentiableAt ℂ (r i j) 0:=by
    have dg(q:Fin N⊕Fin N):DifferentiableAt ℂ (fun t=>G t q) 0:=
      (ContinuousLinearMap.proj q:PairedLogSpace N→L[ℂ]ℂ).differentiableAt.comp 0 dG
    exact ((((dg (.inr j)).div_const (k:ℂ)).cexp).const_mul (y j)).div
      ((((dg (.inl i)).div_const (k:ℂ)).cexp).const_mul (x i))
      (mul_ne_zero (nx i) (Complex.exp_ne_zero _))
  have dF(i j):HasDerivAt (F i j) (pairedNormalScore a b (y j/x i)) 0:=by
    rw [←r0 i j];apply varying_holonomy_normal_scattering na nb (dr i j).hasDerivAt;rw [r0];exact R i j
  have zF(i j):F i j 0=1:=by
    change matter (deformPair a b 0) (r i j 0)=1
    rw [r0,balanced_pair_at_zero];exact no_force_reciprocal a b na nb (R i j)
  have sys:∀ᶠt in 𝓝 (0:ℂ),pairContinuationSystem k a b x y (t,G t)=fun _=>1:=by
    filter_upwards [H.2.2.1] with t ht
    exact (actual_deformed_Bethe_equations hk a b τ x y X Y t (G t)).mp ht
  constructor
  · intro i;apply horizontal_score_sum G dG.hasDerivAt H.1 (.inl i) (F i) _ (dF i) (zF i)
    exact sys.mono (fun t E=>congrFun E (.inl i))
  · intro j;apply horizontal_score_sum G dG.hasDerivAt H.1 (.inr j) (fun i=>F i j) _ (fun i=>dF i j) (fun i=>zF i j)
    exact sys.mono (fun t E=>congrFun E (.inr j))

theorem full_CS_determinant_has_no_relative_drift {a b τ:ℂ}(hk:0<k)(na:a≠0)(nb:b≠0)(x y:Fin N→ℂ)
    (nx:∀i,x i≠0)(X:∀i,x i^k=1)(Y:∀j,τ*y j^k=1)(R:∀i j,regular (reciprocalFlavor a b) (y j/x i))
    {G:ℂ→PairedLogSpace N}(H:PairedPhysicalGerm k a b τ x y G):
    (∑i:Fin N,deriv G 0 (.inl i))=(∑j:Fin N,deriv G 0 (.inr j)):=by
  obtain ⟨A,B⟩:=actual_log_drift_of_every_root hk na nb x y nx X Y R H
  let M:Fin N→Fin N→ℂ:=fun i j=>pairedNormalScore a b (y j/x i)
  calc
    _=∑i:Fin N,-(∑j:Fin N,M i j):=Finset.sum_congr rfl (fun i _=>A i)
    _= -(∑i:Fin N,∑j:Fin N,M i j):=Finset.sum_neg_distrib _
    _= -(∑j:Fin N,∑i:Fin N,M i j):=congrArg Neg.neg (Finset.sum_comm (f:=M))
    _=∑j:Fin N,-(∑i:Fin N,M i j):=(Finset.sum_neg_distrib _).symm
    _=_:=Finset.sum_congr rfl (fun j _=>(B j).symm)

#print axioms varying_holonomy_normal_scattering
#print axioms actual_log_drift_of_every_root
end AdS4CFT3.Twisted.CyclicSector
