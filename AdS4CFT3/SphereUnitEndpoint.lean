import AdS4CFT3.SphereHalfCheck
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Endpoint ν→1−: the full-window scalar one-loop determinant approaches the
round-sphere free energy of one conformal real scalar. This is a mathematical
limit from inside the BF window, not a claim of normalizability of the
alternate bulk mode at the saturated unitarity endpoint. -/
namespace AdS4CFT3.Scalar.SphereFlow
open Real MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

def altCube (k:ℕ):ℝ:=(-1)^k*oneCube k
theorem altCube_bound (k:ℕ):|altCube k|≤oneCube k:=by simp[altCube,abs_mul,abs_neg_one_pow,abs_of_pos (oneCube_pos k)]

private theorem abel_log_sum {a:ℝ}(ha:0≤a)(hA:a<1):HasSum (fun k:ℕ=>(-a)^k*a/((k:ℝ)+1)) (log (1+a)):=by
  let f:=fun n:ℕ=>(-1:ℝ)^(n+1)*a^n/(n:ℝ)
  have H:HasSum f (log (1+a)):=by
    apply Complex.hasSum_ofReal.mp
    have Z:=Complex.hasSum_taylorSeries_log (z:=(a:ℂ)) (by simpa only[Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using hA)
    simpa only[f,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_log (show 0≤1+a by linarith),Complex.ofReal_add] using Z
  have L:HasSum (fun k=>f (k+1)) (log (1+a)):=(hasSum_nat_add_iff 1).mpr (by simpa[f] using H)
  apply L.congr_fun;intro k;unfold f;push_cast;rw[show -a= -1*a by ring,mul_pow];simp only[pow_succ];ring

theorem integrated_term_one (a:ℝ)(k:ℕ):
    integratedTerm a 1 k=(1/8)*((-a)^k*a/((k:ℝ)+1))-(1/(4*π^2))*(a^(k+1)*altCube k):=by
  have q:0<freq k:=by unfold freq;positivity
  have N:0<(k:ℝ)+1:=by positivity
  have T:freq k=((k:ℝ)+1)*(2*π):=by unfold freq;ring
  have S:sin (((k:ℝ)+1)*(2*π))=0:=by simpa only[Nat.cast_add,Nat.cast_one,sub_zero,sin_zero,neg_zero] using sin_nat_mul_two_pi_sub (0:ℝ) (k+1)
  have C:cos (((k:ℝ)+1)*(2*π))=1:=by simpa only[Nat.cast_add,Nat.cast_one] using cos_nat_mul_two_pi (k+1)
  rw[integratedTerm,weight_sine_integral q.ne',sinePrimitive,mul_one,T,S,C];unfold altCube oneCube dropWeight
  rw[show -a= -1*a by ring,mul_pow,pow_succ];field_simp[pi_ne_zero,N.ne'] <;> ring

private theorem evenCube_block (k:ℕ):oneCube (2*k+1)=(1/8)*oneCube k:=by
  unfold oneCube;push_cast
  have Q:0<(k:ℝ)+1:=by positivity
  rw[show 2*(k:ℝ)+1+1=2*((k:ℝ)+1) by ring,mul_pow];field_simp[Q.ne'] <;> ring

theorem altCube_zeta:(∑'k:ℕ,altCube k)=3/4*(riemannZeta 3).re:=by
  have E:Summable (fun k:ℕ=>oneCube (2*k)):=oneCube_summable.comp_injective (fun a b (h:2*a=2*b)=>by omega)
  have O:Summable (fun k:ℕ=>oneCube (2*k+1)):=oneCube_summable.comp_injective (fun a b (h:2*a+1=2*b+1)=>by omega)
  have A:=tsum_even_add_odd E O
  have HE (k:ℕ):altCube (2*k)=oneCube (2*k):=by unfold altCube;rw[pow_mul];norm_num
  have HO (k:ℕ):altCube (2*k+1)= -oneCube (2*k+1):=by unfold altCube;rw[pow_succ,pow_mul];norm_num
  have E':Summable (fun k:ℕ=>altCube (2*k)):=E.congr (fun k=>(HE k).symm)
  have O':Summable (fun k:ℕ=>altCube (2*k+1)):=O.neg.congr (fun k=>(HO k).symm)
  have AA:=tsum_even_add_odd E' O'
  simp_rw[HE,HO] at AA;rw[tsum_neg] at AA
  simp_rw[evenCube_block] at A AA
  rw[tsum_mul_left,oneCube_zeta] at A AA;linarith

theorem one_abel_exact {a:ℝ}(ha:0≤a)(hA:a<1):
    abelIntegral a 1=1/8*log (1+a)-1/(4*π^2)*dampedCube altCube a:=by
  have H:=abel_modes_limit ha hA (b:=1) zero_le_one le_rfl
  have C:=(dampedCube_sum altCube altCube_bound ha hA.le).hasSum
  have S:=((abel_log_sum ha hA).mul_left (1/8:ℝ)).sub (C.mul_left (1/(4*π^2)))
  apply tendsto_nhds_unique H
  convert S.tendsto_sum_nat using 1 <;> try rfl
  ext N;apply Finset.sum_congr rfl;intro k _;exact integrated_term_one a k

theorem full_F_drop_unit_value:fullFDrop 1=log 2/8-3*(riemannZeta 3).re/(16*π^2):=by
  have H:=abel_integral_limit (b:=1) zero_le_one le_rfl
  have C:=dampedCube_tendsto altCube altCube_bound
  have L:Tendsto (fun a:ℝ=>log (1+a)) (𝓝[<]1) (𝓝 (log 2)):=by
    have D:ContinuousAt (fun a:ℝ=>log (1+a)) 1:= (continuousAt_const.add continuousAt_id).log (show (1:ℝ)+1≠0 by norm_num)
    simpa only[show (1:ℝ)+1=2 by norm_num] using D.continuousWithinAt.tendsto (s:=Iio 1)
  have E:(fun a:ℝ=>abelIntegral a 1) =ᶠ[𝓝[<]1] fun a=>1/8*log (1+a)-1/(4*π^2)*dampedCube altCube a:=by
    filter_upwards[nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1) (Ioi_mem_nhds zero_lt_one),self_mem_nhdsWithin] with a hp ha
    exact one_abel_exact (show 0<a from hp).le ha
  have J:=tendsto_nhds_unique (H.congr' E) ((L.const_mul (1/8:ℝ)).sub (C.const_mul (1/(4*π^2))))
  rw[J,altCube_zeta];ring

theorem full_F_drop_unitarity_limit:Tendsto fullFDrop (𝓝[<]1) (𝓝 (log 2/8-3*(riemannZeta 3).re/(16*π^2))) :=by
  rw[←full_F_drop_unit_value]
  have H:=intervalIntegral.continuousOn_primitive_interval' (a:=(0:ℝ)) (dropDensity_closed_integrable (b:=1) zero_le_one le_rfl) (left_mem_uIcc (a:=(0:ℝ)) (b:=1))
  change Tendsto (fun b=>∫t in 0..b,dropDensity t) _ _
  apply (H 1 (right_mem_uIcc ..)).tendsto.mono_left
  apply nhdsWithin_le_iff.mpr
  filter_upwards[nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1) (Ioi_mem_nhds zero_lt_one),self_mem_nhdsWithin] with a hp ha
  rw[uIcc_of_le zero_le_one];exact ⟨(show 0<a from hp).le,(show a<1 from ha).le⟩

#print axioms full_F_drop_unitarity_limit
end
end AdS4CFT3.Scalar.SphereFlow
