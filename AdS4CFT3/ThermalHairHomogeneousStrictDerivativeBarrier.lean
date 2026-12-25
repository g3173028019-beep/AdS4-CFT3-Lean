import AdS4CFT3.ThermalHairHomogeneousBFRatioDerivative

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem strict_derivative_barrier
    {R:ℝ} {f:ℝ→ℝ}
    (D:∀r>R,DifferentiableAt ℝ f r)
    (tip:∀ᶠ r in 𝓝[>]R,f r<0)
    (barrier:∀r>R,0≤f r→deriv f r<0):
    ∀r>R,f r<0:=by
  intro r hr
  by_contra! bad
  have near : ∀ᶠ t in 𝓝[>]R,t∈Ioo R r:=Ioo_mem_nhdsGT hr
  obtain ⟨t,ht⟩:=(near.and tip).exists
  have tr:t<r:=ht.1.2
  have rt:R<t:=ht.1.1
  have tc:f t<0:=ht.2
  let A: Set ℝ:={q∈Icc t r | 0≤f q}
  have Ar:r∈A:=⟨⟨tr.le,le_rfl⟩,bad⟩
  have AN:A.Nonempty:=⟨r,Ar⟩
  have bounded:BddBelow A:=⟨t,fun q hq=>hq.1.1⟩
  have continuous:ContinuousOn f (Icc t r):=fun q hq=>(D q (rt.trans_le hq.1)).continuousAt.continuousWithinAt
  have closed:IsClosed A:=continuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have M:sInf A∈A:=closed.csInf_mem AN bounded
  let a:=sInf A
  have ta:t<a:=by
    by_contra! h
    have e:a=t:=le_antisymm h M.1.1
    exact tc.not_ge (e ▸ M.2)
  have ar:a≤r:=M.1.2
  have ra:R<a:=rt.trans ta
  have left:∀ᶠ q in 𝓝[<]a,f q<0:=by
    filter_upwards [Ioo_mem_nhdsLT ta] with q hq
    by_contra! h
    have qa:q∈A:=⟨⟨hq.1.le,hq.2.le.trans ar⟩,h⟩
    exact hq.2.not_ge (csInf_le bounded qa)
  have q0:0≤f a:=M.2
  have d:=barrier a ra q0
  have DL:HasDerivWithinAt f (deriv f a) (Iio a) a:=(D a ra).hasDerivAt.hasDerivWithinAt
  have pos:0≤deriv f a:=by
    have Q:∀ᶠ q in 𝓝[<]a,0≤(f q-f a)/(q-a):=by
      filter_upwards [left,self_mem_nhdsWithin] with q hq qa
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (hq.le.trans q0)) (sub_nonpos.mpr qa.le)
    exact ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show a∉Iio a by simp)).mp DL) (by
      apply Q.mono
      intro q hq
      simpa [slope,div_eq_mul_inv,mul_comm] using hq)
  exact d.not_ge pos

#print axioms strict_derivative_barrier
end AdS4CFT3.Scalar.Thermal.Homogeneous
