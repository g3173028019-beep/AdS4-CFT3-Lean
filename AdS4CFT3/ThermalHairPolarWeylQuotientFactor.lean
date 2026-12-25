import Mathlib

/-!
# Local meromorphic factor of the actual analytic two-source quotient

The pole degree is the excess Dirichlet determinant zero order
over scalar numerator zero order. The factor remains nonzero
at the real frequency, without assuming the matrix kernel simple.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter Complex
open scoped Topology

theorem analytic_quotient_factor {D N:ℂ→ℂ} {a:ℂ}
    (Da:AnalyticAt ℂ D a) (Na:AnalyticAt ℂ N a)
    (Dn:¬∀ᶠ z in 𝓝 a,D z=0) (Nn:¬∀ᶠ z in 𝓝 a,N z=0):
    ∃d n:ℕ,∃g:ℂ→ℂ,AnalyticAt ℂ g a∧g a≠0∧
      (∀ᶠ z in 𝓝[≠]a,N z/D z=(z-a)^n/(z-a)^d*g z)∧
      (D a=0↔0<d)∧(N a=0↔0<n):=by
  obtain ⟨d,p,P,pn,dp⟩:=Da.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr Dn
  obtain ⟨n,q,Q,qn,nq⟩:=Na.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr Nn
  let g:=fun z=>q z/p z
  refine ⟨d,n,g,Q.div P pn,div_ne_zero qn pn,?_,?_,?_⟩
  · filter_upwards [dp.filter_mono nhdsWithin_le_nhds,nq.filter_mono nhdsWithin_le_nhds,
      (P.continuousAt.eventually_ne pn).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z hd hn hp hz
    have h:(z-a:ℂ)≠0:=by apply sub_ne_zero.mpr;exact hz
    rw [hd,hn]
    simp only [smul_eq_mul,g]
    field_simp [pow_ne_zero _ h,hp]
  · have eq:=dp.self_of_nhds
    rw [eq,sub_self,smul_eq_mul,mul_eq_zero]
    simp [pn,zero_pow_eq_zero]
  · have eq:=nq.self_of_nhds
    rw [eq,sub_self,smul_eq_mul,mul_eq_zero]
    simp [qn,zero_pow_eq_zero]

theorem analytic_quotient_visible_factor {D N g:ℂ→ℂ} {a:ℂ} {d n:ℕ}
    (hn:n<d)
    (F:∀ᶠ z in 𝓝[≠]a,N z/D z=(z-a)^n/(z-a)^d*g z):
    ∀ᶠ z in 𝓝[≠]a,N z/D z=g z/(z-a)^(d-n):=by
  filter_upwards [F,self_mem_nhdsWithin] with z h hz
  have ne:(z-a:ℂ)≠0:=sub_ne_zero.mpr hz
  have H:(z-a)^d=(z-a)^(d-n)*(z-a)^n:=by rw [←pow_add,Nat.sub_add_cancel hn.le]
  rw [h,H]
  field_simp [pow_ne_zero _ ne] <;> ring

theorem analytic_quotient_removable_factor {D N g:ℂ→ℂ} {a:ℂ} {d n:ℕ}
    (hn:d≤n)
    (F:∀ᶠ z in 𝓝[≠]a,N z/D z=(z-a)^n/(z-a)^d*g z):
    ∀ᶠ z in 𝓝[≠]a,N z/D z=(z-a)^(n-d)*g z:=by
  filter_upwards [F,self_mem_nhdsWithin] with z h hz
  have ne:(z-a:ℂ)≠0:=sub_ne_zero.mpr hz
  have H:(z-a)^n=(z-a)^(n-d)*(z-a)^d:=by rw [←pow_add,Nat.sub_add_cancel hn]
  rw [h,H]
  field_simp [pow_ne_zero _ ne] <;> ring

#print axioms analytic_quotient_factor
#print axioms analytic_quotient_visible_factor
#print axioms analytic_quotient_removable_factor
end AdS4CFT3.Scalar.Thermal.Polar
