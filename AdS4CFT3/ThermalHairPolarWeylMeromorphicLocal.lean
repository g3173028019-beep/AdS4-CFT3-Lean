import AdS4CFT3.ThermalHairPolarWeylPoleSides
import AdS4CFT3.ThermalHairPolarWeylQuotientFactor

/-!
# Visible and dark determinant zeros of a real anti-Herglotz response

This is the exact analytic quotient alternative used for the
finite-hair two-source response. Non-removable poles must
have one excess determinant order and positive residue.
Coincident zeros whose numerator order is at least as large
are removable in the scalar readout; a genuine source
matrix singularity need not be visible in that response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter Complex
open scoped Topology

structure QuotientOrders (D N:ℂ→ℂ) (a:ℂ) where
  determinantOrder : ℕ
  numeratorOrder : ℕ
  coefficient : ℂ→ℂ
  analytic : AnalyticAt ℂ coefficient a
  nonzero : coefficient a≠0
  factor : ∀ᶠ z in 𝓝[≠]a,N z/D z=(z-a)^numeratorOrder/(z-a)^determinantOrder*coefficient z
  determinantZero : D a=0↔0<determinantOrder
  numeratorZero : N a=0↔0<numeratorOrder

theorem quotient_orders_exist {D N:ℂ→ℂ} {a:ℂ}
    (Da:AnalyticAt ℂ D a) (Na:AnalyticAt ℂ N a)
    (Dn:¬∀ᶠ z in 𝓝 a,D z=0) (Nn:¬∀ᶠ z in 𝓝 a,N z=0):
    Nonempty (QuotientOrders D N a):=by
  obtain ⟨d,n,g,G,gn,F,D0,N0⟩:=analytic_quotient_factor Da Na Dn Nn
  exact ⟨⟨d,n,g,G,gn,F,D0,N0⟩⟩

theorem visible_excess_is_one {D N:ℂ→ℂ} {a:ℝ} (P:QuotientOrders D N (a:ℂ))
    (visible:P.numeratorOrder<P.determinantOrder)
    (S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(N z/D z).im≤0)
    (R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(N ((a:ℂ)+(t:ℂ))/D ((a:ℂ)+(t:ℂ))).im=0):
    P.determinantOrder=P.numeratorOrder+1 ∧
      0<(P.coefficient (a:ℂ)).re ∧ (P.coefficient (a:ℂ)).im=0 ∧
      Tendsto (fun r:ℝ=>(N (r:ℂ)/D (r:ℂ)).re) (𝓝[>]a) atTop ∧
      Tendsto (fun r:ℝ=>(N (r:ℂ)/D (r:ℂ)).re) (𝓝[<]a) atBot:=by
  have kp:0<P.determinantOrder-P.numeratorOrder:=Nat.sub_pos_of_lt visible
  have F:=analytic_quotient_visible_factor visible P.factor
  obtain ⟨one,c,real⟩:=visible_weyl_pole_simple_positive kp P.analytic.continuousAt P.nonzero F S R
  have sides:=simple_positive_residue_weyl_sides P.analytic.continuousAt c
    (by simpa only [one,pow_one] using F)
  refine ⟨?_,c,real,sides⟩
  omega

theorem dark_quotient_extends {D N:ℂ→ℂ} {a:ℂ} (P:QuotientOrders D N a)
    (dark:P.determinantOrder≤P.numeratorOrder):
    ∃G:ℂ→ℂ,AnalyticAt ℂ G a ∧
      (∀ᶠ z in 𝓝[≠]a,N z/D z=G z):=by
  refine ⟨fun z=>(z-a)^(P.numeratorOrder-P.determinantOrder)*P.coefficient z,
    ((analyticAt_id.sub analyticAt_const).pow _).mul P.analytic,?_⟩
  exact analytic_quotient_removable_factor dark P.factor

theorem determinant_root_quotient_alternative {D N:ℂ→ℂ} {a:ℝ}
    (Da:AnalyticAt ℂ D (a:ℂ)) (Na:AnalyticAt ℂ N (a:ℂ))
    (Dn:¬∀ᶠ z in 𝓝 (a:ℂ),D z=0) (Nn:¬∀ᶠ z in 𝓝 (a:ℂ),N z=0)
    (root:D (a:ℂ)=0)
    (S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(N z/D z).im≤0)
    (R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(N ((a:ℂ)+(t:ℂ))/D ((a:ℂ)+(t:ℂ))).im=0):
    (∃G:ℂ→ℂ,AnalyticAt ℂ G (a:ℂ)∧∀ᶠ z in 𝓝[≠](a:ℂ),N z/D z=G z)∨
    (∃g:ℂ→ℂ,AnalyticAt ℂ g (a:ℂ) ∧ 0<(g (a:ℂ)).re ∧ (g (a:ℂ)).im=0 ∧
      (∀ᶠ z in 𝓝[≠](a:ℂ),N z/D z=g z/(z-(a:ℂ))) ∧
      Tendsto (fun r:ℝ=>(N (r:ℂ)/D (r:ℂ)).re) (𝓝[>]a) atTop ∧
      Tendsto (fun r:ℝ=>(N (r:ℂ)/D (r:ℂ)).re) (𝓝[<]a) atBot):=by
  obtain ⟨P⟩:=quotient_orders_exist Da Na Dn Nn
  by_cases dark:P.determinantOrder≤P.numeratorOrder
  · exact Or.inl (dark_quotient_extends P dark)
  · have visible:=lt_of_not_ge dark
    obtain ⟨order,c,real,right,left⟩:=visible_excess_is_one P visible S R
    have e:P.determinantOrder-P.numeratorOrder=1:=by omega
    have F:=analytic_quotient_visible_factor visible P.factor
    exact Or.inr ⟨P.coefficient,P.analytic,c,real,by simpa only [e,pow_one] using F,right,left⟩

#print axioms determinant_root_quotient_alternative
end AdS4CFT3.Scalar.Thermal.Polar
