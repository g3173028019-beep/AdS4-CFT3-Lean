import AdS4CFT3.MellinOddKKFifthTriangle
import AdS4CFT3.MellinOddKKFourthEdgeDrift
/-!
# Fifth CFT edge forecast and independent mixed eleven-dimensional optical check

The complete spin-ten candidate gives a fixed-shell fifth difference
whose predicted limit is 5840/231. The optical fifth derivative equals
this number without a CFT assumption. This file **does not** certify
that the proposed fifth CFT primary is correct for every odd charge.
An explicit dynamical hypothesis is needed for the all-tower claim.
-/
namespace AdS4CFT3.MellinOddKKFifthEdgeForecast
open Real Filter Finset
open scoped Topology
open MellinOddKKThirdEdgeShape (H1 H2 H3 thresholdStep contactStep)
open MellinOddKKFourthEdgeDrift (H4)
open MellinOddKKFifthTriangle (scalar)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinMixedKKInwardJets (h jet)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

def H5 (m:ℚ):ℚ:=(6*m+5)*(4928*m^6+9856*m^5-28336*m^4-61248*m^3+18876*m^2+62312*m+11567)/
  (231*(2*m-5)*(2*m-3)*(2*m-1)*(2*m+1)^2*(2*m+3)^2)

def vertex (b:ℚ):ℚ:=(thresholdStep b/contactStep b 4)*(thresholdStep (b+1)/contactStep (b+1) 3)*
  (thresholdStep (b+2)/contactStep (b+2) 2)*(thresholdStep (b+3)/contactStep (b+3) 1)*
  (thresholdStep (b+4)/contactStep (b+4) 0)

theorem transported {b:ℚ} (hb:0≤b):scalar (2*b+3)*vertex b=H5 (b+5):=by
  unfold scalar vertex thresholdStep contactStep H5
  field_simp (disch:=first|positivity|linarith);ring

def stencil (m:ℚ):ℚ:=(m+2)^5*(H5 m-5*H4 m+10*H3 m-10*H2 m+5*H1 m-1)
def cft (b:ℕ):ℚ:=
  let m:ℚ:=b+5
  (m+2)^5*(spectrum (oddCharge b) 5 0*vertex b-5*H4 m+10*H3 m-10*H2 m+5*H1 m-1)
def closed (m:ℚ):ℚ:=2560*(m+2)^5*(292*m^2+400*m+199)/
  (231*(2*m-5)*(2*m-3)*(2*m-1)*(2*m+1)^2*(2*m+3)^2)

theorem explicit {m:ℚ} (hm:5≤m):stencil m=closed m := by
  unfold stencil H5 H4 H3 H2 H1 closed
  field_simp (disch:=first|positivity|linarith);ring

/-- The measured discrete answer when, and only where, the dynamical
fifth scalar has been independently certified. -/
theorem charge_specific {b:ℕ} (cert:spectrum (oddCharge b) 5 0=scalar (oddCharge b)):
    cft b=closed ((b:ℚ)+5) := by
  rw [←explicit (by linarith [Nat.cast_nonneg (α:=ℚ) b])]
  unfold cft stencil
  rw [cert,oddCharge,transported (Nat.cast_nonneg _)]

def compact (t:ℝ):ℝ:=2560*(1+2*t)^5*(292+400*t+199*t^2)/
  (231*(2-5*t)*(2-3*t)*(2-t)*(2+t)^2*(2+3*t)^2)

theorem chart (b:ℕ):(closed ((b:ℚ)+5):ℝ)=compact (1/((b:ℝ)+5)) := by
  unfold closed compact;push_cast
  have x:0<(b:ℝ)+5:=by positivity
  have a:5/((b:ℝ)+5)<2:=(div_lt_iff₀ x).2 (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have c:3/((b:ℝ)+5)<2:=(div_lt_iff₀ x).2 (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have d:1/((b:ℝ)+5)<2:=(div_lt_iff₀ x).2 (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  field_simp (disch:=first|positivity|linarith [(Nat.cast_nonneg b:0≤(b:ℝ))])

theorem forecast:Tendsto (fun b:ℕ=>(closed ((b:ℚ)+5):ℝ)) atTop (𝓝 (5840/231)) := by
  have u:Tendsto (fun b:ℕ=>1/((b:ℝ)+5)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(5:ℝ))))
  have c:ContinuousAt compact 0:=by unfold compact;fun_prop (disch:=norm_num)
  have v:compact 0=5840/231:=by norm_num [compact]
  simpa only [chart,Function.comp_def,v] using c.tendsto.comp u

def optical (x:ℝ):ℝ:=120*(ratio x/(7/8)-
  (1+(2/3)*h x+(7/15)*h x^2+(12/35)*h x^3+(83/315)*h x^4))/h x^5

theorem independent:Tendsto optical (𝓝[<] 1) (𝓝 (5840/231)) := by
  obtain ⟨a,b,c,d,e,f⟩:=MellinMixedKKInwardJets.first_six
  have L:=(tendsto_const_nhds (x:=(120:ℝ))).mul (MellinMixedKKInwardJets.inward 5)
  convert! L using 1
  · ext x;norm_num [optical,sum_range_succ,a,b,c,d,e,f];ring
  · norm_num [f]

def Certified:Prop:=∀b:ℕ,spectrum (oddCharge b) 5 0=scalar (oddCharge b)

theorem matched_if (proof:Certified):
    Tendsto (fun b=>(cft b:ℝ)) atTop (𝓝 (5840/231)) ∧ Tendsto optical (𝓝[<] 1) (𝓝 (5840/231)) := by
  exact ⟨forecast.congr' (.of_forall (fun b=>congrArg (fun t:ℚ=>(t:ℝ)) (charge_specific (proof b)).symm)),independent⟩

#print axioms independent
#print axioms matched_if
end
end AdS4CFT3.MellinOddKKFifthEdgeForecast
