import AdS4CFT3.MellinOddKKSixthPhysicalSlice
import AdS4CFT3.MellinOddKKFifthEdgeForecast
import AdS4CFT3.MellinMixedKKPositiveEdgeData
/-!
# A sixth inward derivative: actual bulk optics and the CFT test it implies

The sixth candidate determines a rational fixed-shell sixth difference,
whose limiting coefficient equals the independently derived sixth
derivative of the 11D cut. At finite shell the fifth ancestor samples
*p+2*, not p, so two distinct CFT dynamical inputs are explicitly
required. Only the first sixth-order scalar has already been verified
without access to an all-charge sixth radial identity.
-/
namespace AdS4CFT3.MellinOddKKSixthEdgeForecast
open Real Filter Finset
open scoped Topology
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKThirdEdgeShape (H1 H2 H3 thresholdStep contactStep)
open MellinOddKKFourthEdgeDrift (H4)
open MellinOddKKFifthEdgeForecast (H5)
open MellinOddKKSixthTriangle (scalar)
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

def H6 (m:ℚ):ℚ:=(512512*m^9-256256*m^8-6662656*m^7-1208064*m^6+24426688*m^5+
 14167712*m^4-21170592*m^3-14803952*m^2+1066418*m+549815)/
 (1001*(2*m-7)*(2*m-5)*(2*m-3)*(2*m-1)^2*(2*m+1)^2*(2*m+3)^2)

def vertex (b:ℚ):ℚ:=(thresholdStep b/contactStep b 5)*MellinOddKKFifthEdgeForecast.vertex (b+1)

theorem transported {b:ℚ} (hb:0≤b):scalar (2*b+3)*vertex b=H6 (b+6) :=by
  unfold scalar vertex MellinOddKKFifthEdgeForecast.vertex thresholdStep contactStep H6
  field_simp (disch:=first|positivity|linarith) <;> ring

def tail (m:ℚ):ℚ:=15*H4 m-20*H3 m+15*H2 m-6*H1 m+1
def predicted (m:ℚ):ℚ:=(m+2)^6*(H6 m-6*H5 m+tail m)
def measured (b:ℕ):ℚ:=
  let m:ℚ:=b+6
  (m+2)^6*(spectrum (oddCharge b) 6 0*vertex b-
    6*(spectrum (oddCharge (b+1)) 5 0*MellinOddKKFifthEdgeForecast.vertex ((b:ℚ)+1))+tail m)

def closed (m:ℚ):ℚ:=15360*(m+2)^6*(4184*m^3+3340*m^2+1018*m-2107)/
 (1001*(2*m-7)*(2*m-5)*(2*m-3)*(2*m-1)^2*(2*m+1)^2*(2*m+3)^2)

theorem explicit {m:ℚ} (hm:6≤m):predicted m=closed m :=by
  unfold predicted closed H6 H5 tail H4 H3 H2 H1
  field_simp (disch:=first|positivity|linarith) <;> ring

theorem at_charge {b:ℕ} (six:spectrum (oddCharge b) 6 0=scalar (oddCharge b))
    (five:spectrum (oddCharge (b+1)) 5 0=MellinOddKKFifthTriangle.scalar (oddCharge (b+1))):
    measured b=closed ((b:ℚ)+6):=by
  rw [←explicit (by linarith [Nat.cast_nonneg (α:=ℚ) b])]
  unfold measured predicted
  rw [six,five];simp only [oddCharge,Nat.cast_add,Nat.cast_one]
  rw [transported (Nat.cast_nonneg _),MellinOddKKFifthEdgeForecast.transported
    (show 0≤(b:ℚ)+1 by positivity)]
  ring_nf

def compact (t:ℝ):ℝ:=15360*(1+2*t)^6*(4184+3340*t+1018*t^2-2107*t^3)/
  (1001*(2-7*t)*(2-5*t)*(2-3*t)*(2-t)^2*(2+t)^2*(2+3*t)^2)

theorem reciprocal {m:ℝ} (hm:6≤m):
    15360*(m+2)^6*(4184*m^3+3340*m^2+1018*m-2107)/
     (1001*(2*m-7)*(2*m-5)*(2*m-3)*(2*m-1)^2*(2*m+1)^2*(2*m+3)^2)=compact m⁻¹:=by
  have mp:0<m:=by linarith
  have a:7/m<2:=(div_lt_iff₀ mp).2 (by linarith)
  have b:5/m<2:=(div_lt_iff₀ mp).2 (by linarith)
  have c:3/m<2:=(div_lt_iff₀ mp).2 (by linarith)
  have d:1/m<2:=(div_lt_iff₀ mp).2 (by linarith)
  unfold compact
  simp only [←div_eq_mul_inv,←one_div]
  field_simp (disch:=first|positivity|linarith) <;> ring

theorem forecast:Tendsto (fun b:ℕ=>(closed ((b:ℚ)+6):ℝ)) atTop (𝓝 (125520/1001)) :=by
  have u:Tendsto (fun b:ℕ=>((b:ℝ)+6)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(6:ℝ))))
  have A:ContinuousAt compact 0:=by unfold compact;fun_prop (disch:=norm_num)
  have v:compact 0=125520/1001:=by norm_num [compact]
  have t (b:ℕ):(closed ((b:ℚ)+6):ℝ)=compact ((b:ℝ)+6)⁻¹:=by
    unfold closed;push_cast;exact reciprocal (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  simpa only [t,Function.comp_def,v] using A.tendsto.comp u

def optical (x:ℝ):ℝ:=720*(ratio x/(7/8)-
  (1+(2/3)*h x+(7/15)*h x^2+(12/35)*h x^3+(83/315)*h x^4+(146/693)*h x^5))/h x^6

theorem sixth_bulk:jet 6=523/3003 :=by
  have h:=MellinMixedKKPositiveEdgeData.recurrence 5
  have w:=MellinMixedKKInwardJets.first_six.2.2.2.2.2
  norm_num [w] at h;linarith

theorem independent:Tendsto optical (𝓝[<] 1) (𝓝 (125520/1001)) :=by
  obtain ⟨a,b,c,d,e,f⟩:=MellinMixedKKInwardJets.first_six
  have L:=(tendsto_const_nhds (x:=(720:ℝ))).mul (MellinMixedKKInwardJets.inward 6)
  convert! L using 1
  · ext x;norm_num [optical,sum_range_succ,a,b,c,d,e,f];ring
  · norm_num [sixth_bulk]

#print axioms at_charge
#print axioms independent
end
end AdS4CFT3.MellinOddKKSixthEdgeForecast
