import AdS4CFT3.MellinOddKKThirdEdgeShape
import AdS4CFT3.MellinOddKKChargeReadout
/-!
# Complete bridge contract for the proposed third radial row

The reduced polynomial pair below is the exact rational-arithmetic output
of the Barnes/Mack symbolic program. Unlike the small scalar and spin-two
certificates, this file does NOT claim that a full kernel reduction of the
third row has been obtained. It isolates that single equality in
`ThirdRowCertified` and proves what follows from it: the finite-shell
germ, its charge valuation, and the continuum third inward difference
agreeing with the independent bulk derivative. No fit, extrapolation
or additional asymptotic uniformity assumption is used in the transport.
-/
namespace AdS4CFT3.MellinOddKKThirdFingerprintContract
open Filter Asymptotics
open scoped Topology
open MellinChargeGermCertificate MellinChargePolynomialKernel
open MellinOddKKChargeCircuit (primary)
open MellinOddKKChargeReadout (spectrum primary_read)
open MellinOddKKChargeValuation (oddCharge oddCharge_atTop radialAngularPower valuation)
open MellinOddKKThirdEdgeShape (thirdPrimary H1 H2 H3 thresholdStep contactStep cubicStencil)

/-- Low coefficients first, monic denominator; this exposes the
proposed certificate to independent checking. -/
def numerator:P:=[-97408/105,-19456/35,57032/105,66928/105,5260/21,718/15,9/2,1/6]
def denominator:P:=[10725/8,7175/8,893/4,49/2,1]
def pair:RF:=⟨numerator,denominator⟩

def ThirdRowCertified : Prop := (primary Entry.charge 3 0).rf=pair

theorem pair_formula {p:ℚ} (hp:1<p) : pair.at p=thirdPrimary p := by
  unfold RF.at pair numerator denominator thirdPrimary
  dsimp only
  simp only [eval]
  have p0:0<p:=by linarith
  field_simp (disch:=positivity);ring

/-- Extracting highest nonzero terms includes exact removal of possible
trailing zeroes and yields the absolute cubic-charge normalization. -/
theorem candidate_power : valuation pair=some (3,1/6):=by decide +kernel

theorem scalar_germ (check:ThirdRowCertified) : (fun p=>spectrum p 3 0) =ᶠ[atTop] thirdPrimary := by
  change (primary Entry.charge 3 0).rf=pair at check
  have E:=Entry.result _ (show (primary Entry.charge 3 0).rf=⟨numerator,denominator⟩ from check)
  filter_upwards [E,eventually_gt_atTop (1:ℚ)] with p hp hpos
  simp only [primary_read,Entry.charge_val] at hp
  exact hp.trans (pair_formula hpos)

theorem cubic_growth (check:ThirdRowCertified) :
    (fun b=>spectrum (oddCharge b) 3 0) ~[atTop] (fun b=>(1/6:ℚ)*oddCharge b^(3:ℤ)) := by
  have rr : radialAngularPower 3 0=some (3,1/6) := by
    unfold radialAngularPower MellinOddKKChargeValuation.row
    rw [show (primary Entry.charge 3 0).rf=pair from check,candidate_power]
  have out:=MellinOddKKChargeReadout.large_odd 3 0
  rw [rr] at out;exact out.2

/-- Restore neighboring Einstein and contact vertex ratios on m=b+3
before comparing to adjacent edge values. -/
def converted (b:ℕ) : ℚ :=
  spectrum (oddCharge b) 3 0 *
    (thresholdStep b/contactStep b 2) *
    (thresholdStep ((b:ℚ)+1)/contactStep ((b:ℚ)+1) 1) *
    (thresholdStep ((b:ℚ)+2)/contactStep ((b:ℚ)+2) 0)

theorem on_lattice (check:ThirdRowCertified) :
    converted =ᶠ[atTop] (fun b:ℕ=>H3 ((b:ℚ)+3)) := by
  filter_upwards [oddCharge_atTop.eventually (scalar_germ check)] with b hb
  unfold converted
  rw [show spectrum (oddCharge b) 3 0=thirdPrimary (oddCharge b) from hb,oddCharge]
  exact MellinOddKKThirdEdgeShape.third_row (Nat.cast_nonneg b)

def finiteCFT (b:ℕ) : ℚ :=
  let m:ℚ:=b+3
  (m+2)^3*(converted b-3*H2 m+3*H1 m-1)

theorem finite_eq (check:ThirdRowCertified) :
    finiteCFT =ᶠ[atTop] cubicStencil := by
  filter_upwards [on_lattice check] with b eq
  unfold finiteCFT cubicStencil;dsimp only
  rw [eq]

/-- The sole unverified computation is named in the premise. Neither
the input nor its conditional use is an axiom of the development. -/
theorem match_if_checked (check:ThirdRowCertified) :
    Tendsto (fun b=>(finiteCFT b:ℝ)) atTop (𝓝 (72/35)) ∧
    Tendsto (fun x=>6*(MellinMixedKKAllEdgeOrders.ratio x/(7/8)-
       (1+(2/3)*MellinMixedKKInwardJets.h x+
        (7/15)*(MellinMixedKKInwardJets.h x)^2))/(MellinMixedKKInwardJets.h x)^3)
      (𝓝[<] 1) (𝓝 (72/35)) := by
  obtain ⟨L,R⟩:=MellinOddKKThirdEdgeShape.convergences
  refine ⟨L.congr' ?_,R⟩
  filter_upwards [finite_eq check] with b hb
  exact congrArg (fun x:ℚ=>(x:ℝ)) hb.symm

#print axioms pair_formula
#print axioms match_if_checked
end AdS4CFT3.MellinOddKKThirdFingerprintContract
