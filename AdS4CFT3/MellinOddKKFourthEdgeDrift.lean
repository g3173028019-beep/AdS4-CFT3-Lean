import AdS4CFT3.MellinOddKKFourthTriangle
import AdS4CFT3.MellinOddKKThirdEdgeShape
/-!
# Exact quartic finite-spacing optical test for the fourth radial candidate

Convert all five neighboring primary/contact ratios to the *same*
mixed KK shell, keeping the four charge-dependent vertex conversion factors.
The resulting fourth finite difference has an explicitly positive drift
above its independent bulk prediction. The physical identification with
the CFT spectrum is kept separate from this rational transport calculation.
-/
namespace AdS4CFT3.MellinOddKKFourthEdgeDrift
open Filter Real
open scoped Topology
open MellinOddKKThirdEdgeShape (thresholdStep contactStep H1 H2 H3)
open MellinOddKKFourthTriangle (scalar)
open MellinMixedKKInwardJets (h)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

def H4 (m:ℚ):ℚ:=(6*m+7)*(1120*m^5+3920*m^4+1232*m^3-6184*m^2-3706*m+405)/
  (105*(2*m-3)*(2*m-1)*(2*m+1)^2*(2*m+3)^2)

theorem transfer {b:ℚ} (hb:0≤b) :
  scalar (2*b+3)*(thresholdStep b/contactStep b 3)*
    (thresholdStep (b+1)/contactStep (b+1) 2)*(thresholdStep (b+2)/contactStep (b+2) 1)*
    (thresholdStep (b+3)/contactStep (b+3) 0)=H4 (b+4) := by
  unfold scalar thresholdStep contactStep H4
  field_simp (disch:=first|positivity|linarith);ring

def stencil (b:ℕ):ℚ:=
  let m:ℚ:=b+4
  (m+2)^4*(H4 m-4*H3 m+6*H2 m-4*H1 m+1)

def closed (m:ℚ):ℚ:=128*(m+2)^4*(332*m^2+496*m+189)/
  (105*(2*m-3)*(2*m-1)*(2*m+1)^2*(2*m+3)^2)

theorem evaluated (b:ℕ):stencil b=closed ((b:ℚ)+4) := by
  unfold stencil H4 H3 H2 H1 closed;dsimp only
  field_simp (disch:=first|positivity|linarith [(Nat.cast_nonneg b:0≤(b:ℚ))]);ring

/-- Taylor (rather than derivative) coefficient error at a fixed shell. -/
def drift (m:ℝ):ℝ:=(39808*m^5+203296*m^4+411200*m^3+418492*m^2+217768*m+46143)/
  (315*(2*m-3)*(2*m-1)*(2*m+1)^2*(2*m+3)^2)

theorem difference (b:ℕ):((stencil b:ℚ):ℝ)/24=83/315+drift ((b:ℝ)+4) := by
  rw [evaluated];unfold closed drift;push_cast
  field_simp (disch:=first|positivity|linarith [(Nat.cast_nonneg b:0≤(b:ℝ))]);ring

theorem positive {m:ℝ} (hm:4≤m):0<drift m := by
  unfold drift
  have p:0<m:=by linarith
  positivity [show 0<2*m-3 by linarith,show 0<2*m-1 by linarith]

def scaled (u:ℝ):ℝ:=128*(1+2*u)^4*(332+496*u+189*u^2)/
  (105*(2-3*u)*(2-u)*(2+u)^2*(2+3*u)^2)

theorem compact (b:ℕ):((stencil b:ℚ):ℝ)=scaled (1/((b:ℝ)+4)) := by
  rw [evaluated];unfold scaled closed;push_cast
  have p:0<(b:ℝ)+4:=by positivity
  have q:3/((b:ℝ)+4)<2:=(div_lt_iff₀ p).2 (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have v:1/((b:ℝ)+4)<2:=(div_lt_iff₀ p).2 (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  field_simp (disch:=first|positivity|linarith [(Nat.cast_nonneg b:0≤(b:ℝ))])

theorem bulk_and_stencil :
    Tendsto (fun b=>(stencil b:ℝ)) atTop (𝓝 (664/105)) ∧
    Tendsto (fun x=>24*(ratio x/(7/8)-
      (1+(2/3)*h x+(7/15)*h x^2+(12/35)*h x^3))/h x^4) (𝓝[<] 1) (𝓝 (664/105)) := by
  have u:Tendsto (fun b:ℕ=>1/((b:ℝ)+4)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(4:ℝ))))
  have c:ContinuousAt scaled 0:=by unfold scaled;fun_prop (disch:=norm_num)
  have z:scaled 0=664/105:=by norm_num [scaled]
  exact ⟨by simpa only [compact,Function.comp_def,z] using c.tendsto.comp u,
    MellinMixedKKInwardJets.third_fourth.2⟩

#print axioms evaluated
#print axioms bulk_and_stencil
end
end AdS4CFT3.MellinOddKKFourthEdgeDrift
