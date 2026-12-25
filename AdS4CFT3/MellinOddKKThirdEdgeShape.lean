import AdS4CFT3.MellinMixedKKInwardJets
/-!
# Exact cubic edge stencil of the mixed cut

This file separates two questions: (i) which rational function is the
third descendant-subtracted CFT scalar, and (ii) which physical flat
curvature that row would imply. The scalar readout is the exact symbolic
fingerprint of the companion Mack circuit. All charge-shifting,
normalization and limiting assertions here are kernel checked as algebraic
and analytic statements. A separate bridge is necessary to certify its
identification with an independently supplied CFT block expansion.
-/
namespace AdS4CFT3.MellinOddKKThirdEdgeShape
open Real Filter
open scoped Topology
noncomputable section

/-- Fully subtracted mixed supergravity scalar row, in relative units. -/
def thirdPrimary (p : ℚ) : ℚ :=
  4*(p-1)*(p+2)*(p+4)*(35*p^4+770*p^3+6132*p^2+20680*p+24352)/
    (105*(p+5)*(2*p+11)*(2*p+13)*(2*p+15))

/-- Ratios of neighboring signed Einstein threshold vertices, and
neighboring contact vertices on the same fixed shell. -/
def thresholdStep (b : ℚ) : ℚ :=
  -((2*b+3)/(2*b+5))^2*(b+2)/(4*(b+3/2))

def contactStep (b d : ℚ) : ℚ :=
  -(b+1)*(2*b+3)/((d+1)*(4*b+2*d+13))

def H1 (m : ℚ) : ℚ := (6*m+13)/(3*(2*m+3))

def H2 (m : ℚ) : ℚ :=
  (6*m+11)*(20*m^2+60*m+37)/(15*(2*m+1)*(2*m+3)^2)

def H3 (m : ℚ) : ℚ :=
  (560*m^4+2800*m^3+4368*m^2+1796*m-455) /
    (35*(2*m-1)*(2*m+1)*(2*m+3)^2)

/-- Product of successive threshold/contact conversions. Here the shell
is m=b+3; d decreases from 2 to zero as the charge approaches the edge. -/
theorem third_row {b : ℚ} (hb : 0≤b) :
    thirdPrimary (2*b+3) *
      (thresholdStep b/contactStep b 2) *
      (thresholdStep (b+1)/contactStep (b+1) 1) *
      (thresholdStep (b+2)/contactStep (b+2) 0) = H3 (b+3) := by
  unfold thirdPrimary thresholdStep contactStep H3
  field_simp (disch:=first | positivity | linarith)
  <;> ring

/-- All factors appear at their actual, common-twist charge spacing. -/
def cubicStencil (b : ℕ) : ℚ :=
  let m:ℚ:=b+3
  (m+2)^3*(H3 m-3*H2 m+3*H1 m-1)

/-- Closed finite-spacing drift, not a continuum fit through four samples. -/
theorem finite (b : ℕ) : cubicStencil b =
    let m:ℚ:=b+3
    192*(m+2)^3*(6*m+7)/(35*(2*m-1)*(2*m+1)*(2*m+3)^2) := by
  unfold cubicStencil H3 H2 H1; dsimp only
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℚ) b])
  <;> ring

/-- With u=1/m all positive powers of m cancel before the limit. -/
def scaled (u : ℝ) : ℝ :=
  192*(1+2*u)^3*(6+7*u)/(35*(2-u)*(2+u)*(2+3*u)^2)

theorem compact (b : ℕ) : (cubicStencil b:ℝ)=scaled (1/((b:ℝ)+3)) := by
  rw [finite]; dsimp only; push_cast; unfold scaled
  field_simp (disch:=first | positivity | linarith [Nat.cast_nonneg (α:=ℝ) b])
  <;> ring

theorem limit : Tendsto (fun b => (cubicStencil b:ℝ)) atTop (𝓝 (72/35)) := by
  have u : Tendsto (fun b:ℕ=>1/((b:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(3:ℝ))))
  have c : ContinuousAt scaled 0 := by unfold scaled; fun_prop (disch:=norm_num)
  have s0 : scaled 0=72/35 := by norm_num [scaled]
  simpa only [compact,Function.comp_def,s0] using c.tendsto.comp u

/-- Separate exact finite-shell fingerprint from the continuous bulk
prediction. This CFT-side expression requires `thirdPrimary` to describe
the CFT primary for the interpretation as a physical match. -/
theorem convergences :
    Tendsto (fun b => (cubicStencil b:ℝ)) atTop (𝓝 (72/35)) ∧
    Tendsto (fun x=>6*(MellinMixedKKAllEdgeOrders.ratio x/(7/8)-
       (1+(2/3)*MellinMixedKKInwardJets.h x+
        (7/15)*(MellinMixedKKInwardJets.h x)^2))/(MellinMixedKKInwardJets.h x)^3)
      (𝓝[<] 1) (𝓝 (72/35)) := ⟨limit,MellinMixedKKInwardJets.third_fourth.1⟩

#print axioms third_row
#print axioms convergences
end
end AdS4CFT3.MellinOddKKThirdEdgeShape
