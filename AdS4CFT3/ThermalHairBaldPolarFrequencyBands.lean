import AdS4CFT3.ThermalHairBaldPolarFundamentalMode

/-!
# Which exact massless-saddle modes ring and which purely decay?

A compact quotient need not share the continuous hyperbolic-plane
threshold λ=1/4. For a genuine eigenvalue below 1/4 the two fundamental
longitudinal modes are purely damped with rates in (0,1). Above that
threshold they are conjugate oscillatory modes with decay rate 1/2.
At λ=1/4 the two exponents coalesce; algebraic frequency degeneracy is
not by itself an order-two Green pole or a logarithmic time solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Complex Real

def upperRoot (lam : ℝ) := -(1/2:ℂ)+(Real.sqrt (lam-1/4):ℂ)*I
def lowerRoot (lam : ℝ) := -(1/2:ℂ)-(Real.sqrt (lam-1/4):ℂ)*I
def slowRoot (lam : ℝ) := -(1/2:ℝ)+Real.sqrt (1/4-lam)
def fastRoot (lam : ℝ) := -(1/2:ℝ)-Real.sqrt (1/4-lam)

theorem ringing (lam : ℝ) (cut : 1/4≤lam) :
    (upperRoot lam)^2+upperRoot lam+(lam:ℂ)=0 ∧
    (lowerRoot lam)^2+lowerRoot lam+(lam:ℂ)=0 ∧
    (upperRoot lam).re= -1/2 ∧ (lowerRoot lam).re= -1/2 ∧
    (upperRoot lam).im=Real.sqrt (lam-1/4) ∧ (lowerRoot lam).im= -Real.sqrt (lam-1/4) := by
  have s:=Real.sq_sqrt (sub_nonneg.mpr cut)
  constructor
  · apply Complex.ext <;> norm_num [upperRoot,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith
  constructor
  · apply Complex.ext <;> norm_num [lowerRoot,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith
  norm_num [upperRoot,lowerRoot,Complex.mul_re,Complex.mul_im]

theorem light_harmonic (lam : ℝ) (lp : 0<lam) (low : lam<1/4) :
    (slowRoot lam)^2+slowRoot lam+lam=0 ∧ (fastRoot lam)^2+fastRoot lam+lam=0 ∧
    -1<fastRoot lam ∧ fastRoot lam< -1/2 ∧ -1/2<slowRoot lam ∧ slowRoot lam<0 := by
  have s:=Real.sq_sqrt (sub_nonneg.mpr low.le);have sp:=Real.sqrt_pos.mpr (sub_pos.mpr low)
  have sb:Real.sqrt (1/4-lam)<1/2:=by nlinarith [sq_nonneg (Real.sqrt (1/4-lam)-1/2)]
  dsimp [slowRoot,fastRoot];exact ⟨by nlinarith,by nlinarith,by linarith,by linarith,by linarith,by linarith⟩

theorem double_threshold : upperRoot (1/4)=lowerRoot (1/4) ∧
    upperRoot (1/4)= -(1/2:ℂ) ∧ ∀z : ℂ,z^2+z+(1/4)=0 ↔ z= -(1/2:ℂ) := by
  refine ⟨by norm_num [upperRoot,lowerRoot],by norm_num [upperRoot],?_⟩
  intro z;constructor
  · intro e;have d:(z+1/2)^2=0:=by linear_combination (norm:=ring) e
    have n:=pow_eq_zero_iff (n:=2) (by norm_num) |>.mp d
    linear_combination n
  · rintro rfl;norm_num

theorem actual_oscillating_pair {lam : ℝ} (high : 1/4<lam) (γ : ℂ) (M : ℝ→ℂ) :
    ∃z₁ z₂ : ℂ,z₁≠z₂ ∧ z₁.re= -1/2 ∧ z₂.re= -1/2 ∧ z₁.im= -z₂.im ∧ 0<z₁.im ∧
      ∀z∈({z₁,z₂}:Set ℂ),Einstein M γ lam z (metric z (amplitude z)) ∧
        (incomingFrame z 1).size≠0 ∧ MetricTrace z (metric z (amplitude z)) 0 (-2*q z) (-4*q z) := by
  obtain ⟨h₁,h₂,r₁,r₂,i₁,i₂⟩:=ringing lam high.le
  have b:=Real.sqrt_pos.mpr (sub_pos.mpr high)
  have distinct:upperRoot lam≠lowerRoot lam:=fun e=>by
    have q:=congrArg Complex.im e;rw [i₁,i₂] at q;linarith
  refine ⟨upperRoot lam,lowerRoot lam,distinct,r₁,r₂,by rw [i₁,i₂,neg_neg],by rwa [i₁],?_⟩
  intro z hz
  have t:z^2+z+(lam:ℂ)=0:=by
    rcases (show z=upperRoot lam ∨ z=lowerRoot lam by simpa using hz) with rfl|rfl <;> assumption
  have p:=physical_fundamental (by linarith : 0<lam) t γ M
  exact ⟨p.2.1,p.2.2.2.1,p.2.2.2.2.1⟩

#print axioms actual_oscillating_pair
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
