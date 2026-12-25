import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonSecondActual
/-!
# Higher regular-singular horizon derivatives by a shifted causal parameter

Differentiating the true light-coordinate polar equation n times gives
a highest derivative Q whose first-order equation has coefficient
(n+1)p'(x)+2s. The constant horizon part n γ can be absorbed into the
causal parameter s+nγ/2. The leftover n(p'(x)−γ)Q has a true first
right derivative at x=0 even if Q is only continuous, since its
coefficient vanishes there. Thus the verified oscillatory horizon
comparison upgrades one derivative at a time, with denominator
(n+2)γ+2s throughout the closed causal half-plane.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def higherB (a:ℝ) (s:ℂ) (n:ℕ) (x:ℝ):ℂ:=
  lightB a s x+(n:ℂ)*lightB a 0 x

def shiftedCausal (a:ℝ) (s:ℂ) (n:ℕ):ℂ:=s+(n:ℂ)*(tipK a:ℂ)/2

def higherResidual (a:ℝ) (n:ℕ) (x:ℝ):ℂ:=
  (n:ℂ)*(lightB a 0 x-(tipK a:ℂ))

lemma shifted_causal {a:ℝ} {s:ℂ} (hot:a<3) (C:0≤s.re) (n:ℕ):
    0≤(shiftedCausal a s n).re:=by
  have γ:0<tipK a:=sub_pos.mpr hot
  unfold shiftedCausal
  simp [Complex.add_re,Complex.mul_re,Complex.div_re,Complex.normSq]
  positivity

lemma higherB_split (a:ℝ) (s:ℂ) (n:ℕ) (x:ℝ):
    higherB a s n x=lightB a (shiftedCausal a s n) x+higherResidual a n x:=by
  unfold higherB shiftedCausal higherResidual lightB
  ring

lemma higherResidual_zero (a:ℝ) (n:ℕ):higherResidual a n 0=0:=by
  unfold higherResidual
  rw [lightB0]
  ring

lemma higherResidual_D0 (a:ℝ) (n:ℕ):
    HasDerivAt (higherResidual a n) ((n:ℂ)*(fppRN a 1:ℂ)) 0:=
  ((lightB_D0 a 0).sub_const (tipK a:ℂ)).const_mul (n:ℂ)

lemma higherResidual_C (a:ℝ) (n:ℕ):Continuous (higherResidual a n):=by
  unfold higherResidual lightB fp
  fun_prop

/-- Boundary product differentiation only needs continuity of
the second factor when the first factor vanishes. -/
lemma vanishing_factor_derivative {A Q:ℝ→ℂ} {d:ℂ}
    (A0:A 0=0) (D:HasDerivWithinAt A d (Ici 0) 0)
    (C:ContinuousOn Q (Ico 0 1)):
    HasDerivWithinAt (fun x=>A x*Q x) (d*Q 0) (Ici 0) 0:=by
  have H:=hasDerivWithinAt_iff_tendsto_slope.mp D
  rw [Ici_sdiff_left] at H
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  apply (H.mul (endLeft_Ico C)).congr'
  filter_upwards [] with x
  unfold slope
  simp [vsub_eq_sub,Complex.real_smul,ofReal_inv,A0] <;> ring

/-- Upgrade the actual derivative of the highest continuous jet Q
for the differentiated regular singular equation. No independent
assumption of its next horizon derivative is made. -/
theorem higher_horizon_comparison {a:ℝ} {s:ℂ} (n:ℕ)
    (ha:0≤a) (hot:a<3) (C:0≤s.re) {Q Z G:ℝ→ℂ} {dG:ℂ}
    (QC:ContinuousOn Q (Ico 0 1)) (GC:ContinuousOn G (Ico 0 1))
    (D:∀x∈Ioo (0:ℝ) 1,HasDerivAt Q (Z x) x)
    (E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*Z x+higherB a s n x*Q x=G x)
    (DG:HasDerivWithinAt G dG (Ici 0) 0):
    let limit:ℂ:=(dG-((n:ℂ)+1)*(fppRN a 1:ℂ)*Q 0)/
        (((n:ℂ)+2)*(tipK a:ℂ)+2*s)
    G 0=higherB a s n 0*Q 0 ∧
      Tendsto (fun x=>(Q x-Q 0)/(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 limit) ∧
      Tendsto Z (𝓝[>](0:ℝ)) (𝓝 limit):=by
  let σ:=shiftedCausal a s n
  let J:=fun x=>G x-higherResidual a n x*Q x
  have Jc:ContinuousOn J (Ico 0 1):=GC.sub ((higherResidual_C a n).continuousOn.mul QC)
  have E':∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*Z x+lightB a σ x*Q x=J x:=by
    intro x X
    have e:=E x X
    rw [higherB_split a s n x] at e
    unfold J σ
    linear_combination e
  have B0:=generic_light_first ha hot (shifted_causal hot C n) QC Jc D E'
  have G0:G 0=higherB a s n 0*Q 0:=by
    rw [higherB_split a s n 0,higherResidual_zero]
    simpa [J,σ,higherResidual_zero] using B0
  have dJ:HasDerivWithinAt J (dG-(n:ℂ)*(fppRN a 1:ℂ)*Q 0) (Ici 0) 0:=
    DG.sub (vanishing_factor_derivative (higherResidual_zero a n)
      (higherResidual_D0 a n).hasDerivWithinAt QC)
  have Ds:HasDerivWithinAt (fun x=>J x-lightB a σ x*Q 0)
      (dG-((n:ℂ)+1)*(fppRN a 1:ℂ)*Q 0) (Ici 0) 0:=by
    apply (dJ.sub ((lightB_D0 a σ).hasDerivWithinAt.mul_const (Q 0))).congr_deriv
    ring
  obtain ⟨L,R⟩:=horizon_second_comparison ha hot (shifted_causal hot C n) QC D E' B0 Ds
  have den:2*(tipK a:ℂ)+2*σ=((n:ℂ)+2)*(tipK a:ℂ)+2*s:=by
    unfold σ shiftedCausal
    ring
  rw [den] at L R
  exact ⟨G0,L,R⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
