import AdS4CFT3.HydroNonlinearRNCenteredFan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak self-similar rarefaction: an exact flux primitive

Let w=x/t. Within a smooth centered wave a conservation law is
F'(w)=wU'(w), so (F−wU)'=−U. This turns each laboratory stress,
carrier or horizon entropy density into a definite integral fixed
by the *two end states*. The proof uses the actual nonlinear RN
spacetime solution, not factorization of a putative packet profile.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def selfSimilar (F : ℝ → ℝ) : Field := fun t x=>F (x/t)
def normalPrimitive (U F : ℝ → ℝ) (w : ℝ) := F w-w*U w

theorem ray_jet {F : ℝ → ℝ} {w g : ℝ} (h : HasDerivAt F g w) :
    HasGradient (selfSimilar F) 1 w (-w*g,g) := by
  have A:HasDerivAt (fun t:ℝ=>w/t) (-w) 1 := by
    simpa using (hasDerivAt_const (1:ℝ) w).fun_div (hasDerivAt_id' 1) one_ne_zero
  have a:HasDerivAt F g (w/(1:ℝ)) := by simpa using h
  have t:=a.comp 1 A
  refine ⟨t.congr_deriv (by ring),?_⟩
  change HasDerivAt (fun x:ℝ=>F (x/1)) g w
  simpa only [div_one] using h

theorem ray_derivative {U F : ℝ → ℝ} {w : ℝ} (a : DifferentiableAt ℝ U w) (b : DifferentiableAt ℝ F w)
    (ward : divergence (selfSimilar U) (selfSimilar F) 1 w=0) :
    HasDerivAt (normalPrimitive U F) (-U w) w := by
  have lhs:=(ray_jet a.hasDerivAt).1.deriv
  have rhs:=(ray_jet b.hasDerivAt).2.deriv
  unfold divergence at ward; rw [lhs,rhs] at ward
  apply (b.hasDerivAt.fun_sub ((hasDerivAt_id' w).fun_mul a.hasDerivAt)).congr_deriv
  simp only [one_mul] at *; linarith only [ward]

structure RayData where
  energy : ℝ → ℝ
  momentum : ℝ → ℝ
  stress : ℝ → ℝ
  number : ℝ → ℝ
  current : ℝ → ℝ
  area : ℝ → ℝ
  areaFlux : ℝ → ℝ

def rayValues (Q r y₀ c : ℝ) : RayData :=
  let Y:=signalRapidity c
  let P:=fun x=>wavePressure Q r y₀ c (Y x)
  let N:=fun x=>waveDensity Q r y₀ c (Y x)
  let S:=fun x=>waveArea r y₀ c (Y x)
  ⟨fun w=>energyLab (P w) (Y w),fun w=>momentumLab (P w) (Y w),
   fun w=>stressLab (P w) (Y w),fun w=>densityLab (N w) (Y w),fun w=>currentLab (N w) (Y w),
   fun w=>densityLab (S w) (Y w),fun w=>currentLab (S w) (Y w)⟩

theorem ray_derivatives {r c w : ℝ} (rp : 0<r) (cs : c^2=1/2) (Q y₀ : ℝ) (b : |w|<1) :
    let V:=rayValues Q r y₀ c
    HasDerivAt (normalPrimitive V.energy V.momentum) (-V.energy w) w ∧
    HasDerivAt (normalPrimitive V.momentum V.stress) (-V.momentum w) w ∧
    HasDerivAt (normalPrimitive V.number V.current) (-V.number w) w ∧
    HasDerivAt (normalPrimitive V.area V.areaFlux) (-V.area w) w := by
  let V:=rayValues Q r y₀ c
  have Y:HasDerivAt (signalRapidity c) (1/(1-w^2)) w := (artanh_gradient b).sub_const _
  obtain ⟨P,N,S⟩:=wave_eos_derivatives Q r y₀ c (signalRapidity c w)
  obtain ⟨e,m,z⟩:=lab_derivatives (P.comp w Y) Y
  obtain ⟨n,j⟩:=carrier_derivatives (N.comp w Y) Y
  obtain ⟨s,f⟩:=carrier_derivatives (S.comp w Y) Y
  obtain ⟨A,B,C,D⟩:=interior_fan_Ward rp cs Q y₀ (by norm_num : (0:ℝ)<1) (by simpa using b : |w/1|<1)
  refine ⟨ray_derivative (U:=V.energy) (F:=V.momentum) e.differentiableAt m.differentiableAt A,
    ray_derivative (U:=V.momentum) (F:=V.stress) m.differentiableAt z.differentiableAt B,
    ray_derivative (U:=V.number) (F:=V.current) n.differentiableAt j.differentiableAt C,
    ray_derivative (U:=V.area) (F:=V.areaFlux) s.differentiableAt f.differentiableAt D⟩

theorem ray_integral {U F : ℝ → ℝ} {a b : ℝ} (ab : a≤b) (lo : -1<a) (hi : b<1)
    (H : ∀w,|w|<1 → HasDerivAt (normalPrimitive U F) (-U w) w)
    (C : ContinuousOn U (Icc a b)) :
    (∫w in a..b,U w)=normalPrimitive U F a-normalPrimitive U F b := by
  have d:∀w∈uIcc a b,HasDerivAt (-normalPrimitive U F) (U w) w := by
    intro x x0; rw [uIcc_of_le ab] at x0
    simpa using (H x (abs_lt.mpr ⟨lo.trans_le x0.1,x0.2.trans_lt hi⟩)).neg
  have c:ContinuousOn U (uIcc a b) := by rwa [uIcc_of_le ab]
  have t:=intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable
  simp only [Pi.neg_apply] at t
  linarith only [t]

theorem ray_continuity (Q r y₀ c : ℝ) {w : ℝ} (b : |w|<1) :
    let V:=rayValues Q r y₀ c
    ContinuousAt V.energy w ∧ ContinuousAt V.momentum w ∧ ContinuousAt V.number w ∧ ContinuousAt V.area w := by
  have Y:HasDerivAt (signalRapidity c) (1/(1-w^2)) w := (artanh_gradient b).sub_const _
  obtain ⟨P,N,S⟩:=wave_eos_derivatives Q r y₀ c (signalRapidity c w)
  obtain ⟨e,m,_⟩:=lab_derivatives (P.comp w Y) Y
  obtain ⟨n,_⟩:=carrier_derivatives (N.comp w Y) Y
  obtain ⟨s,_⟩:=carrier_derivatives (S.comp w Y) Y
  exact ⟨e.continuousAt,m.continuousAt,n.continuousAt,s.continuousAt⟩

/-- Four independent endpoint sum rules for any interior/edge interval
of the fan, with the unweighted measure in the causal ray w=x/t. -/
theorem fan_integrated_balance {r c a b : ℝ} (rp : 0<r) (cs : c^2=1/2) (Q y₀ : ℝ)
    (ab : a≤b) (lo : -1<a) (hi : b<1) :
    let V:=rayValues Q r y₀ c
    let B:=fun U F:ℝ → ℝ=>(∫w in a..b,U w)=normalPrimitive U F a-normalPrimitive U F b
    B V.energy V.momentum ∧ B V.momentum V.stress ∧ B V.number V.current ∧ B V.area V.areaFlux := by
  let D:=fun {w:ℝ} (bw:|w|<1)=>ray_derivatives rp cs Q y₀ bw
  have C:=fun (w:ℝ) (m:w∈Icc a b)=>ray_continuity Q r y₀ c (abs_lt.mpr ⟨lo.trans_le m.1,m.2.trans_lt hi⟩)
  exact ⟨ray_integral ab lo hi (fun _ bw=>(D bw).1) (fun x m=>(C x m).1.continuousWithinAt),
   ray_integral ab lo hi (fun _ bw=>(D bw).2.1) (fun x m=>(C x m).2.1.continuousWithinAt),
   ray_integral ab lo hi (fun _ bw=>(D bw).2.2.1) (fun x m=>(C x m).2.2.1.continuousWithinAt),
   ray_integral ab lo hi (fun _ bw=>(D bw).2.2.2) (fun x m=>(C x m).2.2.2.continuousWithinAt)⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
