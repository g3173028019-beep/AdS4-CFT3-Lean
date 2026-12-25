import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusShearCovariant
import AdS4CFT3.HydroElectricRNFiniteKDyonicEFJetContinuity
/-!
# Closed future-horizon original equations on the genuinely continued mode
The physical metric, inverse and second variation jets are
continuous through the future horizon. Original odd
Einstein rows vanish there by continuity, and Maxwell
radial derivatives are genuine one-sided derivatives of
the density itself, obtained by extending the continuous
physical slope. No causal sign or real-frequency
restriction is used.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open HotAxial Polar Polar.ComponentCompat Polar.EFCovariant ExtremalAxial DyonicBulk

def continuedOddDensityD (a:ℝ) (s:ℂ) (t d dd:ℝ→AxialEFComponents) (u:ℝ) (j:Fin 4):ℂ:=
  if j=3 then (fp a u:ℂ)*(d u).gaugeY+(f a u:ℂ)*(dd u).gaugeY-s*(d u).gaugeY-(a:ℂ)*(d u).vy else 0

lemma continued_odd_density_derivative {a:ℝ} {s k:ℂ} {t d dd:ℝ→AxialEFComponents}
    (J:ClosedAxialJets t d dd) {u:ℝ} (U:u∈Ioo 0 1) (j:Fin 4):
    HasDerivAt (fun v=>axialOddDensity (a:ℂ) (f a v:ℂ) s k (t v) (d v) 1 j)
      (continuedOddDensityD a s t d dd u j) u:=by
  unfold continuedOddDensityD
  by_cases E:j=3
  · subst j
    simp only [if_pos rfl]
    have F:HasDerivAt (fun v:ℝ=>(f a v:ℂ)) (fp a u:ℂ) u:=(fp_is_deriv a u).ofReal_comp
    have A:HasDerivAt (fun v=>(t v).gaugeY) ((d u).gaugeY) u:=(J.all 2).slope u U
    have B:HasDerivAt (fun v=>(d v).gaugeY) ((dd u).gaugeY) u:=(J.all 2).second u U
    have C:HasDerivAt (fun v=>(t v).vy) ((d u).vy) u:=(J.all 0).slope u U
    apply ((((F.fun_mul B).fun_sub (A.const_mul s)).fun_sub (C.const_mul (a:ℂ))).congr_of_eventuallyEq ?_)
    filter_upwards [] with v
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix]
  · simp only [if_neg E]
    apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [] with v
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix,E]

lemma continued_odd_density_C {a:ℝ} {s k:ℂ} {t d dd:ℝ→AxialEFComponents}
    (J:ClosedAxialJets t d dd) (i j:Fin 4):
    ContinuousOn (fun u=>axialOddDensity (a:ℂ) (f a u:ℂ) s k (t u) (d u) i j) TipDomain:=by
  have E:=closed_axial_C J
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) TipDomain:=fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  have P:ContinuousOn (fun u=> -(d u).gaugeY+(a:ℂ)*(t u).uy) TipDomain:=
    (E.2.1 2).neg.add ((E.1 1).const_mul _)
  have Q:ContinuousOn (fun u=>(f a u:ℂ)*(d u).gaugeY-s*(t u).gaugeY-(a:ℂ)*(t u).vy) TipDomain:=
    ((F.mul (E.2.1 2)).sub ((E.1 2).const_mul _)).sub ((E.1 0).const_mul _)
  have R:ContinuousOn (fun u=>k*(t u).gaugeY) TipDomain:=(E.1 2).const_mul _
  simp only [axial_odd_density_components,axialOddDensityMatrix]
  split_ifs <;> first | exact P | exact P.neg | exact Q | exact Q.neg | exact R | exact R.neg | exact continuousOn_const

lemma continued_odd_densityD_C {a:ℝ} {s:ℂ} {t d dd:ℝ→AxialEFComponents} (J:ClosedAxialJets t d dd) (j:Fin 4):
    ContinuousOn (fun u=>continuedOddDensityD a s t d dd u j) TipDomain:=by
  have E:=closed_axial_C J
  have F:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) TipDomain:=fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  have G:ContinuousOn (fun u:ℝ=>(fp a u:ℂ)) TipDomain:=by unfold fp;fun_prop
  unfold continuedOddDensityD
  split_ifs
  · exact (((G.mul (E.2.1 2)).add (F.mul (E.2.2 2))).sub ((E.2.1 2).const_mul _)).sub
      ((E.2.1 0).const_mul _)
  · exact continuousOn_const

/-- Closed density equations from genuine physical jets and open divergence. -/
theorem actual_closed_axial_density {a:ℝ} {s q:ℂ} {t d dd:ℝ→AxialEFComponents}
    (J:ClosedAxialJets t d dd)
    (H:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Q:ℂ,
      HasDerivAt (fun v=>axialOddDensity (a:ℂ) (f a v:ℂ) s q (t v) (d v) 1 j) Q u∧
      s*axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 0 j+
      Q+q*axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 2 j=0):
    ∀j:Fin 4,
      HasDerivWithinAt (fun u=>axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 1 j)
        (continuedOddDensityD a s t d dd 1 j) (Iic 1) 1∧
      ∀u∈Ioc (0:ℝ) 1,
        s*axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 0 j+
        continuedOddDensityD a s t d dd u j+
        q*axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 2 j=0:=by
  intro j
  have QC:=continued_odd_density_C (a:=a) (s:=s) (k:=q) J
  have DC:=continued_odd_densityD_C (a:=a) (s:=s) J j
  have D:∀u∈Ioo (0:ℝ) 1,HasDerivAt (fun u=>axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 1 j)
      (continuedOddDensityD a s t d dd u j) u:=fun u U=>continued_odd_density_derivative J U j
  refine ⟨horizon_derivative (QC 1 j) DC D,?_⟩
  let R:=fun u=>s*axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 0 j+
    continuedOddDensityD a s t d dd u j+q*axialOddDensity (a:ℂ) (f a u:ℂ) s q (t u) (d u) 2 j
  have RC:ContinuousOn R TipDomain:=(((QC 0 j).const_mul s).add DC).add ((QC 2 j).const_mul q)
  have E:∀u∈Ioo (0:ℝ) 1,R u=0:=by
    intro u U
    obtain ⟨Q,A,Z⟩:=H u U j
    have W:=A.unique (D u U)
    rw [W] at Z
    exact Z
  intro u U
  change R u=0
  rcases U.2.lt_or_eq with L|L
  · exact E u ⟨U.1,L⟩
  · subst u;exact horizon_zero_of_interior RC E

theorem actual_continued_closed_maxwell {a k n:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    {d dd:ℝ→AxialEFComponents} (B:ActualContinuedEigenmodeCovariant a k n s Y D d dd):
    let t:=hotAxialPhysicalEF a k n s Y D (shearEigenPhoton a (k^2) (k*n) Y)
    ∀j:Fin 4,
      HasDerivWithinAt (fun u=>axialOddDensity (a:ℂ) (f a u:ℂ) s (Complex.I*(k:ℂ)) (t u) (d u) 1 j)
        (continuedOddDensityD a s t d dd 1 j) (Iic 1) 1∧
      ∀u∈Ioc (0:ℝ) 1,
        s*axialOddDensity (a:ℂ) (f a u:ℂ) s (Complex.I*(k:ℂ)) (t u) (d u) 0 j+
        continuedOddDensityD a s t d dd u j+
        Complex.I*(k:ℂ)*axialOddDensity (a:ℂ) (f a u:ℂ) s (Complex.I*(k:ℂ)) (t u) (d u) 2 j=0:=
  actual_closed_axial_density B.jets B.maxwell

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
