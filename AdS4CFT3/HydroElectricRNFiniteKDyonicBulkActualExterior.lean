import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkCombinedEinstein
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticEFEndpoint
/-!
# Genuine extremal dyonic coupled exterior reconstruction

For each electric representative true polar and axial
solution, in the common physical EF normalization,
construct the actual total lower field and raised density,
rotate both by a unit electric-magnetic angle, and recover
an actual local gauge potential at nonzero spatial momentum.
The genuine total metric has the same coordinate jets,
and each of the combined sixteen direct covariant Einstein
rows vanishes with the rotated two-form on the rotated
background. The Maxwell/Bianchi statement also contains
all true radial derivatives of both forms. Neither the
construction nor its local potential divides by frequency.
-/
noncomputable section
set_option maxHeartbeats 450000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant Polar.Extremal ExtremalAxial

def ActualDyonicExteriorProfile (F:ExtremePhysicalFamily) (s:ℂ) (c b:ℂ)
    (ψ ψd v vd Y DY A:ℝ→ℂ) (n:ℝ)
    (D DD:ℝ→EFComponents) (E EE:ℝ→AxialEFComponents):Prop:=
    ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD∧
    ActualAxialEFJets (F.μ*F.q) n s Y DY A E EE∧
    let C:=combinedPhysicalPair F s ψ ψd v vd D n Y DY A E
    let CD:=combinedPhysicalPairD F s ψ ψd v vd D DD n Y DY A E EE
    let Q:=fun u=>rotate c b (C u)
    let QD:=fun u=>rotate c b (CD u)
    ActualMaxwellBianchiOn s F.k Q QD∧
    ∀u∈Ioo (0:ℝ) 1,
      let B:=(extremeEFInput F s ψ ψd v vd).b u
      let p:=(extremeEFInput F s ψ ψd v vd).output u
      let t:=axialPhysicalEF (F.μ*F.q) n s Y DY A u
      let G:=efPhysicalMetricJet B
      let H:=variationPlus (efPhysicalVariationJet B.x s F.k p (D u) (DD u))
        (axialOddVariation B.x s F.k t (E u) (EE u))
      (Q u).J=actualDensityTangent B.f (c*3) (b*3) (combinedH p t) (Q u).F∧
      ActualPotentialDeriv (fun x=>potentialOfTwo F.k (Q x).F) (fun x=>potentialOfTwo F.k (QD x).F) u∧
      fieldOfModePotential s F.k (potentialOfTwo F.k (Q u).F) (potentialOfTwo F.k (QD u).F)=(Q u).F∧
      (∀i j:Fin 4,EinsteinVar 3 G H (AdS4CFT3.Planar.Dyon.entry (chargeTwo (c*3) (b*3)))
        (AdS4CFT3.Planar.Dyon.entry (Q u).F) i j=0)

structure ActualDyonicExterior (F:ExtremePhysicalFamily) (s:ℂ) (c b:ℂ)
    (ψ ψd v vd Y DY A:ℝ→ℂ) (n:ℝ) : Prop where
  fields:∃D DD:ℝ→EFComponents,∃E EE:ℝ→AxialEFComponents,
    ActualDyonicExteriorProfile F s c b ψ ψd v vd Y DY A n D DD E EE

theorem actual_dyonic_exterior_of_jets (F:ExtremePhysicalFamily) (s:ℂ) (c b:ℂ) (angle:c^2+b^2=1)
    {ψ ψd v vd Y DY A:ℝ→ℂ} {n:ℝ}
    (P:ExtremeEFDirectOn F s ψ ψd v vd)
    {E EE:ℝ→AxialEFComponents}
    (T:ActualAxialEFJets (F.μ*F.q) n s Y DY A E EE)
    (TE:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,axialOddEinstein (axialEFBackground (F.μ*F.q) s u) s
      (Complex.I*((F.μ*F.q:ℝ):ℂ)) (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u) (EE u) i j=0)
    (TM:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Q:ℂ,
      HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) s (Complex.I*((F.μ*F.q:ℝ):ℂ))
        (axialPhysicalEF (F.μ*F.q) n s Y DY A v) (E v) 1 j) Q u ∧
      s*axialOddDensity 3 (f 3 u:ℂ) s (Complex.I*((F.μ*F.q:ℝ):ℂ))
          (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u) 0 j+
        Q+Complex.I*((F.μ*F.q:ℝ):ℂ)*axialOddDensity 3 (f 3 u:ℂ) s (Complex.I*((F.μ*F.q:ℝ):ℂ))
          (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u) 2 j=0):
    ActualDyonicExterior F s c b ψ ψd v vd Y DY A n:=by
  obtain ⟨D,DD,J,PE⟩:=P.einstein
  have M:=actual_combined_maxwell_bianchi F s J P.maxwell T TM
  obtain ⟨R,A0⟩:=actual_combined_dyonic_Maxwell F s M c b
  constructor
  refine ⟨D,DD,E,EE,?_⟩
  unfold ActualDyonicExteriorProfile
  refine ⟨J,T,R,?_⟩
  intro u U
  let B:=(extremeEFInput F s ψ ψd v vd).b u
  let p:=(extremeEFInput F s ψ ψd v vd).output u
  let t:=axialPhysicalEF (F.μ*F.q) n s Y DY A u
  have feq:B.f=(f 3 u:ℂ):=rfl
  have xeq:B.x=(u:ℂ):=rfl
  have aeq:B.a=3:=rfl
  have keq:F.k=Complex.I*((F.μ*F.q:ℝ):ℂ):=by unfold ExtremePhysicalFamily.k;push_cast;ring
  have x0:B.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  have K:=actual_extremal_common_metric F s ψ ψd v vd U
  have T':∀i j:Fin 4,axialOddEinstein B s F.k t (E u) (EE u) i j=0:=by
    intro i j
    unfold axialOddEinstein
    rw [K,aeq,xeq,keq]
    exact TE u U i j
  have L:=actual_combined_rotated_Einstein B aeq x0 p (D u) (DD u) t (E u) (EE u) c b angle (PE u U) T'
  have Dens:let Q:=rotate c b (combinedPair 3 B.f s F.k p (D u) t (E u))
      Q.J=actualDensityTangent B.f (c*3) (b*3) (combinedH p t) Q.F:=by
    let Q:=combinedPair 3 B.f s F.k p (D u) t (E u)
    have E0:Q.J=actualDensityTangent B.f 3 0 (combinedH p t) Q.F:=
      combined_density_actual 3 B.f s F.k p (D u) t (E u)
    have E1:actualFieldTangentPair B.f 3 0 (combinedH p t) Q.F=Q:=by
      unfold actualFieldTangentPair
      rw [←E0]
    have H:=actual_density_tangent_rotate B.f 3 c b (combinedH p t) Q.F
    change (rotate c b (actualFieldTangentPair B.f 3 0 (combinedH p t) Q.F)).J=
        actualDensityTangent B.f (c*3) (b*3) (combinedH p t)
          (rotate c b (actualFieldTangentPair B.f 3 0 (combinedH p t) Q.F)).F at H
    rw [E1] at H
    exact H
  exact ⟨Dens,(A0 u U).1,(A0 u U).2,L⟩

theorem actual_dyonic_dynamic_exterior (F:ExtremePhysicalFamily) {s:ℂ} (c b:ℂ)
    (angle:c^2+b^2=1) {ψ ψd v vd Y DY A:ℝ→ℂ} {n:ℝ}
    (P:ExtremeEFDirectOn F s ψ ψd v vd)
    (T:ActualAxialEFCovariant (F.μ*F.q) n s Y DY A):
    ActualDyonicExterior F s c b ψ ψd v vd Y DY A n:=by
  obtain ⟨E,EE,J,TE,TM⟩:=T.equations
  exact actual_dyonic_exterior_of_jets F s c b angle P J TE TM

theorem actual_dyonic_static_exterior (F:ExtremePhysicalFamily) (c b:ℂ)
    (angle:c^2+b^2=1) {ψ ψd v vd Y P A Q:ℝ→ℂ} {n:ℝ}
    (L:ExtremeEFDirectOn F 0 ψ ψd v vd)
    (T:ActualStaticAxialEFCovariant (F.μ*F.q) n Y P A Q):
    ActualDyonicExterior F 0 c b ψ ψd v vd Y (staticAxialSlope P) A n:=by
  apply actual_dyonic_exterior_of_jets F 0 c b angle L T.jets T.einstein
  intro u U j
  obtain ⟨D,E,H⟩:=T.maxwell u U j
  exact ⟨D,E,by simpa using H⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
