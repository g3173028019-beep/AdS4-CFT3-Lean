import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkCombinedJets
/-!
# Actual combined electric Maxwell/Bianchi source and rotation

The electric representative at a=3 is the sum of its true
polar and axial metric/gauge modes, not an independently
postulated lab conductivity. The true radial derivative
of every F and J component is fixed by their actual jets.
Combine the four separately verified Maxwell equations,
using uniqueness of the actual derivative, and obtain the
actual electromagnetic dual and genuine local potential
for arbitrary charge angle and every nonzero momentum.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.Extremal ExtremalAxial

theorem combined_jet_from_physical (F:ExtremePhysicalFamily) (s:ℂ) {ψ ψd v vd Y DY A:ℝ→ℂ}
    {D DD:ℝ→EFComponents} {E EE:ℝ→AxialEFComponents} {n:ℝ}
    (P:ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD)
    (T:ActualAxialEFJets (F.μ*F.q) n s Y DY A E EE) {u:ℝ} (U:u∈Ioo 0 1):
    CombinedJetAt (extremeEFInput F s ψ ψd v vd).output D DD
      (axialPhysicalEF (F.μ*F.q) n s Y DY A) E EE u:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact P.metricD u U 0 0
  · exact P.metricD u U 0 1
  · exact P.metricD u U 1 1
  · exact P.metricD u U 0 2
  · exact P.gaugeD u U 0
  · exact P.gaugeD u U 1
  · exact P.gaugeDD u U 0
  · exact P.gaugeDD u U 1
  · exact T.metricD u U 0 3
  · exact T.metricD u U 1 3
  · exact T.gaugeD u U 3
  · exact T.gaugeDD u U 3

lemma physical_polar_density_jet_eq (F:ExtremePhysicalFamily) (s:ℂ) {ψ ψd v vd:ℝ→ℂ}
    {D DD:ℝ→EFComponents} (P:ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD)
    (M:ExtremeEFMaxwellOn F s ψ ψd v vd) {u:ℝ} (U:u∈Ioo 0 1) (i j:Fin 4):
    let A:=extremeEFInput F s ψ ψd v vd
    efDensityPert 3 (f 3 u:ℂ) s F.k (A.output u) (D u) i j=extremeEFDensity F s ψ ψd v vd u i j:=by
  let A:=extremeEFInput F s ψ ψd v vd
  have R:(D u).gaugeV=(efMaxwellSlope A u (extremeVdd F s ψ ψd v vd u)).gaugeV:=by
    exact (P.gaugeD u U 0).unique (M.trueGaugeD u U 0)
  unfold extremeEFDensity
  dsimp only
  simp only [ef_density_components]
  have e:A.s=s:=extreme_ef_s F s ψ ψd v vd
  change efDensityMatrix (efDensVU 3 (f 3 u:ℂ) s (A.output u) (D u))
    (efDensVZ F.k (A.output u)) (efDensUZ 3 (f 3 u:ℂ) F.k (A.output u)) i j=
    efDensityMatrix (efDensVU 3 (f 3 u:ℂ) A.s (A.output u) (efMaxwellSlope A u _))
    (efDensVZ F.k (A.output u)) (efDensUZ 3 (f 3 u:ℂ) F.k (A.output u)) i j
  rw [e]
  unfold efDensVU
  rw [R]

def combinedPhysicalPair (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ)
    (D:ℝ→EFComponents) (n:ℝ) (Y DY A:ℝ→ℂ) (E:ℝ→AxialEFComponents) (u:ℝ):Pair:=
  combinedPair 3 (f 3 u:ℂ) s F.k ((extremeEFInput F s ψ ψd v vd).output u) (D u)
    (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u)

def combinedPhysicalPairD (F:ExtremePhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ)
    (D DD:ℝ→EFComponents) (n:ℝ) (Y DY A:ℝ→ℂ) (E EE:ℝ→AxialEFComponents) (u:ℝ):Pair:=
  combinedPairD 3 (f 3 u:ℂ) (fp 3 u:ℂ) s F.k ((extremeEFInput F s ψ ψd v vd).output u) (D u) (DD u)
    (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u) (EE u)

theorem actual_combined_maxwell_bianchi (F:ExtremePhysicalFamily) (s:ℂ) {ψ ψd v vd Y DY A:ℝ→ℂ}
    {D DD:ℝ→EFComponents} {E EE:ℝ→AxialEFComponents} {n:ℝ}
    (P:ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD)
    (M:ExtremeEFMaxwellOn F s ψ ψd v vd)
    (T:ActualAxialEFJets (F.μ*F.q) n s Y DY A E EE)
    (N:∀u∈Ioo (0:ℝ) 1,∀j:Fin 4,∃Q:ℂ,
      HasDerivAt (fun v=>axialOddDensity 3 (f 3 v:ℂ) s (I*((F.μ*F.q:ℝ):ℂ))
        (axialPhysicalEF (F.μ*F.q) n s Y DY A v) (E v) 1 j) Q u ∧
      s*axialOddDensity 3 (f 3 u:ℂ) s (I*((F.μ*F.q:ℝ):ℂ))
          (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u) 0 j+
        Q+I*((F.μ*F.q:ℝ):ℂ)*axialOddDensity 3 (f 3 u:ℂ) s (I*((F.μ*F.q:ℝ):ℂ))
          (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u) 2 j=0):
    ActualMaxwellBianchiOn s F.k
      (combinedPhysicalPair F s ψ ψd v vd D n Y DY A E)
      (combinedPhysicalPairD F s ψ ψd v vd D DD n Y DY A E EE):=by
  let C:=combinedPhysicalPair F s ψ ψd v vd D n Y DY A E
  let CD:=combinedPhysicalPairD F s ψ ψd v vd D DD n Y DY A E EE
  have J:∀u∈Ioo (0:ℝ) 1,ActualPairDeriv C CD u:=fun u U=>
    combined_true_pair_deriv (fp_is_deriv 3 u).ofReal_comp (combined_jet_from_physical F s P T U)
  have keq:F.k=I*((F.μ*F.q:ℝ):ℂ):=by unfold ExtremePhysicalFamily.k;push_cast;ring
  have A0:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,entry (C u).J i j=
      extremeEFDensity F s ψ ψd v vd u i j+
      axialOddDensity 3 (f 3 u:ℂ) s (I*((F.μ*F.q:ℝ):ℂ))
        (axialPhysicalEF (F.μ*F.q) n s Y DY A u) (E u) i j:=by
    intro u U i j
    unfold C combinedPhysicalPair
    rw [combined_density_matrix,physical_polar_density_jet_eq F s P M U,keq]
  refine ⟨J,?_,fun u U=>combined_bianchi 3 (f 3 u:ℂ) (fp 3 u:ℂ) s F.k _ _ _ _ _ _⟩
  intro u U j
  obtain ⟨p,pD,pE⟩:=M.divergence u U j
  obtain ⟨q,qD,qE⟩:=N u U j
  have H:HasDerivAt (fun x=>entry (C x).J 1 j) (p+q) u:=by
    apply (pD.add qD).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact A0 x X 1 j
  have Z:entry (CD u).J 1 j=p+q:=((J u U).J.entryD 1 j).unique H
  unfold divMode
  rw [A0 u U 0 j,A0 u U 2 j,Z,keq]
  rw [keq] at pE
  linear_combination (norm:=ring) pE+qE

theorem actual_combined_dyonic_Maxwell (F:ExtremePhysicalFamily) (s:ℂ) {C CD:ℝ→Pair}
    (A:ActualMaxwellBianchiOn s F.k C CD) (c b:ℂ):
    ActualMaxwellBianchiOn s F.k (fun u=>rotate c b (C u)) (fun u=>rotate c b (CD u))∧
    (∀u∈Ioo (0:ℝ) 1,
      ActualPotentialDeriv (fun x=>potentialOfTwo F.k (rotate c b (C x)).F)
        (fun x=>potentialOfTwo F.k (rotate c b (CD x)).F) u∧
      fieldOfModePotential s F.k (potentialOfTwo F.k (rotate c b (C u)).F)
        (potentialOfTwo F.k (rotate c b (CD u)).F)=(rotate c b (C u)).F):=by
  have k0:F.k≠0:=by
    intro z
    have H:=F.k_sq
    rw [z,zero_pow (by norm_num:2≠0)] at H
    exact (neg_ne_zero.mpr (ofReal_ne_zero.mpr F.Kpos.ne')) H.symm
  have X:=actual_rotated_local_potential k0 A c b
  exact ⟨actual_bulk_Maxwell_rotate A c b,fun u U=>⟨(X u U).1,(X u U).2.2⟩⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
