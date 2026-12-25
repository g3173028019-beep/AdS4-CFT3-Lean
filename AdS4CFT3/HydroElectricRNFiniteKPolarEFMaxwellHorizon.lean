import AdS4CFT3.HydroElectricRNFiniteKPolarEFMaxwellConservation
/-!
# True one-sided Maxwell PDE on the future horizon

The physical EF metric and gauge fields are C² through u=1,
and the null metric remains nondegenerate there. The actual
first gauge derivatives extend continuously with true one-sided
derivatives. The directly computed Maxwell density consequently
agrees with the invariant density at the horizon as well, and
the true one-sided derivative of its radial row satisfies the
complete covariant field equation at u=1.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

lemma end_right_ioc {F:ℝ→ℂ} (C:ContinuousOn F (Ioc 0 1)):
    Tendsto F (𝓝[<](1:ℝ)) (𝓝 (F 1)):=by
  exact (C 1 (by norm_num)).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ioc_self)))

lemma eq_on_horizon {F G:ℝ→ℂ} (CF:ContinuousOn F (Ioc 0 1))
    (CG:ContinuousOn G (Ioc 0 1)) (E:∀u∈Ioo (0:ℝ) 1,F u=G u):
    ∀u∈Ioc (0:ℝ) 1,F u=G u:=by
  intro u U
  by_cases Q:u<1
  · exact E u ⟨U.1,Q⟩
  have eu:u=1:=le_antisymm U.2 (not_lt.mp Q)
  subst u
  have W:F=ᶠ[𝓝[<](1:ℝ)] G:=by
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x X
    exact E x X
  exact tendsto_nhds_unique (end_right_ioc CF) ((end_right_ioc CG).congr' W.symm)

lemma efDensityMatrix_cont {P Q R:ℝ→ℂ}
    (A:ContinuousOn P (Ioc 0 1)) (B:ContinuousOn Q (Ioc 0 1))
    (C:ContinuousOn R (Ioc 0 1)) (i j:Fin 4):
    ContinuousOn (fun u=>efDensityMatrix (P u) (Q u) (R u) i j) (Ioc 0 1):=by
  fin_cases i <;> fin_cases j <;> simp [efDensityMatrix]
  all_goals first | exact A | exact A.neg | exact B | exact B.neg | exact C | exact C.neg | exact continuousOn_const

def efDensityWithSlope (A:EFReadoutInput) (D V:ℝ→ℂ) (u:ℝ) (i j:Fin 4):ℂ:=
  efDensityPert A.a (A.f u) A.s A.k (A.output u) ⟨0,0,0,0,D u,V u⟩ i j

lemma efDensityWithSlope_cont {A:EFReadoutInput} (R:EFReadoutC2OK A)
    {D V:ℝ→ℂ} (C:ContinuousOn D (Ioc 0 1)) (DC:ContinuousOn V (Ioc 0 1)) (i j:Fin 4):
    ContinuousOn (fun u=>efDensityWithSlope A D V u i j) (Ioc 0 1):=by
  obtain ⟨_,vu,uu,vz,gv,gu⟩:=all_ef_c2 R
  obtain ⟨_,_,vuC,_,_,_,_⟩:=vu
  obtain ⟨_,_,uuC,_,_,_,_⟩:=uu
  obtain ⟨_,_,vzC,_,_,_,_⟩:=vz
  obtain ⟨_,_,gvC,_,_,_,_⟩:=gv
  obtain ⟨_,_,guC,_,_,_,_⟩:=gu
  obtain ⟨_,_,fC,_,_,_,_⟩:=R.fC
  have P:ContinuousOn (fun u=>D u-A.s*(A.output u).gaugeU-A.a*(A.output u).vu+
      A.a*A.f u*(A.output u).uu/2) (Ioc 0 1):=
    ((C.sub (guC.const_mul _)).sub (vuC.const_mul _)).add
      (((fC.const_mul _).mul uuC).div_const _)
  have Q:ContinuousOn (fun u=>A.k*(A.output u).gaugeU) (Ioc 0 1):=guC.const_mul _
  have T:ContinuousOn (fun u=> -A.a*(A.output u).vz+A.k*(A.output u).gaugeV-
      A.k*A.f u*(A.output u).gaugeU) (Ioc 0 1):=
    ((vzC.const_mul _).add (gvC.const_mul _)).sub ((fC.const_mul _).mul guC)
  apply (efDensityMatrix_cont P Q T i j).congr
  intro u U
  unfold efDensityWithSlope
  dsimp only
  rw [ef_density_components]
  unfold efDensVU efDensVZ efDensUZ
  rfl

def efInvariantDensity (F:PhysicalFamily) (s:ℂ) (v vd:ℝ→ℂ) (u:ℝ) (i j:Fin 4):ℂ:=
  efDensityMatrix (-v u/(F.K:ℂ)) (-F.spatialWave/(F.K:ℂ)^2*vd u)
    (F.spatialWave*s/(F.K:ℂ)^2*v u) i j

lemma efInvariantDensity_cont (F:PhysicalFamily) (s:ℂ) {v vd:ℝ→ℂ}
    (C:ContinuousOn v (Icc 0 1)) (DC:ContinuousOn vd (Icc 0 1)) (i j:Fin 4):
    ContinuousOn (fun u=>efInvariantDensity F s v vd u i j) (Ioc 0 1):=
  efDensityMatrix_cont
    ((C.mono Ioc_subset_Icc_self).neg.div_const _)
    ((DC.mono Ioc_subset_Icc_self).const_mul _)
    ((C.mono Ioc_subset_Icc_self).const_mul _) i j

/-- No extension of an arbitrarily assigned derivative jet:
D and V are the actual first derivatives of both physical
Maxwell components on the interior, continuing to their true
one-sided derivatives at the future horizon. The full covariant
density then satisfies Maxwell at that endpoint. -/
theorem actual_ef_maxwell_horizon (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd):
    let A:=physicalEFInput F s ψ ψd v vd
    ∃D V:ℝ→ℂ,
      HasDerivWithinAt (fun u=>(A.output u).gaugeV) (D 1) (Iic 1) 1∧
      HasDerivWithinAt (fun u=>(A.output u).gaugeU) (V 1) (Iic 1) 1∧
      (∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,
        efDensityWithSlope A D V u i j=efInvariantDensity F s v vd u i j)∧
      (∀j:Fin 4,∃Jd:ℂ,
        HasDerivWithinAt (fun u=>efDensityWithSlope A D V u 1 j) Jd (Iic 1) 1∧
        s*efDensityWithSlope A D V 1 0 j+Jd+
          F.spatialWave*efDensityWithSlope A D V 1 2 j=0):=by
  let A:=physicalEFInput F s ψ ψd v vd
  have R:=physical_ef_input_c2_ok F S L
  obtain ⟨D,DD,GC,DC,_,Dh,_,Dd,_⟩:=(efGaugeV_c2 R).horizon_jet
  obtain ⟨V,VD,UC,VC,_,Vh,_,Vd,_⟩:=(efGaugeU_c2 R).horizon_jet
  have E:∀u∈Ioc (0:ℝ) 1,∀i j:Fin 4,
      efDensityWithSlope A D V u i j=efInvariantDensity F s v vd u i j:=by
    intro u U i j
    apply eq_on_horizon (efDensityWithSlope_cont R DC VC i j)
      (efInvariantDensity_cont F s L.vC L.vSlopeC i j) _ u U
    intro x X
    have J:=physical_ef_point_jets F S L X
    have d:D x=efGaugeVD (A.b x) A.k (A.j x) (physicalVdd F s ψ ψd v vd x):=
      (Dd x X).unique (efGaugeV_deriv J)
    have e:V x= -(physicalVdd F s ψ ψd v vd x)/A.K:=(Vd x X).unique (efGaugeU_deriv J)
    unfold efDensityWithSlope
    rw [d,e]
    exact actualEFDensity_eq F S L X i j
  refine ⟨D,V,Dh,Vh,E,?_⟩
  intro j
  let q:=fun u=>efDensityMatrix (-vd u/(F.K:ℂ)) 0
    (F.spatialWave*s/(F.K:ℂ)^2*vd u) 1 j
  have QC:ContinuousOn q (Ioc 0 1):=
    efDensityMatrix_cont ((L.vSlopeC.mono Ioc_subset_Icc_self).neg.div_const _)
      continuousOn_const ((L.vSlopeC.mono Ioc_subset_Icc_self).const_mul _) 1 j
  refine ⟨q 1,horizon_derivative (efDensityWithSlope_cont R DC VC 1 j) QC ?_,?_⟩
  · intro u U
    obtain ⟨_,_,_,_,Vd,_,_,_⟩:=L.pairEquation u U
    have D:=densityRadial_deriv (s:=s) (k:=F.spatialWave) (K:=(F.K:ℂ)) Vd j
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact E x ⟨X.1,X.2.le⟩ 1 j
  · rw [E 1 (by norm_num) 0 j,E 1 (by norm_num) 2 j]
    exact densityDivergence_zero (ofReal_ne_zero.mpr F.Kpos.ne') F.spatialWave_square j

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
