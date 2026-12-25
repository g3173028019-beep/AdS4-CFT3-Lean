import AdS4CFT3.ThermalHairPolarWarpedConnection

/-!
# Complete warped connection contributions to the even Einstein equation

For the even ansatz the volume variation is not zero. The tensorial
correction to ∂_P δΓᴾ_MN and the connection acting on the one-form
δΓᴾ_MP must both be included. All 2+2 product-frame contractions below
retain them, including the curvature-induced warp couplings that
disappear in the planar homogeneous calculation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry

def volumeCov (e : EvenJet) : C→ℝ
  | .inl a=>traceVolumeD e a*e.Y
  | .inr i=>traceVolume e*e.dY i

def evenCorrection (r : ℝ) (dr : V1) (e : EvenJet) (a b : C) :=
  divergenceCorrection (gamma r dr) (evenGamma r dr e) a b+
    ∑ l:C,gamma r dr l b a*(∑ p:C,evenGamma r dr e p l p)

def contractedBlocks (r : ℝ) (dr : V1) (e : EvenJet) (a b : C) :=
  divergenceCorrection (warpGamma r dr) (evenBlocks r dr e) a b+
    ∑ l:C,warpGamma r dr l b a*volumeCov e l

theorem even_correction_blocks {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (a b : C)
    (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j) :
    evenCorrection r dr e a b=contractedBlocks r dr e a b := by
  have g:gamma r dr=warpGamma r dr:=funext (fun i=>funext (fun j=>funext (warp_gamma_eq dr hr i j)))
  have d:evenGamma r dr e=evenBlocks r dr e:=
    funext (fun i=>funext (fun j=>funext (even_connection hr dr e sy i j)))
  have t (l : C) : (∑ p:C,evenGamma r dr e p l p)=volumeCov e l:=by
    cases l with
    | inl a=>exact volume_trace_base hr dr e a sy ds
    | inr i=>exact volume_trace_fiber hr dr e i sy
  unfold evenCorrection contractedBlocks
  simp only [t]
  rw [g,d]

theorem even_base_correction {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (a b : I) :
    contractedBlocks r dr e (.inl a) (.inl b)=
      (2/r*((∑ c:I,dr c*orbitL e c a b)-dr a*e.dC b-dr b*e.dC a))*e.Y := by
  simp [contractedBlocks,divergenceCorrection,volumeCov,Fintype.sum_sum_type,
    Fin.sum_univ_two,warpGamma,evenBlocks,delta]
  field_simp; ring

theorem even_mixed_correction {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (a i : I) :
    contractedBlocks r dr e (.inl a) (.inr i)=dr a/(2*r)*traceA e*e.dY i := by
  fin_cases i <;> simp [contractedBlocks,divergenceCorrection,Fintype.sum_sum_type,volumeCov,
    traceVolume,warpGamma,evenBlocks,Fin.sum_univ_two,delta] <;>
    field_simp <;> ring

theorem even_fiber_correction {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (i j : I) :
    contractedBlocks r dr e (.inr i) (.inr j)=
      r*(2*innerO dr e.dC-innerO dr (traceVolumeD e))*delta i j*e.Y := by
  fin_cases i <;> fin_cases j <;>
    simp [contractedBlocks,divergenceCorrection,Fintype.sum_sum_type,volumeCov,warpGamma,
      evenBlocks,innerO,Fin.sum_univ_two,delta] <;> field_simp <;> ring

/-- With all angular slots distinguished, the remaining intrinsic
derivatives are D_bA_a{}^b/2, ∂_a C and −∂_a(tr A/2+2C). -/
def divA (e : EvenJet) (a : I) := ∑ b:I,signO b*e.DA b a b

def ricciMixed (r : ℝ) (dr : V1) (e : EvenJet) (a i : I) :=
  (divA e a/2+e.dC a-traceVolumeD e a)*e.dY i+
    evenCorrection r dr e (.inl a) (.inr i)

/-- ∂_p δΓᴾ_ij−∂_j δΓᴾ_iP, with dY and the second angular
derivative in the same normal frame; divK=D_a angularUpper^a. -/
def ricciFiber (r : ℝ) (dr : V1) (e : EvenJet) (lam divK : ℝ) (HY : V2) (i j : I) :=
  divK*delta i j*e.Y+e.C0*(2*HY i j+lam*delta i j*e.Y)-
    traceVolume e*HY i j+evenCorrection r dr e (.inr i) (.inr j)

/-- δRicci of the intrinsic orbit is supplied as its Palatini operator,
not as a new scalar-wave approximation. -/
def ricciBase (r : ℝ) (dr : V1) (e : EvenJet) (lam : ℝ) (orbitRic Hsize : V2) (a b : I) :=
  (orbitRic a b+lam*e.A a b/(2*r^2)-2*Hsize a b)*e.Y+
    evenCorrection r dr e (.inl a) (.inl b)

theorem ricci_mixed_component {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (a i : I)
    (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j) :
    ricciMixed r dr e a i =
      (divA e a/2-traceDerivative e a/2-e.dC a+dr a/(2*r)*traceA e)*e.dY i := by
  rw [ricciMixed,even_correction_blocks hr dr e _ _ sy ds,even_mixed_correction hr]
  unfold traceVolumeD; ring

theorem ricci_fiber_component {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (lam divK : ℝ)
    (HY : V2) (i j : I) (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j) :
    ricciFiber r dr e lam divK HY i j=
      -traceA e/2*HY i j+
        (divK+lam*e.C0+r*(2*innerO dr e.dC-innerO dr (traceVolumeD e)))*delta i j*e.Y := by
  rw [ricciFiber,even_correction_blocks hr dr e _ _ sy ds,even_fiber_correction hr]
  unfold traceVolume; ring

theorem ricci_base_component {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (lam : ℝ)
    (orbitRic Hsize : V2) (a b : I) (sy : ∀ i j,e.A i j=e.A j i) (ds : ∀ i j k,e.DA i j k=e.DA i k j) :
    ricciBase r dr e lam orbitRic Hsize a b=
    (orbitRic a b+lam*e.A a b/(2*r^2)-2*Hsize a b+
      2/r*((∑ c:I,dr c*orbitL e c a b)-dr a*e.dC b-dr b*e.dC a))*e.Y := by
  rw [ricciBase,even_correction_blocks hr dr e _ _ sy ds,even_base_correction hr]; ring

#print axioms ricci_mixed_component
#print axioms ricci_fiber_component
#print axioms ricci_base_component
end AdS4CFT3.Scalar.Thermal.Polar
