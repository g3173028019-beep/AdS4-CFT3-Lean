import AdS4CFT3.ThermalHairPolarDynamicUVCompletePotential

/-!
# Smoothness of the exact compactified finite-hair coefficients

The compactified radial state has seven varying real coordinates;
gamma and the compact harmonic eigenvalue lambda are parameters.
The three normalized potential numerators are smooth at every
nondegenerate compactified state, including rho=0. In particular
the exact scalar cancellation face can be used in a C¹ estimate,
without assuming a convergent Taylor expansion of the physical
logarithmic BF solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale

abbrev Coordinates:=Fin 7→ℝ

def fromCoordinates (g l:ℝ) (x:Coordinates):Data:=
  ⟨x 0,x 1,x 2,x 3,x 4,x 5,g,l,x 6⟩

def toCoordinates (q:Data):Coordinates:=![q.d,q.F,q.L,q.P,q.Q,q.rho,q.mass]

theorem from_to_coordinates (q:Data):fromCoordinates q.gamma q.lam (toCoordinates q)=q:=by
  cases q; rfl

def uvOrigin (l:ℝ):Coordinates:=![1,1,l+2,0,0,0,-(9/4)]

def regularAt (g l:ℝ) (x:Coordinates) (f:Data→ℝ):Prop:=
  ContDiffAt ℝ 1 (fun y=>f (fromCoordinates g l y)) x

structure Nondegenerate (q:Data):Prop where
  lapse : q.d≠0
  speed : q.F≠0
  ell : q.L≠0
  coupling : q.gamma≠0
  harmonic : q.lam≠0
  angular : q.lam+2≠0
  total : T q≠0

theorem Nondegenerate.delta {q:Data} (H:Nondegenerate q):Delta q≠0:=by
  unfold Delta
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 H.lapse)) H.coupling) H.harmonic) H.angular) H.total

theorem uv_origin_nondegenerate (g l:ℝ) (gn:g≠0) (ln:l≠0) (l2:l+2≠0):
    Nondegenerate (fromCoordinates g l (uvOrigin l)):=by
  constructor <;> simp [fromCoordinates,uvOrigin,T,gn,ln,l2]

theorem regular_normalized_potentials (g l:ℝ) (x:Coordinates)
    (H:Nondegenerate (fromCoordinates g l x)):
    regularAt g l x deformedV11normalized ∧
    regularAt g l x correctedV12 ∧ regularAt g l x correctedV22scaled:=by
  have dn:=H.lapse
  have fn:=H.speed
  have en:=H.ell
  have gn:=H.coupling
  have ln:=H.harmonic
  have l2:=H.angular
  have tn:=H.total
  have deln:=H.delta
  have hd:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).d) x:=by
    simp only [fromCoordinates]
    fun_prop
  have hF:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).F) x:=by
    simp only [fromCoordinates]
    fun_prop
  have hL:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).L) x:=by
    simp only [fromCoordinates]
    fun_prop
  have smoothCoordinateP:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).P) x:=by
    simp only [fromCoordinates]
    fun_prop
  have hQ:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).Q) x:=by
    simp only [fromCoordinates]
    fun_prop
  have hrho:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).rho) x:=by
    simp only [fromCoordinates]
    fun_prop
  have hgamma:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).gamma) x:=by
    simp only [fromCoordinates]
    fun_prop
  have hlam:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).lam) x:=by
    simp only [fromCoordinates]
    fun_prop
  have hmass:ContDiffAt ℝ 1 (fun y:Coordinates=>(fromCoordinates g l y).mass) x:=by
    simp only [fromCoordinates]
    fun_prop
  have smooth_E:ContDiffAt ℝ 1 (fun y:Coordinates=>E (fromCoordinates g l y)) x:=by
    simp only [E]
    fun_prop (disch := first | assumption | positivity)
  have smooth_T:ContDiffAt ℝ 1 (fun y:Coordinates=>T (fromCoordinates g l y)) x:=by
    simp only [T]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Bhat:ContDiffAt ℝ 1 (fun y:Coordinates=>Bhat (fromCoordinates g l y)) x:=by
    simp only [Bhat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Dhat:ContDiffAt ℝ 1 (fun y:Coordinates=>Dhat (fromCoordinates g l y)) x:=by
    simp only [Dhat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Kform:ContDiffAt ℝ 1 (fun y:Coordinates=>Kform (fromCoordinates g l y)) x:=by
    simp only [Kform]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Delta:ContDiffAt ℝ 1 (fun y:Coordinates=>Delta (fromCoordinates g l y)) x:=by
    simp only [Delta]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Cunit:ContDiffAt ℝ 1 (fun y:Coordinates=>Cunit (fromCoordinates g l y)) x:=by
    simp only [Cunit]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Punit:ContDiffAt ℝ 1 (fun y:Coordinates=>Punit (fromCoordinates g l y)) x:=by
    simp only [Punit]
    fun_prop (disch := first | assumption | positivity)
  have smooth_hC:ContDiffAt ℝ 1 (fun y:Coordinates=>hC (fromCoordinates g l y)) x:=by
    simp only [hC]
    fun_prop (disch := first | assumption | positivity)
  have smooth_hV:ContDiffAt ℝ 1 (fun y:Coordinates=>hV (fromCoordinates g l y)) x:=by
    simp only [hV]
    fun_prop (disch := first | assumption | positivity)
  have smooth_hP:ContDiffAt ℝ 1 (fun y:Coordinates=>hP (fromCoordinates g l y)) x:=by
    simp only [hP]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Vunit:ContDiffAt ℝ 1 (fun y:Coordinates=>Vunit (fromCoordinates g l y)) x:=by
    simp only [Vunit]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Hunit:ContDiffAt ℝ 1 (fun y:Coordinates=>Hunit (fromCoordinates g l y)) x:=by
    simp only [Hunit]
    fun_prop (disch := first | assumption | positivity)
  have smooth_areaVel:ContDiffAt ℝ 1 (fun y:Coordinates=>areaVel (fromCoordinates g l y)) x:=by
    simp only [areaVel]
    fun_prop (disch := first | assumption | positivity)
  have smooth_qforce:ContDiffAt ℝ 1 (fun y:Coordinates=>qforce (fromCoordinates g l y)) x:=by
    simp only [qforce]
    fun_prop (disch := first | assumption | positivity)
  have smooth_normalVel:ContDiffAt ℝ 1 (fun y:Coordinates=>normalVel (fromCoordinates g l y)) x:=by
    simp only [normalVel]
    fun_prop (disch := first | assumption | positivity)
  have smooth_dDot:ContDiffAt ℝ 1 (fun y:Coordinates=>dDot (fromCoordinates g l y)) x:=by
    simp only [dDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_FDot:ContDiffAt ℝ 1 (fun y:Coordinates=>FDot (fromCoordinates g l y)) x:=by
    simp only [FDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_LDot:ContDiffAt ℝ 1 (fun y:Coordinates=>LDot (fromCoordinates g l y)) x:=by
    simp only [LDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_PDot:ContDiffAt ℝ 1 (fun y:Coordinates=>PDot (fromCoordinates g l y)) x:=by
    simp only [PDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_QDot:ContDiffAt ℝ 1 (fun y:Coordinates=>QDot (fromCoordinates g l y)) x:=by
    simp only [QDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_rhoDot:ContDiffAt ℝ 1 (fun y:Coordinates=>rhoDot (fromCoordinates g l y)) x:=by
    simp only [rhoDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_TDot:ContDiffAt ℝ 1 (fun y:Coordinates=>TDot (fromCoordinates g l y)) x:=by
    simp only [TDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_KformDot:ContDiffAt ℝ 1 (fun y:Coordinates=>KformDot (fromCoordinates g l y)) x:=by
    simp only [KformDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_Dload:ContDiffAt ℝ 1 (fun y:Coordinates=>Dload (fromCoordinates g l y)) x:=by
    simp only [Dload]
    fun_prop (disch := first | assumption | positivity)
  have smooth_DloadDot:ContDiffAt ℝ 1 (fun y:Coordinates=>DloadDot (fromCoordinates g l y)) x:=by
    simp only [DloadDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_DhatDot:ContDiffAt ℝ 1 (fun y:Coordinates=>DhatDot (fromCoordinates g l y)) x:=by
    simp only [DhatDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_K11:ContDiffAt ℝ 1 (fun y:Coordinates=>K11 (fromCoordinates g l y)) x:=by
    simp only [K11]
    fun_prop (disch := first | assumption | positivity)
  have smooth_K12:ContDiffAt ℝ 1 (fun y:Coordinates=>K12 (fromCoordinates g l y)) x:=by
    simp only [K12]
    fun_prop (disch := first | assumption | positivity)
  have smooth_K22:ContDiffAt ℝ 1 (fun y:Coordinates=>K22 (fromCoordinates g l y)) x:=by
    simp only [K22]
    fun_prop (disch := first | assumption | positivity)
  have smooth_gravArea:ContDiffAt ℝ 1 (fun y:Coordinates=>gravArea (fromCoordinates g l y)) x:=by
    simp only [gravArea]
    fun_prop (disch := first | assumption | positivity)
  have smooth_gravNormal:ContDiffAt ℝ 1 (fun y:Coordinates=>gravNormal (fromCoordinates g l y)) x:=by
    simp only [gravNormal]
    fun_prop (disch := first | assumption | positivity)
  have smooth_drift11:ContDiffAt ℝ 1 (fun y:Coordinates=>drift11 (fromCoordinates g l y)) x:=by
    simp only [drift11]
    fun_prop (disch := first | assumption | positivity)
  have smooth_drift12:ContDiffAt ℝ 1 (fun y:Coordinates=>drift12 (fromCoordinates g l y)) x:=by
    simp only [drift12]
    fun_prop (disch := first | assumption | positivity)
  have smooth_drift21:ContDiffAt ℝ 1 (fun y:Coordinates=>drift21 (fromCoordinates g l y)) x:=by
    simp only [drift21]
    fun_prop (disch := first | assumption | positivity)
  have smooth_drift22:ContDiffAt ℝ 1 (fun y:Coordinates=>drift22 (fromCoordinates g l y)) x:=by
    simp only [drift22]
    fun_prop (disch := first | assumption | positivity)
  have smooth_baseV12:ContDiffAt ℝ 1 (fun y:Coordinates=>baseV12 (fromCoordinates g l y)) x:=by
    simp only [baseV12]
    fun_prop (disch := first | assumption | positivity)
  have smooth_baseV22scaled:ContDiffAt ℝ 1 (fun y:Coordinates=>baseV22scaled (fromCoordinates g l y)) x:=by
    simp only [baseV22scaled]
    fun_prop (disch := first | assumption | positivity)
  have smooth_aHat:ContDiffAt ℝ 1 (fun y:Coordinates=>aHat (fromCoordinates g l y)) x:=by
    simp only [aHat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_bHat:ContDiffAt ℝ 1 (fun y:Coordinates=>bHat (fromCoordinates g l y)) x:=by
    simp only [bHat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_cHat:ContDiffAt ℝ 1 (fun y:Coordinates=>cHat (fromCoordinates g l y)) x:=by
    simp only [cHat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_cHatDot:ContDiffAt ℝ 1 (fun y:Coordinates=>cHatDot (fromCoordinates g l y)) x:=by
    simp only [cHatDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_bHatDot:ContDiffAt ℝ 1 (fun y:Coordinates=>bHatDot (fromCoordinates g l y)) x:=by
    simp only [bHatDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_deformedV12:ContDiffAt ℝ 1 (fun y:Coordinates=>deformedV12 (fromCoordinates g l y)) x:=by
    simp only [deformedV12]
    fun_prop (disch := first | assumption | positivity)
  have smooth_deformedV22scaled:ContDiffAt ℝ 1 (fun y:Coordinates=>deformedV22scaled (fromCoordinates g l y)) x:=by
    simp only [deformedV22scaled]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraBload:ContDiffAt ℝ 1 (fun y:Coordinates=>extraBload (fromCoordinates g l y)) x:=by
    simp only [extraBload]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraBloadDot:ContDiffAt ℝ 1 (fun y:Coordinates=>extraBloadDot (fromCoordinates g l y)) x:=by
    simp only [extraBloadDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraBhat:ContDiffAt ℝ 1 (fun y:Coordinates=>extraBhat (fromCoordinates g l y)) x:=by
    simp only [extraBhat]
    fun_prop (disch := first | assumption | positivity)
  have smooth_extraBhatDot:ContDiffAt ℝ 1 (fun y:Coordinates=>extraBhatDot (fromCoordinates g l y)) x:=by
    simp only [extraBhatDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_correctedV12:ContDiffAt ℝ 1 (fun y:Coordinates=>correctedV12 (fromCoordinates g l y)) x:=by
    simp only [correctedV12]
    fun_prop (disch := first | assumption | positivity)
  have smooth_correctedV22scaled:ContDiffAt ℝ 1 (fun y:Coordinates=>correctedV22scaled (fromCoordinates g l y)) x:=by
    simp only [correctedV22scaled]
    fun_prop (disch := first | assumption | positivity)
  have smooth_aHatDot:ContDiffAt ℝ 1 (fun y:Coordinates=>aHatDot (fromCoordinates g l y)) x:=by
    simp only [aHatDot]
    fun_prop (disch := first | assumption | positivity)
  have smooth_baseV11normalized:ContDiffAt ℝ 1 (fun y:Coordinates=>baseV11normalized (fromCoordinates g l y)) x:=by
    simp only [baseV11normalized]
    fun_prop (disch := first | assumption | positivity)
  have smooth_deformedV11normalized:ContDiffAt ℝ 1 (fun y:Coordinates=>deformedV11normalized (fromCoordinates g l y)) x:=by
    simp only [deformedV11normalized]
    fun_prop (disch := first | assumption | positivity)
  exact ⟨smooth_deformedV11normalized,smooth_correctedV12,smooth_correctedV22scaled⟩

#print axioms regular_normalized_potentials
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
