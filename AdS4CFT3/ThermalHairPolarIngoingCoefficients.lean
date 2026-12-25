import AdS4CFT3.ThermalHairPolarIngoingDrives
import AdS4CFT3.ThermalHairPolarAdvancedRows
import AdS4CFT3.ThermalHairPolarRetainedCurrent

/-!
# Actual finite-hair coefficients of the regular ingoing rows

The apparent 1/S in the metric-to-scalar forcing is removable by the
proved nonlinear KG identity, and the resulting limit depends on φ″_H.
The exterior derivative φ″ need not be assumed continuous as an extra
input: rewrite its coupling using the smooth original equations away
from the horizon. All three slow and fast source rows therefore have finite
continuous limits wherever the tip Schur determinant is nonzero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter
open scoped Topology

abbrev Packet := Fin 8→ℂ

def packPoint (r d s Z p V U mix : ℂ) : Packet := ![r,d,s,Z,p,V,U,mix]

def actualPoint (g : ℝ) (D S φ : ℝ→ℝ) (r : ℝ) : Packet :=
  packPoint r (D r) (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) (qPotentialD g (φ r)) (profileMass g (φ r))
    (regularMix D (deriv φ) r)

def tipMix (R d p pp dp : ℝ) := R^2*p*(dp/d)-R^2*pp-2*R*p

def tipPoint (g γ R k d φ p : ℝ) : Packet :=
  packPoint R d 0 k p (qPotentialD g φ) (profileMass g φ)
    (tipMix R d p (secondTip g γ R k d φ p) (d*γ*R*p^2))

def slowRow (γ lam z : ℂ) (i : Fin 3) (j : Fin 2) (q : Packet) :=
  slowCoeffs (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) γ lam z i j
def fastRow (γ lam z : ℂ) (i : Fin 3) (j : Fin 2) (q : Packet) :=
  fastCoeffs (q 0) (q 1) (q 2) (q 3) (q 4) (q 7) γ lam z i j

set_option maxHeartbeats 750000 in
theorem row_continuous {q : Packet} (rn : q 0≠0) {γ lam z : ℂ}
    (en : determinant (q 0) (q 1) (q 2) (q 3) (q 4) γ lam z≠0) (i : Fin 3) (j : Fin 2) :
    ContinuousAt (slowRow γ lam z i j) q ∧ ContinuousAt (fastRow γ lam z i j) q := by
  let C:ℂ:=(Pi.single j (1:ℂ):Pair) 0;let V0:ℂ:=(Pi.single j (1:ℂ):Pair) 1
  have ct (i : Fin 8):ContinuousAt (fun x : Packet=>x i) q:=(continuous_apply i).continuousAt
  have n2:(2:ℂ)*(q 0)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 rn)
  have nq:q 0^2≠0:=pow_ne_zero 2 rn
  have Xc:ContinuousAt (fun x : Packet=>xCoef (x 0) (x 1) lam z) q:= ((((continuousAt_const (x:=q) (y:=(lam:ℂ))).mul (ct 1)).div ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul ((ct 0).pow 2)) n2).add ((continuousAt_const (x:=q) (y:=(z:ℂ))).div (ct 0) rn))
  have Bc:ContinuousAt (fun x : Packet=>bCoef (x 0) (x 4) γ) q:= (((continuousAt_const (x:=q) (y:=(1:ℂ))).sub (((continuousAt_const (x:=q) (y:=(γ:ℂ))).mul ((ct 0).pow 2)).mul ((ct 4).pow 2))).div ((ct 0).pow 2) nq)
  have de:ContinuousAt (fun x : Packet=>determinant (x 0) (x 1) (x 2) (x 3) (x 4) γ lam z) q:= ((Xc.mul ((ct 3).add ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))))).sub ((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))).mul (ct 2)).mul Bc))
  have DX:ContinuousAt (fun x : Packet=>xDrive (x 0) (x 1) (x 2) (x 3) (x 4) γ lam z C V0 0) q:= (((((continuousAt_const (x:=q) (y:=(z:ℂ))).mul ((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))).sub (ct 3)).add (((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (ct 2)).div (ct 0) rn))).mul (continuousAt_const (x:=q) (y:=(C:ℂ)))).add ((((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))).mul (ct 2)).mul (ct 4)).mul (continuousAt_const (x:=q) (y:=(V0:ℂ))))).sub (((((continuousAt_const (x:=q) (y:=(lam:ℂ))).mul (ct 1)).mul ((ct 2).pow 2)).mul (continuousAt_const (x:=q) (y:=(0:ℂ)))).div ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul ((ct 0).pow 2)) n2))
  have DB:ContinuousAt (fun x : Packet=>bDrive (x 0) (x 1) (x 2) (x 4) (x 5) γ lam z C V0 0 0) q:= ((((((((ct 1).mul ((continuousAt_const (x:=q) (y:=(lam:ℂ))).add (continuousAt_const (x:=q) (y:=(2:ℂ))))).div ((ct 0).pow 2) nq).sub (((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))).div (ct 0) rn)).mul (continuousAt_const (x:=q) (y:=(C:ℂ)))).add (((ct 2).mul ((((continuousAt_const (x:=q) (y:=(lam:ℂ))).mul (ct 1)).div ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul ((ct 0).pow 2)) n2).sub ((continuousAt_const (x:=q) (y:=(z:ℂ))).div (ct 0) rn))).mul (continuousAt_const (x:=q) (y:=(0:ℂ))))).sub ((((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul (ct 1)).mul (ct 5)).sub (((((continuousAt_const (x:=q) (y:=(4:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul (ct 2)).mul (ct 4)).div (ct 0) rn)).mul (continuousAt_const (x:=q) (y:=(V0:ℂ))))).add (((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul (ct 2)).mul (ct 4)).mul (continuousAt_const (x:=q) (y:=(0:ℂ)))))
  have XX:ContinuousAt (fun x : Packet=>solvedX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) γ lam z C V0 0 0) q:= (((((ct 3).add ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ))))).mul DX).add ((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))).mul (ct 2)).mul DB)).div de en)
  have BB:ContinuousAt (fun x : Packet=>solvedB (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) γ lam z C V0 0 0) q:= (((Bc.mul DX).add (Xc.mul DB)).div de en)
  have XF:ContinuousAt (fun x : Packet=>xFast (x 0) (x 1) (x 2) (x 3) (x 4) γ lam z C V0) q:= (((((ct 3).add ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ))))).mul ((((continuousAt_const (x:=q) (y:=(-lam:ℂ))).mul (ct 1)).mul (continuousAt_const (x:=q) (y:=(C:ℂ)))).div ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul ((ct 0).pow 2)) n2)).add (((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))).mul ((((((continuousAt_const (x:=q) (y:=(lam:ℂ))).mul (ct 1)).div ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul ((ct 0).pow 2)) n2).sub ((continuousAt_const (x:=q) (y:=(z:ℂ))).div (ct 0) rn)).mul (continuousAt_const (x:=q) (y:=(C:ℂ)))).add ((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul (ct 4)).mul (continuousAt_const (x:=q) (y:=(V0:ℂ))))))).div de en)
  have BF:ContinuousAt (fun x : Packet=>bFast (x 0) (x 1) (x 2) (x 3) (x 4) γ lam z C V0) q:= ((((Bc.mul (ct 2)).mul ((((continuousAt_const (x:=q) (y:=(-lam:ℂ))).mul (ct 1)).mul (continuousAt_const (x:=q) (y:=(C:ℂ)))).div ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul ((ct 0).pow 2)) n2)).add (Xc.mul ((((((continuousAt_const (x:=q) (y:=(lam:ℂ))).mul (ct 1)).div ((continuousAt_const (x:=q) (y:=(2:ℂ))).mul ((ct 0).pow 2)) n2).sub ((continuousAt_const (x:=q) (y:=(z:ℂ))).div (ct 0) rn)).mul (continuousAt_const (x:=q) (y:=(C:ℂ)))).add ((((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul (ct 4)).mul (continuousAt_const (x:=q) (y:=(V0:ℂ))))))).div de en)
  have SM:ContinuousAt (fun x : Packet=>scalarMass (x 0) (x 1) (x 2) (x 4) (x 6) γ lam z) q:= ((((ct 1).mul ((continuousAt_const (x:=q) (y:=(lam:ℂ))).add (((ct 0).pow 2).mul (ct 6)))).add (((((continuousAt_const (x:=q) (y:=(4:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul ((ct 0).pow 2)).mul (ct 2)).mul ((ct 4).pow 2))).sub (((continuousAt_const (x:=q) (y:=(2:ℂ))).mul (continuousAt_const (x:=q) (y:=(z:ℂ)))).mul (ct 0)))
  constructor
  · fin_cases i
    · exact BB
    · exact ((SM.mul (continuousAt_const (x:=q) (y:=(V0:ℂ)))).sub ((ct 7).mul XX))
    · exact (((continuousAt_const (x:=q) (y:=(-2:ℂ))).mul BB).sub ((((continuousAt_const (x:=q) (y:=(4:ℂ))).mul (continuousAt_const (x:=q) (y:=(γ:ℂ)))).mul (ct 4)).mul (continuousAt_const (x:=q) (y:=(V0:ℂ)))))
  · fin_cases i
    · exact BF
    · exact ((((ct 7).neg).mul (ct 2)).mul XF)
    · exact ((continuousAt_const (x:=q) (y:=(-2:ℂ))).mul BF)

lemma mix_exterior {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r)
    (PP : DifferentiableAt ℝ (deriv φ) r) :
    regularMix D (deriv φ) r = r^2*(deriv φ r*qOrbitSlope D S r-D r*qPotentialD g (φ r))/S r := by
  have h:=regular_mix_identity (A.speedSmooth r e) PP (A.speed r e).ne' (A.kg r e)
  rw [Hamilton.metric_coupling_simplifies A e] at h
  exact (eq_div_iff (A.speed r e).ne').mpr (by simpa [mul_comm] using h.symm)

theorem actual_point_continuous {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (P : ∀ t,R<t → DifferentiableAt ℝ φ t) (PP : ∀ t,R<t → DifferentiableAt ℝ (deriv φ) t) :
    ContinuousOn (actualPoint g D S φ) (Ioi R) := by
  intro r e
  have cs:=(A.speedSmooth r e).continuousAt
  have cd:=(A.lapseSmooth r e).continuousAt
  have cz:=(qOrbit_slope_jet A e (P r e) (PP r e)).continuousAt
  have cp:=(PP r e).continuousAt
  have cv:=(actual_potential_mass g (φ r)).continuousAt.comp (P r e).continuousAt
  have cu:ContinuousAt (fun t=>profileMass g (φ t)) r:=(show Continuous (profileMass g) by unfold profileMass;fun_prop).continuousAt.comp (P r e).continuousAt
  have f:ContinuousAt (fun t : ℝ=>t^2*(deriv φ t*qOrbitSlope D S t-D t*qPotentialD g (φ t))/S t) r:=
    ((continuousAt_id.pow 2).mul ((cp.mul cz).sub (cd.mul cv))).div cs (A.speed r e).ne'
  have cm:ContinuousAt (regularMix D (deriv φ)) r:=f.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds e] with t et using mix_exterior A et (PP t et))
  apply ContinuousAt.continuousWithinAt;apply continuousAt_pi.mpr;intro i;fin_cases i <;>
    dsimp [actualPoint,packPoint] <;> fun_prop

theorem actual_point_tip {g γ R k d v p : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d) (P : ∀ t,R<t → DifferentiableAt ℝ φ t)
    (vh : Tendsto φ (𝓝[>]R) (𝓝 v)) (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) :
    Tendsto (actualPoint g D S φ) (𝓝[>]R) (𝓝 (tipPoint g γ R k d v p)) := by
  have ir:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have dl:=lapse_tip A G.optical.tip ph
  have zl:=G.radialTip.add ((dl.div G.optical.tip dp.ne').mul G.tip_zero)
  have Z:Tendsto (qOrbitSlope D S) (𝓝[>]R) (𝓝 k):=by
    change Tendsto (fun x=>deriv S x+(deriv D x/D x)*S x) _ _;simpa using zl
  have pp:=physical_tip_second A G P vh ph
  have V:=(actual_potential_mass g v).continuousAt.tendsto.comp vh
  have U:=(show Continuous (profileMass g) by unfold profileMass;fun_prop).continuousAt.tendsto.comp vh
  have ML:=((((ir.pow 2).mul ph).mul (dl.div G.optical.tip dp.ne')).sub ((ir.pow 2).mul pp)).sub ((ir.const_mul 2).mul ph)
  have M:Tendsto (regularMix D (deriv φ)) (𝓝[>]R) (𝓝 (tipMix R d p (secondTip g γ R k d v p) (d*γ*R*p^2))):=by
    have eq:d*γ*R*p^2=d*(γ*R*p^2):=by ring
    rw [eq];exact ML
  apply tendsto_pi_nhds.mpr;intro i;fin_cases i <;> dsimp [actualPoint,tipPoint,packPoint]
  · exact (Complex.continuous_ofReal.tendsto R).comp ir
  · exact (Complex.continuous_ofReal.tendsto d).comp G.optical.tip
  · simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp G.tip_zero
  · exact (Complex.continuous_ofReal.tendsto k).comp Z
  · exact (Complex.continuous_ofReal.tendsto p).comp ph
  · exact (Complex.continuous_ofReal.tendsto _).comp V
  · exact (Complex.continuous_ofReal.tendsto _).comp U
  · exact (Complex.continuous_ofReal.tendsto _).comp M

#print axioms actual_point_tip
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
