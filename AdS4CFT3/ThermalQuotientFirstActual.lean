import AdS4CFT3.ThermalQuotientFirstPath
/-! The variational charge really is constant along the *constructed*
nonzero hairy branch. No postulate that the two-parameter spacetime
fields are C², or that an arbitrary perturbation obeys linearized
Einstein equations, is needed. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
def qWindowAt {u:ℝ}(U:u∈Ioo (0:ℝ) 1):QWindow:=⟨u/2,(1+u)/2,by linarith[U.1],by linarith[U.2],by linarith[U.2]⟩
lemma qWindowAt_center {u:ℝ}(U:u∈Ioo (0:ℝ) 1):u∈(qWindowAt U).mid:=by constructor <;> dsimp[qWindowAt] <;> linarith[U.1,U.2]
lemma qMUC_diff (g γ:ℝ)(R a c:ℝ→ℝ)(y:ℝ→QSY)(b:ℝ){u:ℝ}(U:u∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (qMUC g γ R a c y b) u:=by
  have V:=(qPVC_jet a y b ⟨U.1,U.2.le⟩).differentiableAt
  have M:DifferentiableAt ℝ (qPM0 g γ a c y b) u:=(qAreaMass_jet g γ _ (qFromRatio_seed (qHairH_reg _ _)) U).differentiableAt
  have Z:DifferentiableAt ℝ (qVUC a y b) u:=qHairField_diff2 _ _ U
  have A:=(qP_jet U.1).differentiableAt.add ((qShapeWeight_diff U.1).const_mul ((a b)^2*c b))
  have Q:=(qPotential_jet g _).differentiableAt.comp u V
  have W:=(Real.hasDerivAt_rpow_const (p:=(-(5/2):ℝ)) (Or.inl U.1.ne')).differentiableAt
  exact (((((differentiableAt_id.const_mul (2*γ)).mul (Z.pow 2)).mul M).sub (((A.mul (Z.pow 2)).add ((W.const_mul (1/2:ℝ)).mul Q)).const_mul γ)).const_mul ((R b)^3))
def qWPM (g γ:ℝ)(R a c:ℝ→ℝ)(y:ℝ→QSY):ℝ→ℝ→ℝ:=qWarp R (qPMC g γ R a c y)
def qWPV (R a:ℝ→ℝ)(y:ℝ→QSY):ℝ→ℝ→ℝ:=qWarp R (qPVC a y)
def qWPL (γ:ℝ)(R a:ℝ→ℝ)(y:ℝ→QSY)(b:ℝ):ℝ→ℝ:=qPull (R b) (qSolvedLapse γ (qPVC a y b))
def QOnPath (g γ:ℝ)(R a c:ℝ→ℝ)(y:ℝ→QSY)(b:ℝ):Prop:=QArealExterior g γ (R b) (qWPM g γ R a c y b) (qWPL γ R a y b) (qWPV R a y b)
theorem actual_first_current {g γ b:ℝ}{R a c:ℝ→ℝ}{y:ℝ→QSY}(P:QHairPath g γ R a c y b)(ON:∀ᶠ s:ℝ in 𝓝 b,QOnPath g γ R a c y s):
    let M:=qWPM g γ R a c y;let φ:=qWPV R a y;let χ:=qWPL γ R a y b
    ∃J:ℝ,∀r,R b<r→qFirstFlux γ (M b) χ (φ b) (qPDot M b) (qPDot φ b) r=J:=by
  let M:=qWPM g γ R a c y;let φ:=qWPV R a y;let χ:=qWPL γ R a y b
  have A:=P.radius;have K:=P.rd.hasDerivAt
  have L(r:ℝ)(B:R b<r):
      DifferentiableAt ℝ (qPDot φ b) r ∧ HasDerivAt (qPDot M b)
      (qLinearMass γ r (qAF (M b) r) (deriv (φ b) r) (qPotentialD g (φ b r)) (qPDot M b r) (qPDot φ b r) (deriv (qPDot φ b) r)) r:=by
    let u:=qUAR (R b) r;have U:=qUAR_mem A B;let W:=qWindowAt U;have X:u∈W.mid:=qWindowAt_center U
    have H:=A.trans B;have T:=qUAR_param K A H;obtain ⟨F,Z⟩:=qRep_scalar P W;obtain ⟨MC,MD⟩:=qRep_mass P W
    have V(s x:ℝ)(I:x∈W.mid):HasDerivAt (qPVC a y s) (qVUC a y s x) x:=qPVC_jet _ _ _ ⟨(W.inside I).1,(W.inside I).2.le⟩
    have G(s x:ℝ)(I:x∈W.mid):HasDerivAt (qPMC g γ R a c y s) (qMUC g γ R a c y s x) x:=qPMC_jet _ _ _ _ _ _ _ (W.inside I)
    have VV:DifferentiableAt ℝ (qVUC a y b) u:=qHairField_diff2 _ _ U
    have C:=qWarp_swap A H K X F Z (Eventually.of_forall V) VV
    have N:=qWarp_swap A H K X MC MD (Eventually.of_forall G) (qMUC_diff g γ R a c y b U)
    have FT:DifferentiableAt ℝ (fun s=>φ s r) b:=(qRep_move F T X (V b u X)).differentiableAt
    have MT:DifferentiableAt ℝ (fun s=>M s r) b:=(qRep_move MC T X (G b u X)).differentiableAt
    let p:=fun s=>qVUC a y s (qUAR (R s) r)*qUDr (R s) r
    let m:=fun s=>qMUC g γ R a c y s (qUAR (R s) r)*qUDr (R s) r
    have PT:DifferentiableAt ℝ p b:=((qRep_move Z T X VV.hasDerivAt).fun_mul (qUW_s A H K)).differentiableAt
    have pv:∀ᶠ s:ℝ in 𝓝 b,deriv (φ s) r=p s:=by
      filter_upwards[T.continuousAt.eventually (isOpen_Ioo.mem_nhds X)] with s S
      exact ((V s _ S).comp r (qUAR_jet (R s) H.ne')).deriv
    have E:∀ᶠ s:ℝ in 𝓝 b,m s=γ*r^2*(qBlack r (M s r)*(p s)^2/2+qPotential g (φ s r)):=by
      filter_upwards[ON,pv,T.continuousAt.eventually (isOpen_Ioo.mem_nhds X),P.rd.continuousAt.eventually (Iio_mem_nhds B)] with s Y D S ZR
      have J:=((G s _ S).comp r (qUAR_jet (R s) H.ne')).unique (Y.mass r ZR)
      change m s=γ*r^2*(qBlack r (M s r)*(deriv (φ s) r)^2/2+qPotential g (φ s r)) at J;rwa[D] at J
    have L:=((qMass_load_variation g γ H.ne' MT.hasDerivAt FT.hasDerivAt PT.hasDerivAt).congr_of_eventuallyEq E).deriv
    refine ⟨C.differentiableAt,?_⟩
    change HasDerivAt (qPDot M b) (deriv m b) r at N
    apply N.congr_deriv;change deriv m b=_
    rw[L,←pv.self_of_nhds,show deriv p b=deriv (qPDot φ b) r from C.deriv.symm];rfl
  exact first_flux_conserved ON.self_of_nhds (fun r B=>(L r B).1) (fun r B=>(L r B).2)
def qTR (g γ a:ℝ):ℝ:=qFixedR g γ (a^2)
def qTC (g γ a:ℝ):ℝ:=qFixedC g γ (a^2)
def qTY (g γ a:ℝ):QSY:=qFixedY g γ (a^2)
lemma qThermal_path (g γ:ℝ):∀ᶠ b:ℝ in 𝓝 0,QHairPath g γ (qTR g γ) id (qTC g γ) (qTY g γ) b ∧ (∀ᶠ s:ℝ in 𝓝 b,QOnPath g γ (qTR g γ) id (qTC g γ) (qTY g γ) s):=by
  have Q:=qSquare_at_zero
  have G:=Q.eventually (fixed_boundary_integral g γ);have T:=Q.eventually (fixed_boundary_shape g γ)
  have C':ContDiffAt ℝ 1 (qFixedC g γ) ((0:ℝ)^2):=by simpa using qFixedC_C1 g γ
  have Z:ContDiffAt ℝ 1 (fun a:ℝ=>a^2) 0:=by fun_prop
  have C:=C'.comp 0 Z
  have O:∀ᶠ s:ℝ in 𝓝 0,QOnPath g γ (qTR g γ) id (qTC g γ) (qTY g γ) s:=by
    filter_upwards[fixed_thermal_areal g γ,T] with s E D;unfold QOnPath
    change QArealExterior g γ (qTR g γ s) (qPhysM (qTR g γ s) (qAreaMass g γ (s^2*qTC g γ s) (qFixedField g γ s))) (qPull (qTR g γ s) (qSolvedLapse γ (qFixedField g γ s))) (qPull (qTR g γ s) (qFixedField g γ s))
    change qShapeShift (qTR g γ s)=s^2*qTC g γ s at D;rw[←D];exact E
  filter_upwards[smooth_nonzero_thermal_family g γ,C.eventually (by decide),(eventually_eventually_nhds.mpr (G.and T)),eventually_eventually_nhds.mpr O] with b B K H I
  exact ⟨⟨Real.exp_pos _,B.2.differentiableAt one_ne_zero,differentiableAt_id,K.differentiableAt one_ne_zero,B.1.differentiableAt one_ne_zero,H⟩,I⟩
theorem actual_thermal_first_current (g γ:ℝ):∀ᶠ b:ℝ in 𝓝 0,
    let M:=qWPM g γ (qTR g γ) id (qTC g γ) (qTY g γ);let v:=qWPV (qTR g γ) id (qTY g γ);let χ:=qWPL γ (qTR g γ) id (qTY g γ) b
    ∃J:ℝ,∀r,qTR g γ b<r→qFirstFlux γ (M b) χ (v b) (qPDot M b) (qPDot v b) r=J:=by
  filter_upwards[qThermal_path g γ] with b P;exact actual_first_current P.1 P.2
#print axioms actual_thermal_first_current
end
end AdS4CFT3.Scalar.Thermal
