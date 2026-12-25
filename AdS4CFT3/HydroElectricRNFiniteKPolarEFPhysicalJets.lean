import AdS4CFT3.HydroElectricRNFiniteKPolarActualGlobalComponents
import AdS4CFT3.HydroElectricRNFiniteKPolarInvariantSecondRegular
import AdS4CFT3.HydroElectricRNFiniteKPolarEFGaugeTrajectory
import AdS4CFT3.HydroElectricRNFiniteKPolarEFInvariantReadout
/-!
# Actual EF invariant jets obtained from the physical Schwarzschild solution

The physical phase conversion, including the genuine second radial
derivative, is checked explicitly. Inverse rephasing multiplies
the algebraic invariant jet by exp(s depth); derivative terms
combine to give the actual closed-exterior ingoing invariant
second derivative, rather than a merely formal jet conversion.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def PhysicalFamily.spatialWave (F:PhysicalFamily):ℂ:=I*(F.μ:ℂ)*(F.q:ℂ)

lemma PhysicalFamily.spatialWave_square (F:PhysicalFamily):
    F.spatialWave^2= -(F.K:ℂ):=by
  unfold PhysicalFamily.spatialWave
  rw [F.K_eq]
  unfold PhysicalFamily.a
  push_cast
  linear_combination (norm:=ring) (F.μ:ℂ)^2*(F.q:ℂ)^2*I_sq

lemma physical_ef_frequency (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):
    efFrequency ((physicalQuadInput F s ψ ψd v vd).b u) F.spatialWave=s:=by
  change -F.spatialWave*F.w s/(F.q:ℂ)=s
  unfold PhysicalFamily.spatialWave
  calc
    -(I*(F.μ:ℂ)*(F.q:ℂ))*F.w s/(F.q:ℂ)= -I*(F.μ:ℂ)*F.w s:=by
      field_simp [ofReal_ne_zero.mpr F.q0] <;>ring
    _=s:=F.frequency s

lemma physical_ef_wave_square (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):
    F.spatialWave^2= -((physicalQuadInput F s ψ ψd v vd).b u).K:=by
  rw [F.spatialWave_square]
  exact congrArg Neg.neg F.K_eq

lemma rephase_field {a K u:ℝ} {s:ℂ} {Y:ℝ→ℂ}:
    inversePhase a s u*(fieldSch a s Y u/(K:ℂ))=Y u/(K:ℂ):=by
  have n:phase a s u≠0:=Complex.exp_ne_zero _
  unfold inversePhase fieldSch
  field_simp [n]

lemma rephase_slope {a K u:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (N:f a u≠0):
    inversePhase a s u*(slopeSch a s Y D u/(K:ℂ)+
      s/(f a u:ℂ)*(fieldSch a s Y u/(K:ℂ)))=D u/(K:ℂ):=by
  have n:phase a s u≠0:=Complex.exp_ne_zero _
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr N
  unfold inversePhase slopeSch fieldSch
  push_cast
  field_simp [n,f0] <;>ring

/-- The true second derivative of the Schwarzschild slope
profile is the optical phase product rule applied twice. -/
lemma schwarz_second_from_EF {a u:ℝ} {s DD:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (U:u∈Ioo 0 1)
    (Yd:HasDerivAt Y (D u) u) (YD:HasDerivAt D DD u):
    HasDerivAt (slopeSch a s Y D)
      (phase a s u*(DD-2*s/(f a u:ℂ)*D u+
        ((s^2+s*(fp a u:ℂ))/(f a u:ℂ)^2)*Y u)) u:=by
  have p0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  have W:HasDerivAt (fun x=>s/(f a x:ℂ))
      (-s*(fp a u:ℂ)/(f a u:ℂ)^2) u:=by
    apply ((hasDerivAt_const u s).fun_div ((fp_is_deriv a u).ofReal_comp) p0).congr_deriv
    ring
  have J:= (phaseD ha hot ⟨U.1.le,U.2⟩ s).mul (YD.sub (W.mul Yd))
  have E:∀x:ℝ,slopeSch a s Y D x=phase a s x*(D x-s/(f a x:ℂ)*Y x):=by
    intro x
    unfold slopeSch
    push_cast
    ring
  apply (J.congr_of_eventuallyEq (Eventually.of_forall E)).congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply]
  push_cast
  field_simp [p0]
  ring

def physicalEFJet (F:PhysicalFamily) (s:ℂ) (ψ ψd v vd:ℝ→ℂ) (u:ℝ):EFInvariantJet:=
  ⟨ψ u/(F.K:ℂ),ψd u/(F.K:ℂ),invariantPhiSecond F.a F.K s ψ ψd v vd u/(F.K:ℂ),
    v u/(F.K:ℂ),vd u/(F.K:ℂ)⟩

/-- Pointwise optical second-jet conversion, with the abstract
state and its actual derivative data separated from the physical
family's large quadrature and master-solution definitions. -/
lemma rephase_jet_data (b:Background) (p:State) (k:ℂ)
    {a K u:ℝ} {s P2:ℂ} {ψ ψd v vd:ℝ→ℂ}
    (F:b.f=(f a u:ℂ)) (S:efFrequency b k=s) (Fp:b.fp=(fp a u:ℂ))
    (Φ0:p.Φ=fieldSch a s ψ u/(K:ℂ))
    (Φ1:p.Φd=slopeSch a s ψ ψd u/(K:ℂ))
    (V0:p.V=fieldSch a s v u/(K:ℂ))
    (V1:p.Vd=slopeSch a s v vd u/(K:ℂ))
    (Φ2:(first b p).Φd=phase a s u*
      (P2-2*s/(f a u:ℂ)*ψd u+((s^2+s*(fp a u:ℂ))/(f a u:ℂ)^2)*ψ u)/(K:ℂ))
    (N:f a u≠0) (K0:K≠0):
    rephasedInvariantJet b p k (inversePhase a s u)=
      ⟨ψ u/(K:ℂ),ψd u/(K:ℂ),P2/(K:ℂ),v u/(K:ℂ),vd u/(K:ℂ)⟩:=by
  have n:phase a s u≠0:=Complex.exp_ne_zero _
  have f0:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr N
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0
  have hφ:inversePhase a s u*p.Φ=ψ u/(K:ℂ):=by
    rw [Φ0]
    exact rephase_field
  have hφd:inversePhase a s u*efΦd b p k=ψd u/(K:ℂ):=by
    unfold efΦd
    simp only [S,F,Φ0,Φ1]
    exact rephase_slope N
  have hv:inversePhase a s u*p.V=v u/(K:ℂ):=by
    rw [V0]
    exact rephase_field
  have hvd:inversePhase a s u*efVd b p k=vd u/(K:ℂ):=by
    unfold efVd
    simp only [S,F,V0,V1]
    exact rephase_slope N
  have hφdd:inversePhase a s u*efΦddExact b p k=P2/(K:ℂ):=by
    unfold efΦddExact
    simp only [Φ2,S,F,Fp,Φ0,Φ1]
    unfold inversePhase slopeSch fieldSch
    push_cast
    field_simp [n,f0,k0] <;> ring
  unfold rephasedInvariantJet
  rw [hφ,hφd,hφdd,hv,hvd]

/-- Inverse optical rephasing of the actual Schwarzschild invariant
second derivative gives the genuinely regular EF invariant jet.
All four free original boundary component values may be arbitrary. -/
theorem actual_ef_rephased_jet (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd:ℝ→ℂ}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalQuadInput F s ψ ψd v vd
    rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.spatialWave
      (inversePhase F.a s u)=physicalEFJet F s ψ ψd v vd u:=by
  let A:=physicalQuadInput F s ψ ψd v vd
  let P2:=invariantPhiSecond F.a F.K s ψ ψd v vd u
  have O:=actual_quad_input_ok F L
  have V:=invariant_second_regular F.apos F.hot F.Kpos S L
  obtain ⟨_,_,Yd,_,_,_,_,_⟩:=L.pairEquation u U
  have HD:HasDerivAt A.Φd
      (phase F.a s u*(P2-2*s/(f F.a u:ℂ)*ψd u+
        ((s^2+s*(fp F.a u:ℂ))/(f F.a u:ℂ)^2)*ψ u)/(F.K:ℂ)) u:=
    (schwarz_second_from_EF F.apos.le F.hot U Yd (V.phiSecondD u U)).div_const _
  have HA:HasDerivAt A.Φd ((quadProfile A z).d u).Φd u:=quadrature_phi_second O z U
  have E:((quadProfile A z).d u).Φd=
      phase F.a s u*(P2-2*s/(f F.a u:ℂ)*ψd u+
        ((s^2+s*(fp F.a u:ℂ))/(f F.a u:ℂ)^2)*ψ u)/(F.K:ℂ):=
    HA.deriv.symm.trans HD.deriv
  have eS:=physical_ef_frequency F s ψ ψd v vd u
  have eP:((A.b u).fp)=(fp F.a u:ℂ):=(quad_background_coeffs F s ψ ψd v vd U).1
  have N:f F.a u≠0:=(exterior_positive F.apos.le F.hot ⟨U.1.le,U.2⟩).ne'
  change rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.spatialWave
    (inversePhase F.a s u)=⟨ψ u/(F.K:ℂ),ψd u/(F.K:ℂ),P2/(F.K:ℂ),v u/(F.K:ℂ),vd u/(F.K:ℂ)⟩
  exact rephase_jet_data (A.b u) ((quadProfile A z).p u) F.spatialWave
    rfl eS eP rfl rfl rfl rfl E N F.Kpos.ne'

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
