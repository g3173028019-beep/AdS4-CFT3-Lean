import AdS4CFT3.HydroElectricRNFiniteKPolarFullSources
/-!
# Coupled electric RN polar gauge invariants as actual radial fields

EJL (3.29) changes basis between the two gauge-invariant
fields and the master eigenmodes. In inverse radius u the
mixing coefficient is c/4−a u. We retain the common K scaling
of the master fields: ψ=K Φ and v=K (a/μ) A. Their exact
EF coupled equation is obtained by differentiating this
u-dependent transformation. The master solutions prove actual
global regular invariant fields, not only a formal matrix
diagonalization at one radius.
-/
noncomputable section
open Complex Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

def mixing (a c u:ℝ):ℂ:=(c:ℂ)/4-(a:ℂ)*u
def gap (c e:ℝ):ℂ:=((c:ℂ)-(e:ℂ))/4

lemma gap_ne {c e:ℝ} (h:c≠e):gap c e≠0:=by
  unfold gap
  exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) (by norm_num)

lemma mixing_gap (a c e u:ℝ):mixing a c u-mixing a e u=gap c e:=by
  unfold mixing gap;ring

lemma mixing_deriv (a c u:ℝ):HasDerivAt (mixing a c) (-(a:ℂ)) u:=by
  unfold mixing
  exact ((hasDerivAt_const u ((c:ℂ)/4)).sub
    (Complex.ofRealCLM.hasDerivAt.const_mul (a:ℂ))).congr_deriv (by simp)

def invPsi (c e:ℝ) (Y X:ℝ→ℂ) (u:ℝ):ℂ:=(Y u-X u)/gap c e
def invV (a c e:ℝ) (Y X:ℝ→ℂ) (u:ℝ):ℂ:=
  (mixing a c u*X u-mixing a e u*Y u)/gap c e

lemma invariant_forward {a c e u:ℝ} (ce:c≠e) (Y X:ℝ→ℂ):
    mixing a c u*invPsi c e Y X u+invV a c e Y X u=Y u ∧
    mixing a e u*invPsi c e Y X u+invV a c e Y X u=X u:=by
  have d:=gap_ne ce
  have g:=mixing_gap a c e u
  constructor <;> unfold invPsi invV <;>field_simp [d]
  · linear_combination (norm:=ring) Y u*g
  · linear_combination (norm:=ring) X u*g

def invSlopeV (a c e:ℝ) (Y D X Q:ℝ→ℂ) (u:ℝ):ℂ:=
  (a:ℂ)*invPsi c e Y X u+invV a c e D Q u

def invSecondV (a c e u:ℝ) (D Q:ℝ→ℂ) (Z W:ℂ):ℂ:=
  2*(a:ℂ)*invPsi c e D Q u+
    (mixing a c u*W-mixing a e u*Z)/gap c e

lemma psi_deriv {c e u:ℝ} {Y X:ℝ→ℂ} {D Q:ℂ}
    (A:HasDerivAt Y D u) (B:HasDerivAt X Q u):
    HasDerivAt (invPsi c e Y X) ((D-Q)/gap c e) u:=
  (A.sub B).div_const _

lemma v_deriv {a c e u:ℝ} {Y D X Q:ℝ→ℂ}
    (A:HasDerivAt Y (D u) u) (B:HasDerivAt X (Q u) u):
    HasDerivAt (invV a c e Y X) (invSlopeV a c e Y D X Q u) u:=by
  apply ((((mixing_deriv a c u).mul B).sub ((mixing_deriv a e u).mul A)).div_const _).congr_deriv
  unfold invSlopeV invV invPsi
  ring

lemma v_second {a c e u:ℝ} {Y D X Q:ℝ→ℂ} {Z W:ℂ}
    (A:HasDerivAt Y (D u) u) (B:HasDerivAt X (Q u) u)
    (C:HasDerivAt D Z u) (E:HasDerivAt Q W u):
    HasDerivAt (invSlopeV a c e Y D X Q) (invSecondV a c e u D Q Z W) u:=by
  unfold invSlopeV
  apply (( (psi_deriv (c:=c) (e:=e) A B).const_mul (a:ℂ)).add
    ((((mixing_deriv a c u).mul E).sub ((mixing_deriv a e u).mul C)).div_const _)).congr_deriv
  unfold invSecondV invPsi
  ring

def ppCoeff (a K c e u:ℝ):ℂ:=
  ((potential a K c u:ℂ)*mixing a c u-(potential a K e u:ℂ)*mixing a e u)/gap c e
def pvCoeff (a K c e u:ℝ):ℂ:=
  ((potential a K c u:ℂ)-(potential a K e u:ℂ))/gap c e
def vpCoeff (a K c e u:ℝ):ℂ:=
  mixing a c u*mixing a e u*((potential a K e u:ℂ)-(potential a K c u:ℂ))/gap c e
def vvCoeff (a K c e u:ℝ):ℂ:=
  (mixing a c u*(potential a K e u:ℂ)-mixing a e u*(potential a K c u:ℂ))/gap c e

/-- The genuinely coupled equation for the first gauge invariant.
The other one has a first derivative coupling from the varying
basis, which cannot be dropped. -/
structure InvariantPair (a K c e:ℝ) (s:ℂ) (ψ ψd v vd:ℝ→ℂ):Prop where
  psiC:ContinuousOn ψ (Icc 0 1)
  psiSlopeC:ContinuousOn ψd (Icc 0 1)
  vC:ContinuousOn v (Icc 0 1)
  vSlopeC:ContinuousOn vd (Icc 0 1)
  pairEquation:∀u∈Ioo (0:ℝ) 1,∃ψdd vdd:ℂ,
    HasDerivAt ψ (ψd u) u ∧ HasDerivAt ψd ψdd u ∧
    HasDerivAt v (vd u) u ∧ HasDerivAt vd vdd u ∧
    (f a u:ℂ)*ψdd+((fp a u:ℂ)-2*s)*ψd u=
      ppCoeff a K c e u*ψ u+pvCoeff a K c e u*v u ∧
    (f a u:ℂ)*vdd+((fp a u:ℂ)-2*s)*vd u=
      vpCoeff a K c e u*ψ u+vvCoeff a K c e u*v u+
      (a:ℂ)*(2*(f a u:ℂ)*ψd u+((fp a u:ℂ)-2*s)*ψ u)

lemma inv_psi_cont {c e:ℝ} {Y X:ℝ→ℂ} {S:Set ℝ}
    (A:ContinuousOn Y S) (B:ContinuousOn X S):
    ContinuousOn (invPsi c e Y X) S:=(A.sub B).div_const _

lemma inv_v_cont {a c e:ℝ} {Y X:ℝ→ℂ} {S:Set ℝ}
    (A:ContinuousOn Y S) (B:ContinuousOn X S):
    ContinuousOn (invV a c e Y X) S:=by
  have C:Continuous (mixing a c):=continuous_iff_continuousAt.mpr (fun u=>(mixing_deriv a c u).continuousAt)
  have E:Continuous (mixing a e):=continuous_iff_continuousAt.mpr (fun u=>(mixing_deriv a e u).continuousAt)
  exact ((C.continuousOn.mul B).sub (E.continuousOn.mul A)).div_const _

lemma invariant_algebra {a K c e u:ℝ} {s y x d q Z W:ℂ}
    (ce:c≠e)
    (Y:(f a u:ℂ)*Z+((fp a u:ℂ)-2*s)*d-(potential a K c u:ℂ)*y=0)
    (X:(f a u:ℂ)*W+((fp a u:ℂ)-2*s)*q-(potential a K e u:ℂ)*x=0):
    let ψ:ℂ:=(y-x)/gap c e
    let ψd:ℂ:=(d-q)/gap c e
    let v:ℂ:=(mixing a c u*x-mixing a e u*y)/gap c e
    let vd:ℂ:=(a:ℂ)*ψ+(mixing a c u*q-mixing a e u*d)/gap c e
    (f a u:ℂ)*((Z-W)/gap c e)+((fp a u:ℂ)-2*s)*ψd=
      ppCoeff a K c e u*ψ+pvCoeff a K c e u*v ∧
    (f a u:ℂ)*((2*(a:ℂ)*ψd)+(mixing a c u*W-mixing a e u*Z)/gap c e)+((fp a u:ℂ)-2*s)*vd=
      vpCoeff a K c e u*ψ+vvCoeff a K c e u*v+
      (a:ℂ)*(2*(f a u:ℂ)*ψd+((fp a u:ℂ)-2*s)*ψ):=by
  have gn:=gap_ne ce
  have g:=mixing_gap a c e u
  dsimp [ppCoeff,pvCoeff,vpCoeff,vvCoeff]
  constructor <;>field_simp [gn]
  · linear_combination (norm:=ring) gap c e*(Y-X)+
      ((potential a K c u:ℂ)*y-(potential a K e u:ℂ)*x)*(-g)
  · linear_combination (norm:=ring) gap c e*(mixing a c u*X-mixing a e u*Y)+
      (mixing a c u*(potential a K e u:ℂ)*x-mixing a e u*(potential a K c u:ℂ)*y)*(-g)

/-- The exact global pair generated by the two actual master waves. -/
theorem global_invariant_pair {a K c e:ℝ} {s:ℂ} {Y D X Q:ℝ→ℂ}
    (ce:c≠e) (A:Regular a K c s Y D) (B:Regular a K e s X Q):
    InvariantPair a K c e s (invPsi c e Y X) (invPsi c e D Q)
      (invV a c e Y X) (invSlopeV a c e Y D X Q):=by
  refine ⟨inv_psi_cont A.fieldC B.fieldC,inv_psi_cont A.slopeC B.slopeC,
    inv_v_cont A.fieldC B.fieldC,?_,?_⟩
  · exact ((inv_psi_cont (c:=c) (e:=e) A.fieldC B.fieldC).const_mul (a:ℂ)).add
      (inv_v_cont A.slopeC B.slopeC)
  · intro u U
    obtain ⟨Z,y,d,Yeq⟩:=A.equation u U
    obtain ⟨W,x,q,Xeq⟩:=B.equation u U
    have H:=invariant_algebra ce Yeq Xeq
    exact ⟨(Z-W)/gap c e,invSecondV a c e u D Q Z W,
      psi_deriv y x,psi_deriv d q,v_deriv y x,v_second y x d q,H.1,H.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

