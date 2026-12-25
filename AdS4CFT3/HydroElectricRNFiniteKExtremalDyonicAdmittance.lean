import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalLongitudinalPassive
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialPositiveReal
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFCovariant
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalFullPhysical
/-!
# Actual all-angle extremal laboratory source nondegeneracy

At a=3, K>0, nonzero closed causal s, the genuine pure
electric longitudinal and transverse fixed-metric source
solutions have strict positive-real admittances. Both are
now tied to actual full covariant EF profiles. Therefore
the physical Hodge-rotated electromagnetic source matrix is
invertible for every real charge angle; no separate
assumption about analytic response denominators, the
pure-magnetic endpoint, or special nonzero frequency is used.
The exactly static division-by-frequency chart is excluded.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial

def labDen (L U:ℂ) (C S:ℝ):ℂ:=(C:ℂ)^2+(S:ℂ)^2*L*U

lemma ext_lab_den_nonzero {L U:ℂ} (lp:0<L.re) (up:0<U.re) {C S:ℝ}
    (angle:C^2+S^2=1):labDen L U C S≠0:=by
  have l0:L≠0:=fun h=>by rw [h] at lp;exact (not_lt_of_ge le_rfl) lp
  by_cases s0:S=0
  · have c0:C≠0:=by intro h;rw [h,s0] at angle;norm_num at angle
    simpa [labDen,s0] using (pow_ne_zero 2 (ofReal_ne_zero.mpr c0):((C:ℂ)^2)≠0)
  · intro h
    have s:(S:ℂ)≠0:=ofReal_ne_zero.mpr s0
    have E:U= -((C^2/S^2:ℝ):ℂ)*L⁻¹:=by
      unfold labDen at h
      push_cast
      field_simp [s,l0] at h ⊢
      linear_combination (norm:=ring) h
    have v:=congrArg Complex.re E
    simp only [Complex.neg_re,Complex.neg_im,neg_zero,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,Complex.inv_re] at v
    have k:0≤C^2/S^2:=by positivity
    have r:0≤L.re/Complex.normSq L:=div_nonneg lp.le (Complex.normSq_nonneg L)
    nlinarith only [v,up,mul_nonneg k r]

structure ActualExtremalLongitudinalAdmittance (F:ExtremePhysicalFamily) (s L:ℂ):Prop where
  physical:∃ψ ψd v vd:ℝ→ℂ,
    InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd ∧
    CoupledUV 3 F.K F.μ s 0 1 zeroLabMetric (F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v) ψ ψd v vd∧
    UVWard 3 F.q (F.w s) zeroLabMetric (unitLabElectric F) (F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v)∧
    ExtremeEFDirectOn F s ψ ψd v vd∧L= -s*(F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v).a_t

structure ActualExtremalTransverseAdmittance (F:ExtremePhysicalFamily) (s U:ℂ):Prop where
  physical:∃Y DY A DA:ℝ→ℂ, MixedEF 3 F.K ((F.μ*F.q)*(2*F.μ)) s Y DY A DA∧
    Y 0=0∧A 0=1∧ActualAxialEFCovariant (F.μ*F.q) (2*F.μ) s Y DY A∧
    U=canonical s A DA/(-s)

theorem actual_extremal_closed_admittances (F:ExtremePhysicalFamily) {s:ℂ}
    (C:0≤s.re) (s0:s≠0):
    ∃L U:ℂ,ActualExtremalLongitudinalAdmittance F s L∧
      ActualExtremalTransverseAdmittance F s U∧0<L.re∧0<U.re∧
      ∀c b:ℝ,c^2+b^2=1→labDen L U c b≠0:=by
  obtain ⟨ψ,ψd,v,vd,A,B,W⟩:=F.actual_coupled_extremal C s0 zeroLabMetric (unitLabElectric F)
  rw [lab_metric_zero,lab_electric_unit] at B
  let L:= -s*(F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v).a_t
  have Lp:0<L.re:=actual_extremal_longitudinal_positive_real F.Kpos F.μ0.ne' C s0 A B
  let k:=F.μ*F.q
  let n:=2*F.μ
  have k0:k≠0:=mul_ne_zero F.μ0.ne' F.q0
  have n2:n^2=12:=by dsimp [n];nlinarith [F.μsq]
  have mn:(k*n)^2=4*3*F.K:=by unfold ExtremePhysicalFamily.K;change (k*n)^2=4*3*k^2;rw [mul_pow,n2];ring
  obtain ⟨Y,DY,E,DE,T,Y0,E0,_,_,_,_,_,P⟩:=actual_extremal_transverse_full_covariant k0 n2 C s0 0 0 1
  have hY:Y 0=0:=by simpa using Y0
  let U:=canonical s E DE/(-s)
  have Up:0<U.re:=actual_extremal_transverse_positive_real F.Kpos mn C s0 T hY E0
  exact ⟨L,U,⟨ψ,ψd,v,vd,A,B,W,extreme_ef_direct_on F C s0 A,rfl⟩,
    ⟨Y,DY,E,DE,T,hY,E0,P,rfl⟩,Lp,Up,fun c b H=>ext_lab_den_nonzero Lp Up H⟩

def rotatedOrigX (L U:ℂ) (C S:ℝ) (Ex Ey:ℂ):ℂ:=
  ((C:ℂ)*Ex-(S:ℂ)*U*Ey)/labDen L U C S
def rotatedOrigY (L U:ℂ) (C S:ℝ) (Ex Ey:ℂ):ℂ:=
  ((S:ℂ)*L*Ex+(C:ℂ)*Ey)/labDen L U C S
def labHall (L U:ℂ) (C S:ℝ):ℂ:=
  (C:ℂ)*(S:ℂ)*(1-L*U)/labDen L U C S

theorem actual_extremal_rotated_boundary_solution {L U:ℂ} (lp:0<L.re) (up:0<U.re)
    {C S:ℝ} (angle:C^2+S^2=1) (Ex Ey:ℂ):
    let x:=rotatedOrigX L U C S Ex Ey
    let y:=rotatedOrigY L U C S Ex Ey
    (C:ℂ)*x+(S:ℂ)*U*y=Ex ∧
    (C:ℂ)*y-(S:ℂ)*L*x=Ey ∧
    (C:ℂ)*L*x+(S:ℂ)*y=L/labDen L U C S*Ex+labHall L U C S*Ey∧
    (C:ℂ)*U*y-(S:ℂ)*x=U/labDen L U C S*Ey-labHall L U C S*Ex:=by
  have n:=ext_lab_den_nonzero lp up angle
  have H:(C:ℂ)^2+(S:ℂ)^2=1:=by exact_mod_cast angle
  dsimp only
  unfold rotatedOrigX rotatedOrigY labHall
  constructor
  · field_simp [n];unfold labDen;ring
  constructor
  · field_simp [n];unfold labDen;ring
  constructor
  · field_simp [n];linear_combination (norm:=ring) L*Ex*H
  · field_simp [n];linear_combination (norm:=ring) U*Ey*H

/-- Every laboratory pair of electromagnetic Dirichlet sources
at arbitrary physical dyonic angle admits a unique algebraic
Hodge source inversion in the same actual extremal response
graph. The metric sources in this conductivity statement are
fixed at zero. -/
theorem actual_extremal_all_angle_conductivity (F:ExtremePhysicalFamily) {s:ℂ}
    (C:0≤s.re) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) (Ex Ey:ℂ):
    ∃L U x y:ℂ,ActualExtremalLongitudinalAdmittance F s L ∧ ActualExtremalTransverseAdmittance F s U∧
      labDen L U c b≠0 ∧
      (c:ℂ)*x+(b:ℂ)*U*y=Ex∧(c:ℂ)*y-(b:ℂ)*L*x=Ey∧
      (c:ℂ)*L*x+(b:ℂ)*y=L/labDen L U c b*Ex+labHall L U c b*Ey∧
      (c:ℂ)*U*y-(b:ℂ)*x=U/labDen L U c b*Ey-labHall L U c b*Ex∧
      ∀X Y:ℂ,(c:ℂ)*X+(b:ℂ)*U*Y=Ex→(c:ℂ)*Y-(b:ℂ)*L*X=Ey→X=x∧Y=y:=by
  obtain ⟨L,U,A,B,Lp,Up,H⟩:=actual_extremal_closed_admittances F C s0
  let x:=rotatedOrigX L U c b Ex Ey
  let y:=rotatedOrigY L U c b Ex Ey
  obtain ⟨p,q,j,k⟩:=actual_extremal_rotated_boundary_solution Lp Up angle Ex Ey
  have n:=H c b angle
  refine ⟨L,U,x,y,A,B,n,p,q,j,k,?_⟩
  intro X Y P Q
  have E:labDen L U c b*(X-x)=0:=by
    unfold labDen
    linear_combination (norm:=ring) (c:ℂ)*(P-p)-(b:ℂ)*U*(Q-q)
  have F':labDen L U c b*(Y-y)=0:=by
    unfold labDen
    linear_combination (norm:=ring) (b:ℂ)*L*(P-p)+(c:ℂ)*(Q-q)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left n),sub_eq_zero.mp ((mul_eq_zero.mp F').resolve_left n)⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
