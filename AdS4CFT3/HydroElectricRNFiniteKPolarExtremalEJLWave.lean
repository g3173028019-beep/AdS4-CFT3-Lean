import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFBackground
import AdS4CFT3.HydroElectricRNFiniteKPolarEJLPhysicalWave
/-!
# True extremal coupled Schwarzschild wave

Actual regular EF invariants are multiplied by the true
extremal optical phase; the resulting strongly differentiable
fields obey the original EJL A.3–A.4 equations including their
derivative coupling. The open extremal lapse is strictly
positive, so no undeclared hot regularity is needed.
-/
noncomputable section
set_option maxHeartbeats 400000
open Complex Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
theorem extreme_ejl_couplings {K x:ℝ} (K0:0<K)
    (U:x∈Set.Ioo 0 1):
    ppCoeff 3 K (rootP 3 K) (rootM 3 K) x=(ejlV 3 K x:ℝ) ∧
    pvCoeff 3 K (rootP 3 K) (rootM 3 K) x=(-ejlC4Normalized 3 K x:ℝ) ∧
    vpCoeff 3 K (rootP 3 K) (rootM 3 K) x=
      (-3*(ejlC2Normalized 3 K x+fp 3 x):ℝ) ∧
    vvCoeff 3 K (rootP 3 K) (rootM 3 K) x=(invariantAlpha 3 K x:ℝ):=by
  have h:invariantDen 3 K x≠0:=(extreme_invariant_den_positive K0
    ⟨U.1.le,U.2.le⟩).ne'
  obtain ⟨A,B,C,D⟩:=extreme_coupled_coefficients K0 ⟨U.1.le,U.2.le⟩
  rw [A,B,C,D,ejlV_exact U.1.ne' h,ejlC4_exact U.1.ne' h,ejlC2_exact U.1.ne' h]
  push_cast
  exact ⟨rfl,by ring,by ring,rfl⟩


lemma ext_sch_field_deriv {u:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (U:u∈Ioo 0 1)
    (A:HasDerivAt Y (D u) u):
    HasDerivAt (fieldSch 3 s Y) (slopeSch 3 s Y D u) u:=by
  apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul A).congr_deriv
  unfold slopeSch;ring

theorem ext_coupled_schwarz_physical {K:ℝ} {s:ℂ} (K0:0<K)
    {ψ ψd v vd:ℝ→ℂ}
    (A:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd):
    CoupledSchwarz 3 K s (fieldSch 3 s ψ) (slopeSch 3 s ψ ψd) (momSch 3 s ψ ψd)
      (fieldSch 3 s v) (slopeSch 3 s v vd) (momSch 3 s v vd):=by
  constructor
  · intro u U
    obtain ⟨_,_,p,_,_,_,_,_⟩:=A.pairEquation u U
    exact ext_sch_field_deriv U p
  · intro u U
    obtain ⟨_,_,_,_,v,_,_,_⟩:=A.pairEquation u U
    exact ext_sch_field_deriv U v
  · intro u U
    exact sch_mom_eq (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  · intro u U
    exact sch_mom_eq (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  · intro u U
    obtain ⟨ψdd,vdd,p,pd,b,bd,L,M⟩:=A.pairEquation u U
    obtain ⟨A₁,A₂,A₃,A₄⟩:=extreme_ejl_couplings K0 U
    rw [A₁,A₂] at L
    have F:HasDerivAt (preMomentum 3 s ψ ψd)
        (s*ψd u+(ejlV 3 K u:ℂ)*ψ u-(ejlC4Normalized 3 K u:ℂ)*v u) u:=by
      apply (((fp_is_deriv 3 u).ofReal_comp.fun_mul pd).fun_sub (p.const_mul s)).congr_deriv
      push_cast at L
      linear_combination (norm:=ring) L
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul F).congr_deriv
    unfold fieldSch preMomentum
    push_cast
    field_simp [ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'] <;> ring
  · intro u U
    obtain ⟨ψdd,vdd,p,pd,b,bd,L,M⟩:=A.pairEquation u U
    obtain ⟨A₁,A₂,A₃,A₄⟩:=extreme_ejl_couplings K0 U
    rw [A₃,A₄] at M
    have Q:HasDerivAt (preMomentum 3 s v vd)
        (s*vd u+(invariantAlpha 3 K u:ℂ)*v u-
          (3:ℂ)*(ejlC2Normalized 3 K u:ℂ)*ψ u+
          2*(3:ℂ)*((f 3 u:ℂ)*ψd u-s*ψ u)) u:=by
      apply (((fp_is_deriv 3 u).ofReal_comp.fun_mul bd).fun_sub (b.const_mul s)).congr_deriv
      push_cast at M
      linear_combination (norm:=ring) M
    apply ((ext_phaseD ⟨U.1.le,U.2⟩ s).fun_mul Q).congr_deriv
    unfold fieldSch preMomentum slopeSch
    push_cast
    field_simp [ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'] <;> ring


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
