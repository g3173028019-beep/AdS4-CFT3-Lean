import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticMixed
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticResponse
/-!
# Actual static transverse reciprocal response at fixed K>0

The two real unit-source outer Dirichlet waves define both
canonical static response eigenvalues. Their inverse exact
signed-charge eigenbasis gives the physical mixed reciprocal
matrix for every actual decaying solution, without any
assumption that the response at s=0 is the limit of s≠0.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open ExtremeOuter

lemma AxialStaticRegular.scale {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:AxialStaticRegular K c Y D P) (h:ℂ):
    AxialStaticRegular K c (fun u=>h*Y u) (fun u=>h*D u) (fun u=>h*P u):=by
  refine ⟨?_,A.fieldC.const_mul h,A.slopeC.const_mul h,A.uvP.const_mul h,?_,?_⟩
  · constructor
    · intro u U;exact (A.wave.field u U).const_mul h
    · intro u U;rw [A.wave.momentum u U];ring
    · intro u U;apply ((A.wave.equation u U).const_mul h).congr_deriv;ring
  · simpa only [mul_zero] using A.irY.const_mul h
  · simpa only [mul_zero] using A.irP.const_mul h

lemma AxialStaticRegular.conjugate {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:AxialStaticRegular K c Y D P):
    AxialStaticRegular K c (fun u=>conj (Y u)) (fun u=>conj (D u)) (fun u=>conj (P u)):=by
  have C (z:ℂ):ContinuousAt conj z:=Complex.continuous_conj.continuousAt
  refine ⟨?_,Complex.continuous_conj.comp_continuousOn A.fieldC,
    Complex.continuous_conj.comp_continuousOn A.slopeC,(C (P 0)).tendsto.comp A.uvP,?_,?_⟩
  · constructor
    · intro u U;exact Polar.Extremal.static_conj_jet (A.wave.field u U)
    · intro u U;rw [A.wave.momentum u U,map_mul,Complex.conj_ofReal]
    · intro u U;simpa [map_mul,map_add,map_div₀] using Polar.Extremal.static_conj_jet (A.wave.equation u U)
  · simpa only [map_zero,Function.comp_def] using (C 0).tendsto.comp A.irY
  · simpa only [map_zero,Function.comp_def] using (C 0).tendsto.comp A.irP

lemma axial_static_unit_real {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {Y D P:ℝ→ℂ} (A:AxialStaticRegular K c Y D P) (src:Y 0=1):
    (P 0).im=0:=by
  have C:conj (Y 0)=Y 0:=by rw [src,map_one]
  have E:conj (P 0)=P 0:=(axial_static_unique K0 rt A.conjugate A C).2.2 (by norm_num)
  have H:=congrArg Complex.im E
  simp only [Complex.conj_im] at H
  linarith

lemma axial_static_unit_source_response {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {Y D P U E Q:ℝ→ℂ} (A:AxialStaticRegular K c Y D P)
    (B:AxialStaticRegular K c U E Q) (src:U 0=1):
    P 0=Y 0*Q 0:=by
  have C:=axial_static_unique K0 rt A (B.scale (Y 0)) (by change Y 0=Y 0*U 0;rw [src,mul_one])
  exact C.2.2 (by norm_num)

theorem actual_static_axial_response_matrix {K m:ℝ}
    (K0:0<K) (charge:m^2=4*3*K):
    ∃p d:ℂ,p.im=0∧d.im=0∧
      (∃Y DY P:ℝ→ℂ,AxialStaticRegular K (rootP 3 K) Y DY P∧Y 0=1∧P 0=p)∧
      (∃X DX Q:ℝ→ℂ,AxialStaticRegular K (rootM 3 K) X DX Q∧X 0=1∧Q 0=d)∧
      ∀Y P A Q:ℝ→ℂ,StaticMixedPair K m Y P A Q→
        P 0=extResponseYY K p d*Y 0+extResponseYA K m p d*A 0∧
        Q 0=extResponseYA K m p d*Y 0+extResponseAA K p d*A 0:=by
  have ha:0≤(3:ℝ):=by norm_num
  have m0:m≠0:=by intro e;rw [e] at charge;nlinarith
  obtain ⟨rp,rm⟩:=roots ha K0.le
  obtain ⟨R,DR,PR,Cp,AP,hp,_,_,_,_⟩:=actual_axial_static_outer K0 rp (lp_pos K0) (lp_mass K0) 1
  obtain ⟨L,DL,PL,Cm,AM,hm,_,_,_,_⟩:=actual_axial_static_outer K0 rm (lm_pos K0) (lm_mass K0) 1
  let p:=PR 0
  let d:=PL 0
  refine ⟨p,d,axial_static_unit_real K0 rp AP hp,axial_static_unit_real K0 rm AM hm,
    ⟨R,DR,PR,AP,hp,rfl⟩,⟨L,DL,PL,AM,hm,rfl⟩,?_⟩
  intro Y P A Q B
  have Prow:=axial_static_unit_source_response K0 rp (static_mixed_split charge rp B) AP hp
  have Mrow:=axial_static_unit_source_response K0 rm (static_mixed_split charge rm B) AM hm
  change (rootP 3 K:ℂ)*P 0+(m:ℂ)*Q 0=
    ((rootP 3 K:ℂ)*Y 0+(m:ℂ)*A 0)*p at Prow
  change (rootM 3 K:ℂ)*P 0+(m:ℂ)*Q 0=
    ((rootM 3 K:ℂ)*Y 0+(m:ℂ)*A 0)*d at Mrow
  have δ:(delta 3 K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha K0.le).ne'
  have prod:=congrArg (fun x:ℝ=>(x:ℂ))
    (show rootP 3 K*rootM 3 K= -m^2 by rw [root_product ha K0.le,charge];ring)
  push_cast at prod
  constructor
  · unfold extResponseYY extResponseYA
    field_simp [δ]
    unfold delta;push_cast
    linear_combination (norm:=ring) Prow-Mrow
  · have H:(m:ℂ)*((delta 3 K:ℂ)*Q 0-
      ((m:ℂ)*(p-d)*Y 0+((rootP 3 K:ℂ)*d-(rootM 3 K:ℂ)*p)*A 0))=0:=by
      unfold delta;push_cast
      linear_combination (norm:=ring) (rootP 3 K:ℂ)*Mrow-(rootM 3 K:ℂ)*Prow-(p-d)*Y 0*prod
    have h:=(mul_eq_zero.mp H).resolve_left (ofReal_ne_zero.mpr m0)
    unfold extResponseYA extResponseAA
    field_simp [δ]
    linear_combination (norm:=ring) h

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
