import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialMixed
import AdS4CFT3.HydroElectricRNFiniteKCanonicalSpectrum
/-!
# Actual nonzero-frequency extremal transverse response matrix

Unit physical master responses arise from the verified
extremal strong Dirichlet solutions. Every actual strong
coupled pair has canonical UV response given by the symmetric
2×2 fixed-source matrix, including signed charge/momentum.
The eigenresponses are the genuine causal solutions, not
merely coefficients from an Ansatz.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma ext_axial_unit_response {K c:ℝ} {s:ℂ} {Y D U E:ℝ→ℂ}
    (K0:0≤K) (rt:rootEq 3 K c) (S:0≤s.re) (s0:s≠0)
    (A:RegularEF 3 K c s Y D) (B:RegularEF 3 K c s U E) (u0:U 0=1):
    canonical s Y D=Y 0*canonical s U E:=by
  let X:=fun u=>Y 0*U u
  let Q:=fun u=>Y 0*E u
  have C:RegularEF 3 K c s X Q:=B.scale (Y 0)
  have h:X 0=Y 0:=by simp [X,u0]
  have f:=axial_arbitrary_regular_unique K0 rt S s0 A C h.symm
  have d:=slope_eqOn A C f (show (0:ℝ)∈Icc 0 1 by norm_num)
  unfold canonical
  rw [d,u0]
  unfold Q
  ring

def extResponseYY (K:ℝ) (P M:ℂ):ℂ:=((rootP 3 K:ℂ)*P-(rootM 3 K:ℂ)*M)/(delta 3 K:ℂ)
def extResponseAA (K:ℝ) (P M:ℂ):ℂ:=((rootP 3 K:ℂ)*M-(rootM 3 K:ℂ)*P)/(delta 3 K:ℂ)
def extResponseYA (K m:ℝ) (P M:ℂ):ℂ:=(m:ℂ)*(P-M)/(delta 3 K:ℂ)

lemma ext_master_canonical (c m:ℝ) (s:ℂ) (Y DY A DA:ℝ→ℂ):
    canonical s (splitField c m Y A) (splitField c m DY DA)=
      (c:ℂ)*canonical s Y DY+(m:ℂ)*canonical s A DA:=by
  unfold canonical splitField;ring

theorem ext_axial_actual_response_matrix {K m:ℝ} {s:ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (S:0≤s.re) (s0:s≠0):
    ∃p d:ℂ,
      (∃P DP:ℝ→ℂ,RegularEF 3 K (rootP 3 K) s P DP∧P 0=1∧p=canonical s P DP)∧
      (∃M DM:ℝ→ℂ,RegularEF 3 K (rootM 3 K) s M DM∧M 0=1∧d=canonical s M DM)∧
      ∀Y DY A DA:ℝ→ℂ,MixedEF 3 K m s Y DY A DA→
        canonical s Y DY=extResponseYY K p d*Y 0+extResponseYA K m p d*A 0 ∧
        canonical s A DA=extResponseYA K m p d*Y 0+extResponseAA K p d*A 0:=by
  have ha:0≤(3:ℝ):=by norm_num
  have m0:m≠0:=by intro z;rw [z] at charge;nlinarith
  obtain ⟨rp,rm⟩:=roots ha K0.le
  obtain ⟨P,DP,AP,psrc,_⟩:=axial_extremal_complete_dirichlet K0.le rp S s0 1
  obtain ⟨M,DM,AM,msrc,_⟩:=axial_extremal_complete_dirichlet K0.le rm S s0 1
  let p:=canonical s P DP
  let d:=canonical s M DM
  refine ⟨p,d,⟨P,DP,AP,psrc,rfl⟩,⟨M,DM,AM,msrc,rfl⟩,?_⟩
  intro Y DY A DA B
  have Prow:=ext_axial_unit_response K0.le rp S s0 (decouple charge rp B) AP psrc
  have Mrow:=ext_axial_unit_response K0.le rm S s0 (decouple charge rm B) AM msrc
  rw [ext_master_canonical,splitField] at Prow Mrow
  change (rootP 3 K:ℂ)*canonical s Y DY+(m:ℂ)*canonical s A DA=
    ((rootP 3 K:ℂ)*Y 0+(m:ℂ)*A 0)*p at Prow
  change (rootM 3 K:ℂ)*canonical s Y DY+(m:ℂ)*canonical s A DA=
    ((rootM 3 K:ℂ)*Y 0+(m:ℂ)*A 0)*d at Mrow
  have δ:(delta 3 K:ℂ)≠0:=ofReal_ne_zero.mpr (delta_pos ha K0.le).ne'
  have prod:=congrArg (fun x:ℝ=>(x:ℂ)) (show rootP 3 K*rootM 3 K= -m^2 by rw [root_product ha K0.le,charge];ring)
  push_cast at prod
  constructor
  · unfold extResponseYY extResponseYA
    field_simp [δ]
    unfold delta;push_cast
    linear_combination (norm:=ring) Prow-Mrow
  · have H:(m:ℂ)*((delta 3 K:ℂ)*canonical s A DA-
        ((m:ℂ)*(p-d)*Y 0+((rootP 3 K:ℂ)*d-(rootM 3 K:ℂ)*p)*A 0))=0:=by
      unfold delta;push_cast
      linear_combination (norm:=ring) (rootP 3 K:ℂ)*Mrow-(rootM 3 K:ℂ)*Prow-(p-d)*Y 0*prod
    have h:=(mul_eq_zero.mp H).resolve_left (ofReal_ne_zero.mpr m0)
    unfold extResponseYA extResponseAA
    field_simp [δ]
    linear_combination (norm:=ring) h

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
