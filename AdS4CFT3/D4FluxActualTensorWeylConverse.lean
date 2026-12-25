import AdS4CFT3.D4FluxActualTensorWeylConstruction
import AdS4CFT3.D4FluxActualTensorQuadraticJets

/-! # Every actual quadratic TT harmonic is uniquely an ambient Weyl tensor

The inverse curvature constructed from the constant polynomial
second jets is W_iajb=(D_ijab−D_ajib)/3. The cyclic Young
identity and pair symmetries imply both antisymmetric pairs,
pair exchange and algebraic Bianchi. The Ricci trace is zero
because the actual tensor has zero coefficient Laplace and
ambient divergence. Evaluating the curvature wave's second
jets yields the original D exactly, so quadratic homogeneous
restriction injectivity and the true polynomial jet uniqueness
prove that the lowest tensor harmonic family is precisely the
ambient algebraic Weyl family. No character input is required. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorWeylConverse
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualTensorWeylConstruction
open D4FluxActualTensorQuadraticJets
open MvPolynomial

def recover (T:Field):Curv:=fun i a j b=>(jet T i j a b-jet T a j i b)/3
theorem recover_first (T:Field):antisym₁ (recover T):=by
  intro i a j b
  simp only [recover]
  ring
theorem recover_second {T:Field} (h:tensorTT 2 T):antisym₂ (recover T):=by
  intro i a j b
  simp only [recover]
  have A:=jet_cross_exchange h i j a b
  have B:=jet_pair_exchange h i j a b
  rw [jet_slots₂ T i b a j,A,←B]
  ring
theorem recover_pair {T:Field} (h:tensorTT 2 T):pairSym (recover T):=by
  intro i a j b
  simp only [recover]
  rw [jet_slots₁ h.2.1 j i,jet_slots₂ T i j b a,jet_slots₁ h.2.1 b i,
    jet_cross_exchange h i j a b]
theorem recover_bianchi {T:Field} (h:tensorTT 2 T):bianchi (recover T):=by
  intro i a j b
  simp only [recover]
  have A:=jet_cross_exchange h i j a b
  have B:=jet_cross_exchange h i j b a
  have C:=jet_pair_exchange h i j a b
  rw [A,jet_slots₁ h.2.1 j b,
      jet_slots₂ T i a b j,B,jet_slots₁ h.2.1 b a,←C]
  ring
theorem lap_trace_jet {T:Field} (h:tensorTT 2 T) (i j:Axis):
    ∑a:Axis,jet T i j a a=0:=by
  have E:=congrArg constantCoeff (h.1 (i,j)).2
  simpa [scalarLap_apply,jet,second,map_sum] using E
theorem div_trace_jet {T:Field} (h:tensorTT 2 T) (i j:Axis):
    ∑a:Axis,jet T a j i a=0:=by
  have E:=congrArg (fun f:P=>constantCoeff (pderiv i f)) (harmonic_divergence h.1 h.2.2.2 j)
  simp only [divergence,map_sum,map_zero] at E
  unfold jet second
  simp_rw [pderiv_comm _ i]
  exact E
theorem recover_ricci {T:Field} (h:tensorTT 2 T) (i j:Axis):ricci (recover T) i j=0:=by
  simp only [ricci,recover,sub_div,Finset.sum_sub_distrib,←Finset.sum_div,lap_trace_jet h,
    div_trace_jet h,zero_div,sub_self]
theorem recovered_Weyl {T:Field} (h:tensorTT 2 T):Weyl (recover T):=
  ⟨recover_first T,recover_second h,recover_pair h,recover_bianchi h,recover_ricci h⟩
theorem recovered_jet {T:Field} (h:tensorTT 2 T) (i j a b:Axis):
    jet (wave (recover T)) i j a b=jet T i j a b:=by
  rw [jet,second,wave_second,constantCoeff_C]
  simp only [recover,jet_slots₂ T i j b a]
  have E:=jet_cyclic h i j a b
  linear_combination -E/3
theorem wave_recovered {T:Field} (h:tensorTT 2 T):wave (recover T)=T:=
  jet_injective (actual_Weyl_TT (recovered_Weyl h)).1 h.1 (recovered_jet h)
theorem actual_lowest_bijection:
    ∃F:{W:Curv//Weyl W}≃{T:Field//tensorTT 2 T},∀W,(F W).1=wave W.1:=by
  let E:{W:Curv//Weyl W}≃{T:Field//tensorTT 2 T}:=
    { toFun:=fun W=>⟨wave W.1,actual_Weyl_TT W.2⟩
      invFun:=fun T=>⟨recover T.1,recovered_Weyl T.2⟩
      left_inv:=fun W=>Subtype.ext (wave_injective
        (recovered_Weyl (actual_Weyl_TT W.2)) W.2 (wave_recovered (actual_Weyl_TT W.2)))
      right_inv:=fun T=>Subtype.ext (wave_recovered T.2) }
  exact ⟨E,fun _=>rfl⟩
end D4FluxActualTensorWeylConverse
#print axioms AdS4CFT3.D4FluxActualTensorWeylConverse.actual_lowest_bijection
