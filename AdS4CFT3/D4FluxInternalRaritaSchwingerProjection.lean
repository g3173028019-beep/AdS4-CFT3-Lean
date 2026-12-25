import AdS4CFT3.D4FluxFreundRubinSpinorMassOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Physical gamma-traceless internal Rarita-Schwinger polarization

There are two additional spin-1/2 towers beyond the ordinary spinor
Dirac block: internal vector-spinors in the 48 of Spin(7). The ordinary
Dirac operator on eight spin components is not their mass operator.
Construct the projector from the seven Euclidean tangent Clifford
matrices, exhibit the exact discarded eight spin components and show
the 4d first-order wave equation is the *oppositely* shifted RS₇
operator. Standard inputs: round-sphere transverse eigenvalues
±(p+7/2)/R for p≥1, and the 11d shift R Mχ=3/2−R D₃/₂, Tables
2–3, Nilsson–Padellaro–Pope (arXiv:1811.06228). Transversality
is a DIFFERENTIAL constraint on the section, not implied by the
algebraic fiber projection proved here. -/
noncomputable section
namespace AdS4CFT3.D4FluxInternalRaritaSchwingerProjection
open D4FluxFreundRubinSpinorMassOperators (signed angularValue)
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
abbrev Fiber (S:Type*):=Fin 7→S
abbrev Matrices (S:Type*) [AddCommGroup S] [Module ℂ S]:=Fin 7→S→ₗ[ℂ] S
def trace (G:Matrices S):Fiber S→ₗ[ℂ] S where
  toFun w:=∑i,G i (w i)
  map_add' x y:=by simp [Finset.sum_add_distrib]
  map_smul' a x:=by simp [Finset.smul_sum]
def section₇ (G:Matrices S):S→ₗ[ℂ] Fiber S where
  toFun s:=fun i=>(1/7:ℂ) • G i s
  map_add' x y:=by ext i;simp [smul_add]
  map_smul' a x:=by ext i;simp [smul_smul,mul_comm]
def Clifford (G:Matrices S):Prop:=∀i s,G i (G i s)=s
theorem split (G:Matrices S) (H:Clifford G) (u:S):trace G (section₇ G u)=u:=by
  change (∑i:Fin 7,G i ((1/7:ℂ) • G i u))=u
  have hi:∀i s,G i (G i s)=s:=H
  simp only [map_smul,hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul];norm_num
def projector (G:Matrices S):Fiber S→ₗ[ℂ] Fiber S:=
  LinearMap.id-(section₇ G).comp (trace G)
theorem action (G:Matrices S) (w:Fiber S):projector G w=w-section₇ G (trace G w):=rfl
theorem eliminates_trace (G:Matrices S) (H:Clifford G) (w:Fiber S):trace G (projector G w)=0:=by
  rw [action,map_sub,split G H,sub_self]
theorem fixed (G:Matrices S) (H:Clifford G) (w:Fiber S):projector G w=w ↔trace G w=0:=by
  constructor
  · intro e;rw [←e,eliminates_trace G H]
  · intro e;rw [action,e,map_zero,sub_zero]
theorem idempotent (G:Matrices S) (H:Clifford G) (w:Fiber S):
    projector G (projector G w)=projector G w:=(fixed G H _).mpr (eliminates_trace G H _)
theorem pure_trace (G:Matrices S) (H:Clifford G) (u:S):projector G (section₇ G u)=0:=by
  rw [action,split G H,sub_self]
theorem actual_rank [FiniteDimensional ℂ S] (G:Matrices S) (H:Clifford G) (s:Module.finrank ℂ S=8):
    Module.finrank ℂ (LinearMap.ker (trace G))=48:=by
  have r:LinearMap.range (trace G)=⊤:=LinearMap.range_eq_top.mpr (fun x=>⟨section₇ G x,split G H x⟩)
  have e:=(trace G).finrank_range_add_finrank_ker
  rw [r,finrank_top,s] at e
  have f:Module.finrank ℂ (Fiber S)=56:=by simp [Fiber,Module.finrank_pi_fintype,s]
  omega
def reduced (R:ℝ) (w Dw:Fiber S):Fiber S:=(1/2:ℂ) • ((3/2:ℂ) • w-(R:ℂ) • Dw)
def mass (p:ℕ) (b:Bool):ℚ:=if b then -((p:ℚ)+2)/2 else ((p:ℚ)+5)/2
theorem shifted (p:ℕ) (b:Bool):(3/2-signed p b)/2=mass p b:=by cases b <;>dsimp [mass,signed] <;>ring
theorem eigen_projection (G:Matrices S) (H:Clifford G) {R:ℝ} (hR:R≠0)
    (p:ℕ) (b:Bool) (w Dw:Fiber S) (T:trace G w=0) (D:Dw=angularValue p R b • w):
    projector G (reduced R w Dw)=(mass p b:ℂ) • w :=by
  have E:=D4FluxFreundRubinSpinorMassOperators.radius_times hR p b w Dw D
  have z:=congrArg (fun q:ℚ=>(q:ℂ)) (shifted p b)
  push_cast at z
  have f:(1/2:ℂ)*(3/2-(signed p b:ℂ))=(mass p b:ℂ):=by rw [←z];ring
  rw [reduced,E,←sub_smul,smul_smul,f,map_smul,(fixed G H w).mpr T]
theorem conformal (p:ℕ):
    D4FluxFreundRubinSpinorMassOperators.energy (mass p true)=((p:ℚ)+5)/2 ∧
    D4FluxFreundRubinSpinorMassOperators.energy (mass p false)=((p:ℚ)+8)/2:=by
  have A:0≤((p:ℚ)+2)/2:=by positivity
  have B:0≤((p:ℚ)+5)/2:=by positivity
  change 3/2+abs (-((p:ℚ)+2)/2)=_ ∧3/2+abs (((p:ℚ)+5)/2)=_
  rw [neg_div,abs_neg,abs_of_nonneg A,abs_of_nonneg B];constructor <;>ring
end AdS4CFT3.D4FluxInternalRaritaSchwingerProjection
#print axioms AdS4CFT3.D4FluxInternalRaritaSchwingerProjection.actual_rank
#print axioms AdS4CFT3.D4FluxInternalRaritaSchwingerProjection.eigen_projection
