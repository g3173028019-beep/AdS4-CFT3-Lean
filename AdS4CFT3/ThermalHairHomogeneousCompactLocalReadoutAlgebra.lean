import AdS4CFT3.ThermalHairHomogeneousCompactLocalRealReadout
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Local compact Banach algebra for genuine nonlinear physical coefficients

Each readout is represented in the same global compact
profile Banach space, but only on a nonsingular neighborhood
of the radius. Multiplication, addition, scalar functions
of the parameter, radial coefficients and the pointwise
exponential preserve first parameter differentiability.
These operations supply the nonlinear compact
Einstein--KG mass/lapse/momentum constructions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

namespace CompactLocalRealReadout
variable {t u:ℝ} {F G:ℝ→ℝ→ℝ}

theorem combine (A:CompactLocalRealReadout t u F) (B:CompactLocalRealReadout t u G)
    (op:ℝ→ℝ→ℝ) (OP:RealCompactProfile→RealCompactProfile→RealCompactProfile)
    (D:∀{q v:ℝ→RealCompactProfile},DifferentiableAt ℝ q t→DifferentiableAt ℝ v t→
      DifferentiableAt ℝ (fun s=>OP (q s) (v s)) t)
    (E:∀q v x,OP q v x=op (q x) (v x)):
    CompactLocalRealReadout t u (fun s x=>op (F s x) (G s x)):=by
  obtain ⟨a,b,ap,bp,U,Q,QD,Qeq⟩:=A.rep
  obtain ⟨c,d,cp,dp,V,S,SD,Seq⟩:=B.rep
  let l:=max a c
  let h:=min b d
  have X:u∈Ioo l h:=⟨max_lt U.1 V.1,lt_min U.2 V.2⟩
  refine ⟨⟨l,h,ap.trans (le_max_left _ _),(min_le_left _ _).trans bp,X,
    fun s=>OP (Q s) (S s),D QD SD,?_⟩⟩
  filter_upwards [Qeq,Seq] with s H J x hx
  have p:x∈Ioo a b:=⟨(le_max_left a c).trans_lt hx.1,hx.2.trans_le (min_le_left b d)⟩
  have q:x∈Ioo c d:=⟨(le_max_right a c).trans_lt hx.1,hx.2.trans_le (min_le_right b d)⟩
  rw [H x p,J x q,E]

theorem add (A:CompactLocalRealReadout t u F) (B:CompactLocalRealReadout t u G):
    CompactLocalRealReadout t u (fun s x=>F s x+G s x):=
  A.combine B (·+·) (·+·) (fun D E=>D.add E) (fun _ _ _=>rfl)

theorem sub (A:CompactLocalRealReadout t u F) (B:CompactLocalRealReadout t u G):
    CompactLocalRealReadout t u (fun s x=>F s x-G s x):=
  A.combine B (·-·) (·-·) (fun D E=>D.sub E) (fun _ _ _=>rfl)

theorem mul (A:CompactLocalRealReadout t u F) (B:CompactLocalRealReadout t u G):
    CompactLocalRealReadout t u (fun s x=>F s x*G s x):=
  A.combine B (·*·) (·*·) (fun D E=>D.mul E) (fun _ _ _=>rfl)

theorem unary (A:CompactLocalRealReadout t u F)
    (op:ℝ→ℝ) (OP:RealCompactProfile→RealCompactProfile)
    (D:∀{q:ℝ→RealCompactProfile},DifferentiableAt ℝ q t→
      DifferentiableAt ℝ (fun s=>OP (q s)) t)
    (E:∀q x,OP q x=op (q x)):
    CompactLocalRealReadout t u (fun s x=>op (F s x)):=by
  obtain ⟨a,b,ap,bp,U,Q,QD,Qeq⟩:=A.rep
  refine ⟨⟨a,b,ap,bp,U,fun s=>OP (Q s),D QD,?_⟩⟩
  filter_upwards [Qeq] with s H x hx
  rw [H x hx,E]

theorem neg (A:CompactLocalRealReadout t u F):
    CompactLocalRealReadout t u (fun s x=> -F s x):=
  A.unary Neg.neg Neg.neg (fun D=>D.neg) (fun _ _=>rfl)

theorem pow (A:CompactLocalRealReadout t u F) (n:ℕ):
    CompactLocalRealReadout t u (fun s x=>F s x^n):=
  A.unary (fun x=>x^n) (fun q=>q^n) (fun D=>D.pow n) (fun q x=>by simp)

theorem exp (A:CompactLocalRealReadout t u F):
    CompactLocalRealReadout t u (fun s x=>Real.exp (F s x)):=by
  apply A.unary Real.exp NormedSpace.exp
  · intro q D
    exact (hasFDerivAt_exp (𝕂:=ℝ) (x:=q t)).differentiableAt.comp t D
  · intro q x
    let E:=ContinuousMap.evalAlgHom ℝ ℝ x
    have C:Continuous E:=(ContinuousMap.evalCLM ℝ x:RealCompactProfile→L[ℝ]ℝ).continuous
    have H:=NormedSpace.map_exp E C q
    change NormedSpace.exp q x=NormedSpace.exp (q x) at H
    rw [←Real.exp_eq_exp_ℝ] at H
    exact H

theorem congr (A:CompactLocalRealReadout t u F)
    (E:∀ᶠ s in 𝓝 t,∀x∈Ioo (0:ℝ) 1,G s x=F s x):
    CompactLocalRealReadout t u G:=by
  obtain ⟨a,b,ap,bp,U,Q,QD,Qeq⟩:=A.rep
  refine ⟨⟨a,b,ap,bp,U,Q,QD,?_⟩⟩
  filter_upwards [E,Qeq] with s H J x hx
  exact (H x ⟨ap.trans_lt hx.1,hx.2.trans_le bp⟩).trans (J x hx)

theorem parameter (U:u∈Ioo (0:ℝ) 1) {c:ℝ→ℝ} (D:DifferentiableAt ℝ c t):
    CompactLocalRealReadout t u (fun s _=>c s):=by
  refine ⟨⟨0,1,le_rfl,le_rfl,U,fun s=>c s • (1:RealCompactProfile),
    D.smul (differentiableAt_const _),?_⟩⟩
  filter_upwards with s x hx
  change c s=c s*1
  ring

theorem const (U:u∈Ioo (0:ℝ) 1) (c:ℝ):
    CompactLocalRealReadout t u (fun _ _=>c):=
  parameter U (differentiableAt_const c)

end CompactLocalRealReadout

#print axioms CompactLocalRealReadout.combine
#print axioms CompactLocalRealReadout.exp
end AdS4CFT3.Scalar.Thermal.Homogeneous
