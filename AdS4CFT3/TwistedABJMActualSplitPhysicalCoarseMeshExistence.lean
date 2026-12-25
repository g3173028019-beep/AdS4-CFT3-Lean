import AdS4CFT3.TwistedABJMActualSplitPhysicalCoarseRecovery
import Mathlib.Data.Fin.Tuple.Sort
/-! # Genuine ordered trial-lattice realization for finite macroscopic cells

Given positive integer cell counts summing to the full rank,
choose equal-spaced physical radial points filling each cell
with a fixed positive normalized guard gap. The actual color
labels are ordered by a genuine finite sorting permutation,
not assumed to agree with a continuum index. The resulting
exact equivalence, mesh, near-center and guard conditions
are precisely those required by the uniform-in-marks recovery
bound. No assumption on the original physical roots is made.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset

theorem actual_split_physical_coarse_mesh_exists{N M:ℕ}(hN:0<N)
    (m:Fin M→ℕ)(hm:∀c,0<m c)(Sum:(∑c:Fin M,m c)=N)
    (l w γ:ℝ)(w0:0<w)(γ0:0<γ)(γ1:γ<1):
    ∃e:(Σc:Fin M,Fin (m c))≃Fin N,∃x:ActualPairedRealPoint N,
      Monotone x∧
      (∀c i,x (e ⟨c,i⟩)=Real.sqrt (N:ℝ)*(l+(c.val:ℝ)*w)+
        (Real.sqrt (N:ℝ)*((1-γ)*w)/(m c:ℝ))*(i.val:ℝ))∧
      (∀c q:Fin M,c≠q→∀i j,Real.sqrt (N:ℝ)*(γ*w)≤|x (e ⟨c,i⟩)-x (e ⟨q,j⟩)|)∧
      (∀c i,|x (e ⟨c,i⟩)-Real.sqrt (N:ℝ)*(l+(c.val:ℝ)*w)|≤Real.sqrt (N:ℝ)*w):=by
  let e0:(Σc:Fin M,Fin (m c))≃Fin N:=finSigmaFinEquiv.trans (finCongr Sum)
  let raw (p:Σc:Fin M,Fin (m c)):ℝ:=Real.sqrt (N:ℝ)*(l+(p.1.val:ℝ)*w)+
    (Real.sqrt (N:ℝ)*((1-γ)*w)/(m p.1:ℝ))*(p.2.val:ℝ)
  let f:Fin N→ℝ:=raw∘e0.symm
  let σ:=Tuple.sort f
  let x:=f∘σ
  let e:=e0.trans σ.symm
  have E(c:Fin M)(i:Fin (m c)):x (e ⟨c,i⟩)=raw ⟨c,i⟩:=by
    simp [x,f,σ,e,Function.comp_def]
  have s0:0<Real.sqrt (N:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hlen:0<(1-γ)*w:=mul_pos (sub_pos.mpr γ1) w0
  have U(c:Fin M)(i:Fin (m c)):
      0≤(Real.sqrt (N:ℝ)*((1-γ)*w)/(m c:ℝ))*(i.val:ℝ)∧
      (Real.sqrt (N:ℝ)*((1-γ)*w)/(m c:ℝ))*(i.val:ℝ)≤Real.sqrt (N:ℝ)*((1-γ)*w):=by
    have m0:0<(m c:ℝ):=by exact_mod_cast hm c
    constructor
    · positivity
    · calc
        _≤(Real.sqrt (N:ℝ)*((1-γ)*w)/(m c:ℝ))*(m c:ℝ):=
          mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) (by positivity)
        _=_:=by field_simp [m0.ne']
  refine ⟨e,x,Tuple.monotone_sort f,fun c i=>E c i,?_,?_⟩
  · intro c q H i j
    rw [E,E]
    dsimp only [raw]
    rcases lt_or_gt_of_ne H with L|L
    · have L':(c.val:ℝ)+1≤(q.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt L
      rw [abs_of_nonpos (by nlinarith [mul_nonneg s0.le (mul_nonneg γ0.le w0.le),mul_nonneg (sub_nonneg.mpr L') (mul_nonneg s0.le w0.le), (U c i).2,(U q j).1])]
      nlinarith [mul_nonneg (sub_nonneg.mpr L') (mul_nonneg s0.le w0.le),(U c i).2,(U q j).1]
    · have L':(q.val:ℝ)+1≤(c.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt L
      rw [abs_of_nonneg (by nlinarith [mul_nonneg s0.le (mul_nonneg γ0.le w0.le),mul_nonneg (sub_nonneg.mpr L') (mul_nonneg s0.le w0.le), (U c i).1,(U q j).2])]
      nlinarith [mul_nonneg (sub_nonneg.mpr L') (mul_nonneg s0.le w0.le),(U c i).1,(U q j).2]
  · intro c i
    rw [E]
    dsimp only [raw]
    rw [add_sub_cancel_left,abs_of_nonneg (U c i).1]
    exact (U c i).2.trans (mul_le_mul_of_nonneg_left (by nlinarith) s0.le)

#print axioms actual_split_physical_coarse_mesh_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
