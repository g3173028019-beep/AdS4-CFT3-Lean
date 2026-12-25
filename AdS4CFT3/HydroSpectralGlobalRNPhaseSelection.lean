import AdS4CFT3.HydroSpectralGlobalRNMovingTime

/-!
# Acoustic-phase selection at exactly fixed dissipative time

The phase parameter is not a formal free variable of the asymptotic
envelope. At a prescribed positive dissipative time τ, actual momenta
tending to zero can be chosen so that cqt differs from any prescribed
phase by an integer number of sound periods.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem realize_damped_phase {a ν c τ θ : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (cp : 0<c) (cs : c^2=1/2)
    (tp : 0<τ) (θp : 0≤θ) (u v : Source) :
    ∃q t : ℕ → ℝ, (∀n,0<q n ∧ 0<t n ∧ (q n)^2*t n=τ ∧ Real.cos (c*q n*t n)=Real.cos θ) ∧
      Tendsto q atTop (𝓝 0) ∧
      Tendsto (fun n=>kernelTime ha ν u v (q n) (t n)) atTop
        (𝓝 (Real.pi*(centralVertex a u v/RN.diffWidth a)*Real.exp (-(RN.diffWidth a)*τ)+
          2*Real.pi*acousticResidue a ν u v*Real.exp (-(RN.soundWidth a)*τ)*Real.cos θ)) := by
  let m:=fun n:ℕ=>θ+((n:ℝ)+1)*(2*Real.pi)
  let q:=fun n:ℕ=>c*τ/m n
  let t:=fun n:ℕ=>τ/(q n)^2
  have mp:∀n,0<m n := by intro n; unfold m; positivity
  have qp:∀n,0<q n := fun n=>div_pos (mul_pos cp tp) (mp n)
  have T:∀n,0<t n := fun n=>div_pos tp (sq_pos_of_pos (qp n))
  have z:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have mz:Tendsto m atTop atTop := tendsto_atTop_add_const_left _ _ (z.atTop_mul_const (mul_pos (by norm_num) Real.pi_pos))
  have qz:Tendsto q atTop (𝓝 0) := tendsto_const_nhds.div_atTop mz
  have amp (n:ℕ) : (q n)^2*t n=τ := by unfold t; field_simp [(qp n).ne']
  have freq (n:ℕ) : c*q n*t n=m n := by
    unfold t q; field_simp [cp.ne',tp.ne',(mp n).ne']
  have osc (n:ℕ) : Real.cos (c*q n*t n)=Real.cos θ := by
    rw [freq]; simpa only [Nat.cast_add,Nat.cast_one,m] using Real.cos_add_nat_mul_two_pi θ (n+1)
  refine ⟨q,t,fun n=>⟨qp n,T n,amp n,osc n⟩,qz,coherent_clock ap ha vn cp cs u v qp qz ?_ ?_⟩
  · apply tendsto_const_nhds.congr; intro n; rw [abs_of_pos (T n),amp]
  · exact tendsto_const_nhds.congr (fun n=>(osc n).symm)


def phaseValue (a ν τ : ℝ) (u v : Source) (L : ℝ) :=
  Real.pi*(centralVertex a u v/RN.diffWidth a)*Real.exp (-(RN.diffWidth a)*τ)+
    2*Real.pi*acousticResidue a ν u v*Real.exp (-(RN.soundWidth a)*τ)*L

/-- The complete set of cluster values at positive scaled time is
the closed affine image of the interval of acoustic phases. -/
theorem diffusive_cluster_set {a ν c τ Y : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (cp : 0<c) (cs : c^2=1/2) (tp : 0<τ) (u v : Source) :
    (∃q t : ℕ → ℝ, (∀n,0<q n) ∧ Tendsto q atTop (𝓝 0) ∧
      Tendsto (fun n=>(q n)^2*|t n|) atTop (𝓝 τ) ∧
      Tendsto (fun n=>kernelTime ha ν u v (q n) (t n)) atTop (𝓝 Y)) ↔
    ∃L∈Icc (-1:ℝ) 1,Y=phaseValue a ν τ u v L := by
  constructor
  · rintro ⟨q,t,qp,qz,d,lim⟩
    have b:∀n,Real.cos (c*q n*t n)∈Icc (-1:ℝ) 1 :=
      fun n=>⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    obtain ⟨L,p,φ,g,osc⟩:=isCompact_Icc.tendsto_subseq b
    refine ⟨L,p,tendsto_nhds_unique (lim.comp g.tendsto_atTop) ?_⟩
    exact coherent_clock (q:=q ∘ φ) (t:=t ∘ φ) ap ha vn cp cs u v (fun n=>qp (φ n))
      (qz.comp g.tendsto_atTop) (d.comp g.tendsto_atTop) osc
  · rintro ⟨L,p,rfl⟩
    obtain ⟨q,t,z,qz,lim⟩:=realize_damped_phase ap ha vn cp cs tp (Real.arccos_nonneg L) u v
    refine ⟨q,t,fun n=>(z n).1,qz,?_,?_⟩
    · apply tendsto_const_nhds.congr; intro n; rw [abs_of_pos (z n).2.1,(z n).2.2.1]
    · simpa only [Real.cos_arccos p.1 p.2,phaseValue] using lim

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
