import AdS4CFT3.ThermalHairPolarIngoingCoefficients
import AdS4CFT3.ThermalHairPolarIngoingWeights
import AdS4CFT3.ThermalHairPolarIngoingShortSlab

/-!
# A closed parent interval with the genuine finite-hair source matrix

Extend the actual exterior coefficients by their proven one-sided values,
not by arbitrary original function values at the horizon. The determinant
is separated from zero on a small parent interval and the optical speed
obeys |S|≤L(r−R). Restriction then yields a fixed point on a common
subinterval for every pair of physical source traces.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter
open scoped Topology

structure Mother (g γ R k d v p lam : ℝ) (D S φ τ : ℝ→ℝ) (z : ℂ) where
  right : ℝ
  width : R<right
  scalarLower : ℝ
  shiftLower : ℝ
  scalar : InverseData R right scalarLower (R^2*k) (Jost.phase z τ) (Jost.principal S)
    (scalarLoad S z) ((R:ℂ)^2*((k:ℂ)+2*z))
  gauge : InverseData R right shiftLower k (shiftWeight D S τ z) S (shiftLoad D S z) (2*((k:ℂ)+z))
  L : ℝ
  nonneg : 0≤L
  speed : Jost.Path R right
  speedBound : ∀ x,‖speed x‖≤L*(x.val-R)
  speedValue : ∀ x : Icc R right,R<x.val → speed x=(S x:ℂ)
  slow : Coefficients R right
  fast : Coefficients R right
  value : ∀ i j (x : Icc R right),R<x.val →
    slow i j x=slowRow γ lam z i j (actualPoint g D S φ x) ∧ fast i j x=fastRow γ lam z i j (actualPoint g D S φ x)
  tip : ∀ i j,slow i j ⟨R,⟨le_rfl,width.le⟩⟩=slowRow γ lam z i j (tipPoint g γ R k d v p) ∧
    fast i j ⟨R,⟨le_rfl,width.le⟩⟩=fastRow γ lam z i j (tipPoint g γ R k d v p)
  regular : ∀ x∈Ioc R right,chartDet γ lam D S φ z x≠0

theorem mother_exists {g γ R k d v p lam : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d) (vh : Tendsto φ (𝓝[>]R) (𝓝 v))
    (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (P : ∀ t,R<t → DifferentiableAt ℝ φ t) (PP : ∀ t,R<t → DifferentiableAt ℝ (deriv φ) t)
    (Z : ∀ t,R<t → 0<qOrbitSlope D S t) (lp : 0<lam) {z : ℂ} (hz : 0≤z.re) :
    Nonempty (Mother g γ R k d v p lam D S φ τ z) := by
  obtain ⟨a,ra,det⟩:=true_chart_nonsingular A G dp ph lp hz
  obtain ⟨c,rc,normal⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp
    (G.optical.normal.eventually (Iio_mem_nhds (lt_add_one k)))
  let b:=min a c
  have rb:R<b:=lt_min ra rc
  have non (x : ℝ) (e : x∈Ioc R b):=det x ⟨e.1,e.2.trans (min_le_left ..)⟩
  obtain ⟨l,one⟩:=optical_scalar_inverse G rb hz
  obtain ⟨j,two⟩:=optical_shift_inverse A G dp ph Z rb hz
  let T:=tipPoint g γ R k d v p
  let F:=actualPoint g D S φ
  let Q:=Jost.tipFill R T F
  have qc:ContinuousOn Q (Icc R b):=(Jost.tipFill_cont (actual_point_tip A G dp P vh ph)
    (actual_point_continuous A P PP)).mono Icc_subset_Ici_self
  have atX (x : ℝ) (e : R<x) : Q x=F x:=if_neg e.ne'
  have atR:Q R=T:=if_pos rfl
  have en (x : ℝ) (e : x∈Icc R b) :
      (Q x) 0≠0 ∧ determinant ((Q x) 0) ((Q x) 1) ((Q x) 2) ((Q x) 3) ((Q x) 4) γ lam z≠0:=by
    rcases e.1.eq_or_lt with h|h
    · subst x;rw [atR];exact ⟨Complex.ofReal_ne_zero.mpr A.radius.ne',determinant_tip A.radius dp G.optical.nonextreme lp p γ hz⟩
    · rw [atX x h];exact ⟨Complex.ofReal_ne_zero.mpr (A.radius.trans h).ne',non x ⟨h,e.2⟩⟩
  let speed:Jost.Path R b:=⟨fun x=>Q x 2,(continuous_apply 2).comp (continuousOn_iff_continuous_restrict.mp qc)⟩
  let slow:Coefficients R b:=fun i j=>⟨fun x=>slowRow γ lam z i j (Q x), continuousOn_iff_continuous_restrict.mp
    (show ContinuousOn (fun t=>slowRow γ lam z i j (Q t)) (Icc R b) from fun t e=>
      ((row_continuous (en t e).1 (en t e).2 i j).1).comp_continuousWithinAt (qc t e))⟩
  let fast:Coefficients R b:=fun i j=>⟨fun x=>fastRow γ lam z i j (Q x), continuousOn_iff_continuous_restrict.mp
    (show ContinuousOn (fun t=>fastRow γ lam z i j (Q t)) (Icc R b) from fun t e=>
      ((row_continuous (en t e).1 (en t e).2 i j).2).comp_continuousWithinAt (qc t e))⟩
  refine ⟨⟨b,rb,l,j,one,two,k+1,by linarith [G.optical.nonextreme],speed,?_,
    fun x h=>by change Q x 2=_;rw [atX x h];rfl,slow,fast,?_,?_,non⟩⟩
  · intro x
    change ‖Q x 2‖≤_
    rcases x.property.1.eq_or_lt with h|h
    · rw [←h,atR];simp [T,tipPoint,packPoint]
    · rw [atX x h]
      change ‖(S x:ℂ)‖≤_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (A.speed x h)]
      have bound:S x/(x.val-R)<k+1:=normal ⟨h,x.2.2.trans (min_le_right ..)⟩
      exact ((div_lt_iff₀ (sub_pos.mpr h)).mp bound).le
  · intro i j x h
    change slowRow _ _ _ _ _ (Q x)=_ ∧ fastRow _ _ _ _ _ (Q x)=_
    rw [atX x h];exact ⟨rfl,rfl⟩
  · intro i j;change slowRow _ _ _ _ _ (Q R)=_ ∧ fastRow _ _ _ _ _ (Q R)=_
    rw [atR];exact ⟨rfl,rfl⟩

#print axioms mother_exists
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
