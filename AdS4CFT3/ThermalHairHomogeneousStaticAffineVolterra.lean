import AdS4CFT3.ThermalHairJostSlabSolution

/-!
# Affine nonextremal Volterra seed: genuine thermal charge forcing

The already verified Jost kernel controls arbitrary continuous
affine drive, not merely a constant horizon seed. Translate
its exponentially conjugated contraction by the encoded
affine source path. This changes no Lipschitz constant.
The resulting finite-slab solution and uniqueness will be
used for the genuine independent static metric charge, rather
than replacing it by the homogeneous dynamic z=0 solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Jost
open scoped Topology Interval NNReal

variable {R b c M:ℝ} {w V:ℝ→ℂ} {p:ℝ→ℝ}

def affineVolterraStep (A:Jost.Patch R b c M w V p)
    (g:ℝ→ℂ) (G:Continuous g) (L:ℝ) (f:Jost.Path R b):Jost.Path R b:=
  Jost.step A 0 L f+Jost.encode R b L g G

theorem affineVolterraStep_apply (A:Jost.Patch R b c M w V p)
    (g:ℝ→ℂ) (G:Continuous g) (L:ℝ) (f:Jost.Path R b) (x:Icc R b):
    affineVolterraStep A g G L f x=
      (g x+Jost.integral R b w V p (Jost.amplify A.width.le L f) x)/(Jost.weight L R x:ℂ):=by
  change (0+Jost.integral R b w V p (Jost.amplify A.width.le L f) x)/(Jost.weight L R x:ℂ)+
    g x/(Jost.weight L R x:ℂ)=_
  ring

theorem affineVolterraStep_contracting (A:Jost.Patch R b c M w V p)
    (g:ℝ→ℂ) (G:Continuous g):
    ContractingWith (1/2:ℝ≥0) (affineVolterraStep A g G (Jost.damping M c)):=by
  have C:=Jost.contracting A 0
  refine ⟨C.1,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
  unfold affineVolterraStep
  rw [dist_eq_norm,add_sub_add_right_eq_sub,←dist_eq_norm]
  exact C.2.dist_le_mul x y

structure AffineVolterraSolves (R b:ℝ) (w V:ℝ→ℂ) (p:ℝ→ℝ)
    (g h:ℝ→ℂ):Prop where
  continuous : Continuous h
  equation : ∀r∈Icc R b,h r=g r+Jost.integral R b w V p h r

theorem affineVolterra_exists_slab (A:Jost.Patch R b c M w V p)
    (g:ℝ→ℂ) (G:Continuous g):
    ∃h,AffineVolterraSolves R b w V p g h:=by
  let L:=Jost.damping M c
  let T:=affineVolterraStep A g G L
  have C:=affineVolterraStep_contracting A g G
  let f:Jost.Path R b:=C.fixedPoint T
  have fix:T f=f:=C.fixedPoint_isFixedPt
  let h:=Jost.amplify A.width.le L f
  refine ⟨h,Jost.amplify_cont ..,?_⟩
  intro r hr
  have E:=congrArg (fun v:Jost.Path R b=>v ⟨r,hr⟩) fix
  change affineVolterraStep A g G L f ⟨r,hr⟩=f ⟨r,hr⟩ at E
  rw [affineVolterraStep_apply] at E
  change (Jost.weight L R r:ℂ)*f (projIcc R b A.width.le r)=_
  rw [projIcc_of_mem A.width.le hr,←E]
  field_simp [Complex.ofReal_ne_zero.mpr (Jost.weight_pos L R r).ne'] <;> rfl

theorem affineVolterra_encode_fixed (A:Jost.Patch R b c M w V p)
    {g h:ℝ→ℂ} (G:Continuous g) (H:AffineVolterraSolves R b w V p g h) (L:ℝ):
    affineVolterraStep A g G L (Jost.encode R b L h H.continuous)=Jost.encode R b L h H.continuous:=by
  ext x
  rw [affineVolterraStep_apply]
  have E:=Jost.integral_local (w:=w) (V:=V) (p:=p)
    ((Jost.amplify_encode H.continuous A.width.le L).mono Ioc_subset_Icc_self)
  rw [E,←H.equation x x.property]
  rfl

theorem affineVolterra_unique_on_slab (A:Jost.Patch R b c M w V p)
    {g f h:ℝ→ℂ} (G:Continuous g)
    (F:AffineVolterraSolves R b w V p g f) (H:AffineVolterraSolves R b w V p g h):
    EqOn f h (Icc R b):=by
  let L:=Jost.damping M c
  have E:=(affineVolterraStep_contracting A g G).fixedPoint_unique'
    (affineVolterra_encode_fixed A G F L) (affineVolterra_encode_fixed A G H L)
  intro x hx
  have j:=congrArg (fun v:Jost.Path R b=>v ⟨x,hx⟩) E
  change f x/(Jost.weight L R x:ℂ)=h x/(Jost.weight L R x:ℂ) at j
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (Jost.weight_pos L R x).ne')).mp j

#print axioms affineVolterra_exists_slab
#print axioms affineVolterra_unique_on_slab
end AdS4CFT3.Scalar.Thermal.Homogeneous
