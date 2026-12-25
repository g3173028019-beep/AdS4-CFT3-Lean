import AdS4CFT3.D4FluxFourColorBPSConstraint

/-! # Closed propagation system for the actual supersymmetry constraint

Differentiating Cᵢⱼ=x Vᵢⱼ−Wᵢⱼ+Uᵢⱼ along all twelve BPS and Gauss
radial equations causes all source terms independent of C to cancel.
Specifically C' is the difference of two neighboring population times
constraint products, divided by the sphere weight 1−x². A version for
f C holds when a tile vanishes; it does not impose an extraneous BPS
condition on an unoccupied entry. This is a dynamical compatibility
identity, not merely equality of the diagonal trace constraints. -/
noncomputable section
namespace AdS4CFT3.D4FluxFourColorRadialPropagation
open Set
open D4FluxFourColorAxialCurrents (C Tile)
open D4FluxFourColorGaussOccupations (Profile MatrixProfile spatial temporal current)
open D4FluxFourColorBPSConstraint (other imbalance energy residual constrain)
open D4FluxNonuniformMonopoleBPS (I w pos)
def V (f:MatrixProfile) (i j:C) (x:ℝ):ℝ:=imbalance (fun a b=>f a b x) i j
def rate (g G:Profile) (ω:Tile ℝ) (f:MatrixProfile) (i j:C) (x:ℝ):ℝ:=
  2*(-x*energy g G ω i j x+V f i j x)/w x
structure Evolution (g G h H:Profile) (ω m:Tile ℝ) (f:MatrixProfile) (S:Set ℝ):Prop where
  scalar:∀i j x,x∈S→HasDerivAt (f i j) (f i j x*rate g G ω f i j x) x
  hL:∀i x,x∈S→HasDerivAt (h i) (∑j:C,current (temporal g G ω) f i j x) x
  hR:∀j x,x∈S→HasDerivAt (H j) (∑i:C,current (temporal g G ω) f i j x) x
  gL:∀i x,x∈S→HasDerivAt (g i) ((∑j:C,current (spatial h H m) f i j x)/w x) x
  gR:∀j x,x∈S→HasDerivAt (G j) ((∑i:C,current (spatial h H m) f i j x)/w x) x
theorem cross (A:Tile ℝ) (i j:C):(∑k:C,A i k)-(∑l:C,A l j)=A i (other j)-A (other i) j := by
  fin_cases i <;>fin_cases j <;>simp [other,Fin.rev,Fin.sum_univ_two] <;>ring
theorem derivative_h {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile} {S:Set ℝ}
    (E:Evolution g G h H ω m f S) (i j:C) {x:ℝ} (hx:x∈S):
    HasDerivAt (spatial h H m i j)
      (current (temporal g G ω) f i (other j) x-current (temporal g G ω) f (other i) j x) x:=by
  apply (((E.hL i x hx).fun_sub (E.hR j x hx)).add_const (m i j)).congr_deriv
  exact cross (fun i j=>current (temporal g G ω) f i j x) _ _
theorem derivative_W {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile} {S:Set ℝ}
    (E:Evolution g G h H ω m f S) (i j:C) {x:ℝ} (hx:x∈S):
    HasDerivAt (energy g G ω i j)
      (-((current (spatial h H m) f i (other j) x-current (spatial h H m) f (other i) j x)/w x)) x:=by
  apply (((((E.gL i x hx).fun_sub (E.gR j x hx)).sub_const (ω i j)).add_const (1/2:ℝ)).neg).congr_deriv
  rw [←sub_div,cross (fun i j=>current (spatial h H m) f i j x)]
theorem derivative_V {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile} {S:Set ℝ}
    (E:Evolution g G h H ω m f S) (i j:C) {x:ℝ} (hx:x∈S):
    HasDerivAt (V f i j)
      (f i (other j) x*rate g G ω f i (other j) x-f (other i) j x*rate g G ω f (other i) j x) x:=
  (E.scalar i (other j) x hx).fun_sub (E.scalar (other i) j x hx)
def weighted (g G h H:Profile) (ω m:Tile ℝ) (f:MatrixProfile) (i j:C) (x:ℝ):ℝ:=
    f i j x*constrain g G h H ω m f i j x
theorem propagation {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile} {S:Set ℝ}
    (E:Evolution g G h H ω m f S) (i j:C) {x:ℝ} (hx:x∈S) (interior:x∈I):
    HasDerivAt (constrain g G h H ω m f i j)
      ((2/w x)*(weighted g G h H ω m f i (other j) x-weighted g G h H ω m f (other i) j x)) x:=by
  have D:=((((hasDerivAt_id' x).fun_mul (derivative_V E i j hx)).fun_sub (derivative_W E i j hx)).fun_add (derivative_h E i j hx))
  apply D.congr_deriv
  unfold weighted constrain D4FluxFourColorBPSConstraint.residual rate current V energy
  field_simp [(pos interior).ne'];unfold w imbalance;ring
theorem weighted_propagation {g G h H:Profile} {ω m:Tile ℝ} {f:MatrixProfile} {S:Set ℝ}
    (E:Evolution g G h H ω m f S) (i j:C) {x:ℝ} (hx:x∈S) (interior:x∈I):
    let Q:=weighted g G h H ω m f
    HasDerivAt (Q i j)
      (rate g G ω f i j x*Q i j x+(2*f i j x/w x)*(Q i (other j) x-Q (other i) j x)) x:=by
  dsimp only
  apply ((E.scalar i j x hx).fun_mul (propagation E i j hx interior)).congr_deriv
  unfold weighted;ring
end AdS4CFT3.D4FluxFourColorRadialPropagation
#print axioms AdS4CFT3.D4FluxFourColorRadialPropagation.weighted_propagation
