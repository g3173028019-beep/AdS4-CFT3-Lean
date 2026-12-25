import AdS4CFT3.HydroElectricRNDyonicPolarSourceRotation
/-!
# All four bulk Maxwell and Faraday equations under finite-k duality

For exp(νv+p x) the unknown radial amplitudes are full two-forms. In
particular neither F_xy nor a longitudinal constraint is dropped.
The second six-vector is the densitized upper form √−g F^{ab};
its radial derivative already contains the determinant and inverse
metric derivatives. No division by frequency or momentum is used.
-/
noncomputable section
set_option maxHeartbeats 280000
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
namespace BulkEM

/-- Binary derivative of a stored radial field: all six component
derivatives are ordinary derivatives, not independent Taylor labels. -/
def radialJet (f:ℝ→Biv) (v:Biv) (r:ℝ):Prop:=
  HasDerivAt (fun x=>(f x).vr) v.vr r ∧ HasDerivAt (fun x=>(f x).vx) v.vx r ∧
  HasDerivAt (fun x=>(f x).vy) v.vy r ∧ HasDerivAt (fun x=>(f x).rx) v.rx r ∧
  HasDerivAt (fun x=>(f x).ry) v.ry r ∧ HasDerivAt (fun x=>(f x).xy) v.xy r
def hodge (u:Biv):Biv:=⟨u.xy,-u.ry,u.rx,u.vy,-u.vx,u.vr⟩
def oppositeHodge (l:Biv):Biv:=⟨-l.xy,l.ry,-l.rx,-l.vy,l.vx,-l.vr⟩

theorem hodge_jet {f:ℝ→Biv} {v:Biv} {r:ℝ} (H:radialJet f v r):
    radialJet (fun t=>hodge (f t)) (hodge v) r ∧ radialJet (fun t=>oppositeHodge (f t)) (oppositeHodge v) r:=by
  obtain ⟨a,b,c,d,e,g⟩:=H
  exact ⟨⟨g,e.neg,d,c,b.neg,a⟩,⟨g.neg,e,d.neg,c.neg,b,a.neg⟩⟩

theorem superpose {f g:ℝ→Biv} {v w:Biv} {r:ℝ} (F:radialJet f v r) (G:radialJet g w r) (c s:ℂ):
    radialJet (fun x=>bivAdd c s (f x) (g x)) (bivAdd c s v w) r:=by
  obtain ⟨a,b,d,e,h,i⟩:=F;obtain ⟨A,B,D,E,H,I⟩:=G
  exact ⟨(a.const_mul c).fun_add (A.const_mul s),(b.const_mul c).fun_add (B.const_mul s),
    (d.const_mul c).fun_add (D.const_mul s),(e.const_mul c).fun_add (E.const_mul s),
    (h.const_mul c).fun_add (H.const_mul s),(i.const_mul c).fun_add (I.const_mul s)⟩

def faraday (ν p:ℂ) (f df:Biv) (i:Fin 4):ℂ:=
  if i=0 then ν*f.rx-df.vx+p*f.vr else if i=1 then ν*f.ry-df.vy else
  if i=2 then ν*f.xy-p*f.vy else df.xy-p*f.ry
def divMax (ν p:ℂ) (u du:Biv) (i:Fin 4):ℂ:=
  if i=0 then -du.vr-p*u.vx else if i=1 then ν*u.vr-p*u.rx else
  if i=2 then ν*u.vx+du.rx else ν*u.vy+du.ry+p*u.xy
/-- Components (vrx,vry,vxy,rxy) of d⋆F in terms of the Maxwell
divergence components (v,r,x,y). -/
def orient (v:Fin 4→ℂ) (i:Fin 4):ℂ:=
  if i=0 then v 3 else if i=1 then -v 2 else if i=2 then v 1 else -v 0

theorem divergence_is_dual_bianchi (ν p:ℂ) (u du:Biv):
    faraday ν p (hodge u) (hodge du)=orient (divMax ν p u du):=by
  funext i;fin_cases i <;>simp [faraday,hodge,orient,divMax] <;>ring

theorem orient_injective (u:Fin 4→ℂ):(∀i,orient u i=0) ↔ ∀i,u i=0:=by
  constructor
  · intro z i;fin_cases i
    · simpa [orient] using z 3
    · simpa [orient] using z 2
    · simpa [orient] using z 1
    · simpa [orient] using z 0
  · intro z i;fin_cases i <;>simp [orient,z]

def rotLower (c s:ℂ) (f u:Biv):Biv:=bivAdd c (-s) f (hodge u)
def rotUpper (c s:ℂ) (f u:Biv):Biv:=bivAdd c (-s) u (oppositeHodge f)
def onShell (ν p:ℂ) (f u df du:Biv):Prop:=
  (∀i,faraday ν p f df i=0) ∧ ∀i,divMax ν p u du i=0

theorem mixed_residuals (ν p c s:ℂ) (f u df du:Biv) (i:Fin 4):
    faraday ν p (rotLower c s f u) (rotLower c s df du) i=
      c*faraday ν p f df i-s*orient (divMax ν p u du) i ∧
    orient (divMax ν p (rotUpper c s f u) (rotUpper c s df du)) i=
      c*orient (divMax ν p u du) i+s*faraday ν p f df i:=by
  fin_cases i <;>simp [faraday,divMax,orient,rotLower,rotUpper,bivAdd,hodge,oppositeHodge] <;>constructor <;>ring

theorem transformed_shell (ν p c s:ℂ) (unit:c^2+s^2=1) (f u df du:Biv):
    onShell ν p (rotLower c s f u) (rotUpper c s f u) (rotLower c s df du) (rotUpper c s df du) ↔
      onShell ν p f u df du:=by
  constructor
  · rintro ⟨F,M⟩;have D:=(orient_injective _).mpr M
    have base (i:Fin 4):faraday ν p f df i=0 ∧ orient (divMax ν p u du) i=0:=by
      have x:=F i;have y:=D i;rw [(mixed_residuals ..).1] at x;rw [(mixed_residuals ..).2] at y
      constructor
      · linear_combination (norm:=ring) c*x+s*y-faraday ν p f df i*unit
      · linear_combination (norm:=ring) c*y-s*x-orient (divMax ν p u du) i*unit
    exact ⟨fun i=>(base i).1,(orient_injective _).mp (fun i=>(base i).2)⟩
  · rintro ⟨F,M⟩;have D:=(orient_injective _).mpr M
    constructor
    · intro i;rw [(mixed_residuals ..).1,F,D];ring
    · apply (orient_injective _).mp;intro i;rw [(mixed_residuals ..).2,F,D];ring

theorem actual_rotated_jets {f u:ℝ→Biv} {df du:Biv} {r:ℝ}
    (F:radialJet f df r) (U:radialJet u du r) (c s:ℂ):
    radialJet (fun y=>rotLower c s (f y) (u y)) (rotLower c s df du) r ∧
    radialJet (fun y=>rotUpper c s (f y) (u y)) (rotUpper c s df du) r:=
  ⟨superpose F (hodge_jet U).1 c (-s),superpose U (hodge_jet F).2 c (-s)⟩

end BulkEM
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality
