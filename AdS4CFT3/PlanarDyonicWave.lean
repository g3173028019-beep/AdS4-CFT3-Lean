import AdS4CFT3.PlanarDyonicVariation
/-! # The rotated tensor comes from on-shell, time-dependent perturbations
Linear field equations are verified with all four local coordinate divergence
components, for arbitrary incident polarization. Electric and magnetic parts
are both genuine Hodge-related first variations of the same EF metric. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex Filter Set
structure Profiles where
  E:ℝ→ℂ
  U:ℝ→ℂ
  J:ℝ→ℂ
def waves(χ:ℝ→ℂ)(k:Profiles)(x y:ℂ):Field:=fun p=>
  ⟨blk χ (fun u=> -x*k.E u) (fun u=> -y*k.E u) (fun u=> -y*k.U u) (fun u=>x*k.U u) p,
   blk χ (fun u=> -x*k.U u) (fun u=> -y*k.U u) (fun u=> -y*k.J u) (fun u=>x*k.J u) p⟩
lemma star_wave(χ:ℝ→ℂ)(k:Profiles)(x y:ℂ)(p:X):swap (waves χ k x y p).F=
    blk χ (fun u=> -y*k.U u) (fun u=>x*k.U u) (fun u=> -x*k.E u) (fun u=> -y*k.E u) p:=rfl
theorem wave_fields {χ:ℝ→ℂ}{v:ℂ}{k:Profiles}{p:X}
    (time:HasDerivAt χ (v*χ (p 0)) (p 0))(hE:HasDerivAt k.E (-v*k.U (p 1)) (p 1))(hJ:HasDerivAt k.J (v*k.U (p 1)) (p 1))(x y:ℂ):
    Smooth (waves χ k x y) p ∧ (∀i,Max (waves χ k x y) p i=0) ∧ (∀i,Bianchi (waves χ k x y) p i=0):=by
  have j:=blockDiff χ (fun u=> -x*k.U u) (fun u=> -y*k.U u) (fun u=> -y*k.J u) (fun u=>x*k.J u) (p:=p) time.differentiableAt (hJ.const_mul (-y)).differentiableAt (hJ.const_mul x).differentiableAt
  have b:=blockDiff χ (fun u=> -y*k.U u) (fun u=>x*k.U u) (fun u=> -x*k.E u) (fun u=> -y*k.E u) (p:=p) time.differentiableAt (hE.const_mul (-x)).differentiableAt (hE.const_mul (-y)).differentiableAt
  refine ⟨⟨j,b⟩,?_,?_⟩
  · intro i
    change divT (blk χ (fun u=> -x*k.U u) (fun u=> -y*k.U u) (fun u=> -y*k.J u) (fun u=>x*k.J u)) p i=0
    rw [blockDiv χ (fun u=> -x*k.U u) (fun u=> -y*k.U u) (fun u=> -y*k.J u) (fun u=>x*k.J u) (p:=p) time (hJ.const_mul (-y)) (hJ.const_mul x) i]
    split_ifs <;> ring
  · intro i
    change divT (blk χ (fun u=> -y*k.U u) (fun u=>x*k.U u) (fun u=> -x*k.E u) (fun u=> -y*k.E u)) p i=0
    rw [blockDiv χ (fun u=> -y*k.U u) (fun u=>x*k.U u) (fun u=> -x*k.E u) (fun u=> -y*k.E u) (p:=p) time (hE.const_mul (-x)) (hE.const_mul (-y)) i]
    split_ifs <;> ring
def data{a:ℝ}(ha:0≤a)(ht:a<3)(μ ω:ℝ):Profiles:=
  ⟨fun u=>I*ω*DC.psi ha ht ω u,deriv (DC.psi ha ht ω),DC.density ha ht μ ω⟩
lemma dataD {a ω μ u:ℝ}(ha:0≤a)(ht:a<3)(mass:μ^2=4*a)(hw:abs ω<DC.radius a)(nw:ω≠0)(hu:u∈Ioo (0:ℝ) 1):
    let k:=data ha ht μ ω
    HasDerivAt k.E (-(-I*ω)*k.U u) u ∧ HasDerivAt k.J ((-I*ω)*k.U u) u:=by
  dsimp only [data]
  have d:=(DC.psiD ha ht hw hu).differentiableAt.hasDerivAt
  have g:=(DC.gravD ha ht μ ω u).differentiableAt.hasDerivAt
  constructor
  · apply (d.const_mul (I*ω)).congr_deriv;ring
  · have sol:=(DC.solves ha ht hw hu).differentiableAt.hasDerivAt
    apply ((sol.fun_add (d.const_mul (I*ω))).fun_sub (g.const_mul (μ:ℂ))).congr_deriv
    linear_combination (norm:=ring) (DC.actual_coupled ha ht mass nw hw hu).1
lemma tangent_wave {a:ℝ}(ha:0≤a)(ht:a<3)(μ ω:ℝ)(x y:ℂ)(p:X):
    waves (harmonic ω) (data ha ht μ ω) x y p=
    tangent μ (f a (p 1)) (harmonic ω (p 0)*DC.grav ha ht μ ω (p 1))
      (harmonic ω (p 0)*deriv (DC.psi ha ht ω) (p 1)) (harmonic ω (p 0)*(I*ω*DC.psi ha ht ω (p 1))) x y:=by
  simp only [waves,blk,pulse,tangent,data,DC.density];congr 1 <;> congr 1 <;> ring
theorem dyon_field {a ω μ:ℝ}(ha:0≤a)(ht:a<3)(mass:μ^2=4*a)(hw:abs ω<DC.radius a)(nw:ω≠0){p:X}(hu:p 1∈Ioo (0:ℝ) 1)
    {c s:ℂ}(cs:c^2+s^2=1)(x y:ℂ):
    let P:=waves (harmonic ω) (data ha ht μ ω) x y
    (∀i,Max (transformed c s P) p i=0 ∧ Bianchi (transformed c s P) p i=0) ∧
    (∀(e:ℂ)(i j:I4), let L:=elRay μ (f a (p 1)) (harmonic ω (p 0)*DC.grav ha ht μ ω (p 1))
                          (harmonic ω (p 0)*deriv (DC.psi ha ht ω) (p 1)) (harmonic ω (p 0)*(I*ω*DC.psi ha ht ω (p 1))) x y e;
                      stress (rotate c s L) i j=stress L i j):=by
  obtain ⟨ef,jf⟩:=dataD ha ht mass hw nw hu
  obtain ⟨sm,m,b⟩:=wave_fields (p:=p) (harmonicD ω (p 0)) ef jf x y
  exact ⟨(rotated_solution cs _ p sm m b).1,fun e i j=>unchanged cs _ i j⟩
end AdS4CFT3.Planar.Dyon
