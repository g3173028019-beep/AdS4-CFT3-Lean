import AdS4CFT3.D4FluxRotatingGauss

/-! # Mass-sign splitting from the ABJM auxiliary-spinor coupling

For the flavor doublet in the one-flux background, eliminating the
auxiliary gauginos gives (after removing the common i)
  Mχ=−qχ+(4π/k) b(b†χ), q=n/2.
This is (2.39) in Kim–Madhu, arXiv:0906.4751, oriented at the
first charged endpoint; the opposite node has the negative matrix.
The condensate b is the actual canonically normalized S² field, not a
unit direction inserted into the equation. The Cartan Gauss constraint
is used to deduce the characteristic polynomial and BOTH flavor lines.
This matters for the sign of the unpaired lowest spinor shell. -/
noncomputable section
namespace AdS4CFT3.D4FluxYukawaFlavor
open Complex Real
open D4CollectiveCSDiagonalVacua (V)
open D4FluxRotatingGauss (Gauss)
open D4VacuumCFTSphereFrequency (area sphereFactor)
abbrev F:=Fin 2→ℂ
def radial (x:F):ℝ:=normSq (x 0)+normSq (x 1)
def dot (b x:F):ℂ:=star (b 0)*x 0+star (b 1)*x 1
def perp (b:F):F:= ![-star (b 1),star (b 0)]
def embed (v:F):V:= ![v 0,v 1,0,0]
def condensate (v:F):F:=fun a=>(sphereFactor:ℂ)*v a
def raw (k q:ℝ) (b x:F):F:=fun a=> -(q:ℂ)*x a+((4*π/k:ℝ):ℂ)*(dot b x)*b a

theorem dot_self (b:F) : dot b b=(radial b:ℂ) := by
  simp only [dot,radial,Complex.ofReal_add,D4CollectiveHiggsGram.star_norm]
theorem dot_perp (b:F) : dot b (perp b)=0 := by simp [dot,perp];ring
theorem perp_dot (b:F) : dot (perp b) b=0 := by simp [dot,perp];ring
theorem perp_norm (b:F) : radial (perp b)=radial b := by simp [radial,perp,Complex.star_def,add_comm]
theorem embedded (v:F) : D4CollectiveHiggsGram.radius (embed v)=radial v := by
  simp [D4CollectiveHiggsGram.radius,Fin.sum_univ_four,embed,radial]
theorem radius_condensate (v:F) : radial (condensate v)=radial v/area := by
  simp only [radial,condensate,Complex.normSq_mul,Complex.normSq_ofReal]
  rw [←mul_add,←sq,sphereFactor,inv_pow,Real.sq_sqrt D4VacuumCFTSphereFrequency.area_pos.le];ring

theorem normalization {k:ℝ} (hk:k≠0) {v:F} {n m:ℤ} {t:ℝ} (h:Gauss k (embed v) n m t) :
    (4*π/k)*radial (condensate v)=(n:ℝ) := by
  have e:=((D4FluxRotatingGauss.bridge hk ..).mp h).1
  rw [embedded] at e
  rw [radius_condensate,e];unfold area;field_simp [Real.pi_ne_zero,hk]

theorem parallel {k q:ℝ} {b:F} (h:(4*π/k)*radial b=2*q) :
    raw k q b b=(q:ℂ) • b := by
  have e:((4*π/k:ℝ):ℂ)*(radial b:ℂ)=2*(q:ℂ):=by exact_mod_cast h
  funext a;change -(q:ℂ)*b a+((4*π/k:ℝ):ℂ)*dot b b*b a=(q:ℂ)*b a
  rw [dot_self,e];ring
theorem perpendicular (k q:ℝ) (b:F) : raw k q b (perp b)=(-q:ℂ) • perp b := by
  funext a;change -(q:ℂ)*perp b a+((4*π/k:ℝ):ℂ)*dot b (perp b)*b a= -(q:ℂ)*perp b a
  rw [dot_perp];ring
theorem flavor_resolution (b x:F) (a:Fin 2) :
    dot b x*b a+dot (perp b) x*perp b a=(radial b:ℂ)*x a := by
  fin_cases a <;> simp [radial,dot,perp,D4CollectiveHiggsGram.star_norm] <;> ring
theorem w_square (k q:ℝ) (b x:F) (h:(4*π/k)*radial b=2*q) :
    raw k q b (raw k q b x)=((q:ℂ)^2) • x := by
  have e:((4*π/k:ℝ):ℂ)*(radial b:ℂ)=2*(q:ℂ):=by exact_mod_cast h
  have d:dot b (raw k q b x)=(q:ℂ)*dot b x:=by
    calc
      _=(-(q:ℂ)+((4*π/k:ℝ):ℂ)*(radial b:ℂ))*dot b x:=by
        rw [←dot_self];unfold raw dot;ring
      _=_:=by rw [e];ring
  funext a;change -(q:ℂ)*raw k q b x a+((4*π/k:ℝ):ℂ)*dot b (raw k q b x)*b a=_
  rw [d];simp [raw];ring

theorem mass_signs {k:ℝ} (hk:k≠0) {v:F} {n m:ℤ} {t:ℝ} (h:Gauss k (embed v) n m t) :
    let q:ℝ:=(n:ℝ)/2; let b:=condensate v
    raw k q b b=(q:ℂ) • b ∧ raw k q b (perp b)=(-q:ℂ) • perp b ∧
    ∀x,raw k q b (raw k q b x)=((q:ℂ)^2) • x := by
  dsimp only
  have z:(4*π/k)*radial (condensate v)=2*((n:ℝ)/2):=by rw [normalization hk h];ring
  exact ⟨parallel z,perpendicular ..,fun x=>w_square k _ _ x z⟩
theorem nonzero_polarizations {k:ℝ} (hk:k≠0) {v:F} {n m:ℤ} {t:ℝ}
    (hn:n≠0) (h:Gauss k (embed v) n m t) : condensate v≠0 ∧ perp (condensate v)≠0 := by
  have e:=normalization hk h
  have u:radial (condensate v)≠0:=by
    intro z;rw [z,mul_zero] at e;exact hn (by exact_mod_cast e.symm)
  constructor
  · intro z;apply u;simp [z,radial]
  · intro z;apply u;rw [←perp_norm (condensate v),z];simp [radial]
theorem no_other_sign {k q:ℝ} {b x:F} {eigVal:ℂ} (h:(4*π/k)*radial b=2*q) (nz:x≠0)
    (eig:raw k q b x=eigVal • x) : eigVal=(q:ℂ) ∨ eigVal=-(q:ℂ) := by
  have lin:raw k q b (eigVal • x)=eigVal • raw k q b x:=by funext a;simp [raw,dot];ring
  have sq:=w_square k q b x h;rw [eig,lin,eig,smul_smul] at sq
  obtain ⟨a,ne⟩:∃a,x a≠0:=by by_contra! z;exact nz (funext z)
  have c:=congrFun sq a
  change (eigVal*eigVal)*x a=(q:ℂ)^2*x a at c
  have z:eigVal^2=(q:ℂ)^2:=by simpa only [pow_two] using mul_right_cancel₀ ne c
  exact sq_eq_sq_iff_eq_or_eq_neg.mp z

end AdS4CFT3.D4FluxYukawaFlavor
#print axioms AdS4CFT3.D4FluxYukawaFlavor.mass_signs
#print axioms AdS4CFT3.D4FluxYukawaFlavor.no_other_sign
