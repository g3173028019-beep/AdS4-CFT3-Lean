import AdS4CFT3.MABJMMagneticBranchOrdering
/-! Converse constrained I-extremization on the physical simplex.
All constrained stationary points, not just constructed ones,
have the same scalar-to-flux map as the actual BPS magnetic
attractor. No arbitrary off-shell variation of the fixed
mass-deformed fourth fugacity is used. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

theorem boundary_critical_iff {a b c u v w:ℝ}(h:simplex a b c)(hν:simplex u v w):
    (∀ A B C:ℝ,A+B+C=0→HasDerivAt (fun t=>trialIndex (a+A*t) (b+B*t) (c+C*t) u v w) 0 0) ↔
      nu a (ps a b c)=u ∧ nu b (ps a b c)=v ∧ nu c (ps a b c)=w:=by
  constructor
  · intro H
    let S:=1+weighted a b c u v w
    let ka:=(S/2)/a-u/a^2
    let kb:=(S/2)/b-v/b^2
    let kc:=(S/2)/c-w/c^2
    have r:=root_pos h
    have ha:=h.1.ne'
    have hb:=h.2.1.ne'
    have hc:=h.2.2.1.ne'
    have q:=pair_pos h
    have D1:= (index_derivative h u v w 1 (-1) 0).unique (H 1 (-1) 0 (by norm_num))
    have D2:= (index_derivative h u v w 1 0 (-1)).unique (H 1 0 (-1) (by norm_num))
    have eq1:ka=kb:=by
      have z:((1+weighted a b c u v w)/2*weighted a b c 1 (-1) 0-
        inverseWeight a b c u v w 1 (-1) 0)=0:=(mul_eq_zero.mp D1).resolve_left r.ne'
      unfold ka kb S weighted
      unfold inverseWeight weighted at z
      norm_num at z
      linear_combination z
    have eq2:ka=kc:=by
      have z:((1+weighted a b c u v w)/2*weighted a b c 1 0 (-1)-
        inverseWeight a b c u v w 1 0 (-1))=0:=(mul_eq_zero.mp D2).resolve_left r.ne'
      unfold ka kc S weighted
      unfold inverseWeight weighted at z
      norm_num at z
      linear_combination z
    have ksum:a*ka+b*kb+c*kc=ka:=by
      rw [←eq1,←eq2]
      nlinarith [congrArg (fun x:ℝ=>x*ka) h.2.2.2]
    have e1:a^2*ka=S*a/2-u:=by unfold ka;field_simp [ha] <;> ring
    have e2:b^2*kb=S*b/2-v:=by unfold kb;field_simp [hb] <;> ring
    have e3:c^2*kc=S*c/2-w:=by unfold kc;field_simp [hc] <;> ring
    have e4:a*ka+b*kb+c*kc=3*S/2-weighted a b c u v w:=by
      unfold ka kb kc weighted
      field_simp [ha,hb,hc]
      ring
    have kk:ka=S/2+1:=by
      have e:S=1+weighted a b c u v w:=rfl
      linarith [ksum,e4]
    have sq:a^2+b^2+c^2=1-2*ps a b c:=by unfold ps;nlinarith [congrArg (fun x:ℝ=>x^2) h.2.2.2]
    have sn:S*ps a b c=2*(1-ps a b c):=by
      rw [←eq1,kk] at e2
      rw [←eq2,kk] at e3
      rw [kk] at e1
      nlinarith [e1,e2,e3,hν.2.2.2,congrArg (fun x:ℝ=>x*S) h.2.2.2,
        congrArg (fun x:ℝ=>x*(S/2+1)) sq]
    have sval:S=2*(1-ps a b c)/ps a b c:=(eq_div_iff q.ne').mpr sn
    rw [←eq1,kk,sval] at e2
    rw [←eq2,kk,sval] at e3
    rw [kk,sval] at e1
    unfold nu
    constructor
    · apply (div_eq_iff q.ne').mpr
      field_simp [q.ne'] at e1
      linarith
    constructor
    · apply (div_eq_iff q.ne').mpr
      field_simp [q.ne'] at e2
      linarith
    · apply (div_eq_iff q.ne').mpr
      field_simp [q.ne'] at e3
      linarith
  · rintro ⟨ha,hb,hc⟩ A B C hdir
    rw [←ha,←hb,←hc]
    exact boundary_critical h hdir

#print axioms boundary_critical_iff
end AdS4CFT3.MABJM.Magnetic
