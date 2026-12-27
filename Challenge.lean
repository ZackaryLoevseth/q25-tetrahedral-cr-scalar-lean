module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
@[expose] public section

namespace Q25

/-- The dual norm calculation in the closing narrow-star estimate,
written as an exact sum of squares over real inputs. -/
theorem dual_bound (x y z : ℝ) :
    (21/100*x+41/100*y+64/100*z)^2 ≤
      (709931/730000)*(x^2+y^2+98/100*z^2-x*z) := by
  sorry

theorem residual_positive (x y z : ℝ) (hn : x≠0 ∨ y≠0 ∨ z≠0) :
    0 < x^2+y^2+98/100*z^2-x*z := by
  sorry

/-- Exact coefficient bounds used in manuscript Eq.(2). -/
theorem narrow_coefficients (δ π : ℝ) (hδ : 0 < δ) (hu : δ ≤ 1/60)
    (hp : 0 ≤ π) (hp2 : π^2 < 10) :
    π*Real.sqrt δ/(2*Real.sqrt (1-δ)) ≤ 21/100 ∧
    π*Real.sqrt δ ≤ 41/100 ∧
    2*Real.sqrt (6*δ) ≤ 64/100 := by
  sorry

/-- Algebraic closure of Eq.(1): the energy left after the radial
upper estimate dominates the stated quadratic form. -/
theorem radial_residual (δ π X U Z : ℝ)
    (hδ : 0 < δ) (hu : δ ≤ 1/60) (hp2 : π^2 < 10)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    (Real.sqrt δ*X)^2+U^2+98/100*Z^2-(Real.sqrt δ*X)*Z ≤
      X^2+U^2+Z^2-
        ((Real.sqrt (1-δ)*X+Real.sqrt δ*Z/2)^2+π^2*δ*Z^2/12) := by
  sorry

/-- Strict closure of the manuscript's two slicing bounds, uniformly
including the cutoff δ=1/60 (strict for each δ>0). This is the actual
three-variable scalar estimate, not the derivation of the slicing
inequalities from H^1 geometry. -/
theorem narrow_star_scalar (δ π X U Z : ℝ)
    (hδ : 0 < δ) (hu : δ ≤ 1/60) (hp : 0 ≤ π) (hp2 : π^2 < 10)
    (hX : 0 ≤ X) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hn : X≠0 ∨ U≠0 ∨ Z≠0) :
    (Real.sqrt (1-δ)*X+Real.sqrt δ*Z/2)^2+π^2*δ*Z^2/12+
    (π*δ*X/(2*Real.sqrt (1-δ))+π*Real.sqrt δ*U+2*Real.sqrt (6*δ)*Z)^2
    < X^2+U^2+Z^2 := by
  sorry

/-- The strict residual test (3) closes the quadratic lower bound
for every nonzero pair of scalar component norms. -/
theorem residual_test (R D c β B s w : ℝ)
    (hR : 0≤R) (hD : 0≤D) (hc : 0≤c) (hβ : 0 < β)
    (htest : 2*(R+c^2*D) < β*B) (hs : 0≤s) (hw : 0≤w)
    (hn : s≠0 ∨ w≠0) :
    0 < B*s^2 - 2*(Real.sqrt R+c*Real.sqrt D)*s*w+β*w^2 := by
  sorry

/-- The edge-Gram determinant for the unit path coordinates
in the independent path cover. -/
theorem path_gram_determinant (a b c : ℝ) :
    1+2*(1-a)*(1-b)*(1-a-b-c)-(1-a)^2-(1-b)^2-(1-a-b-c)^2 =
      a*(2-a)*b*(2-b)-(c+a*b)^2 := by
  sorry

theorem path_factor_monotone (a A : ℝ) (ha : 0≤a) (haa : a≤A)
    (hA : A≤1/2) : a*(2-a)≤A*(2-A) := by
  sorry

/-- The path-cell determinant exclusion is valid throughout the cell,
not merely at a sampled vertex. -/
theorem path_box_exclusion (a b c al bl cl au bu : ℝ)
    (hal : 0≤al) (hbl : 0≤bl) (hcl : 0≤cl)
    (ha : al≤a) (hb : bl≤b) (hc : cl≤c)
    (hau : a≤au) (hbu : b≤bu) (hua : au≤1/2) (hub : bu≤1/2)
    (hex : au*(2-au)*bu*(2-bu)≤(cl+al*bl)^2) :
    a*(2-a)*b*(2-b)-(c+a*b)^2≤0 := by
  sorry

/-- Star-cover chord exclusion. For squared half-edge bounds x,y,z,
the exact integer/rational test rules out even the closed box. -/
theorem star_chord_exclusion (a b d : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hd : d>a+b)
    (ht : (d-a-b)^2>4*a*b) :
    Real.sqrt a+Real.sqrt b < Real.sqrt d := by
  sorry

end Q25
