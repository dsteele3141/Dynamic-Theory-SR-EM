# Dynamic Theory: special relativity, electromagnetism and Newtonian mechanics

Code accompanying the article on special relativity, electromagnetism and
Newtonian mechanics in Dynamic Theory, and its Supplementary Materials. It
contains only the derivations and checks that the article relies on.

**Web pages** (`webpages/`, served at
<https://dsteele3141.github.io/Dynamic-Theory-SR-EM/webpages/>): the paper
(<https://doi.org/10.20944/preprints202612.2214.v1>) and the Supplementary Materials
as web pages, a code map, and an Explainer that ties each step of the paper to the
code, at three reading levels, with a list of corrections found while writing it.
The pages describe release `v1`. The files in `webpages/checks/` were written for the
Explainer and are not part of that release. Generated; text CC BY 4.0.

## Dependency

Earlier results (the 5D metric, the force density, the form of the velocity
factor, the Lorentzian signature, charge conservation and the Physlib bridge)
are checked in
[Dynamic-Theory-GR-SM](https://github.com/dsteele3141/Dynamic-Theory-GR-SM),
pinned to tag `v1.1-cpc` (commit `c8972a5`),
and are not copied here. The three upstream inputs that repository does not
hold are carried here under tags U1-U3.

## How to read this

- The case treated is P = 0 with a nonzero mechanical force (mechanics without
  thermodynamics): Maxwell's equations, special relativity and the Newtonian limit.
- Each script header names the step it supports in the Supplementary Materials,
  e.g. `Supplementary Materials (SR-EM): step [E2], Sec. S3`. The same tag is shown
  after each file below (U = Sec. S2, E = S3, S = S4, N = S5; code index in Sec. S8).
- The Lean files prove two steps over Physlib's own definitions (its Lorentz group
  and its SpaceTime). They check the mathematics; comparison with the established
  theory is in the Sage scripts.

## Running

```
lake build                          # Lean (toolchain pinned in lean-toolchain)
lake env lean AxiomCheck.lean       # axiom footprint: 0 sorry, standard axioms only
cd Layer2 && sage Sage/<name>.sage > sage-results/<name>.out.txt
cd Layer1 && sage Sage/<name>.sage > sage-results/<name>.out.txt   # U3 only
python3 linter.py                   # consistency sweep over all stored outputs
```

## Contents

### Upstream inputs not in Dynamic-Theory-GR-SM (Supplementary Materials Sec. S2)

- `Layer2/Sage/bianchi_maxwell.sage` [U1]: the 5D field equations (Report Eqs 68, 70) with the corrected sign of 68d
- `Layer2/Sage/energy_momentum_tensor.sage` [U2]: the 5D energy-momentum tensor of the field
- `Layer1/Sage/T1_9_weyl_variational.sage` [U3]: the structure of Weyl's action (Report Eqs 38-39)

### Electromagnetism (Supplementary Materials Sec. S3)

- `Layer2/Sage/first_law_lorentz_force.sage` [E1]: the first law's work term gives the Lorentz force, and no other (Helmholtz conditions)
- `Layer2/Sage/seven_to_four_maxwell.sage` [E2]: the seven field equations reduce to Maxwell's four when fields do not depend on the mass coordinate
- `Layer2/Lean/SevenToFourMaxwell.lean` [E2]: Bianchi identity, current conservation and the 5D -> 4D reduction on Physlib's SpaceTime
- `Layer2/Sage/maxwell_source_from_action.sage` [E3]: the source equations, with the 4 pi, from the F^2 action; gauge invariance iff the current is conserved
- `Layer2/Sage/same_c_maxwell_mechanics.sage` [E4]: the c of light, of the speed limit and of the metric are one constant
- `Layer2/Sage/relativistic_lorentz_uniqueness.sage` [E5]: the Lorentz force is the only variational velocity-dependent force for DT's relativistic kinetic term
- `Layer2/Lean/RelativisticLorentzUniqueness.lean` [E5]: zero velocity-Hessian => affine work term; an affine 4-force keeping the rest mass is (q/c) F u, F antisymmetric
- `Layer2/Sage/poynting_theorem.sage` [E6]: energy and momentum conservation: Poynting's theorem, Maxwell stress, light carries p = E/c
- `Layer2/Sage/larmor_radiation.sage` [E7]: retarded (Lienard-Wiechert) fields of any accelerated charge; Larmor and Lienard power
- `Layer2/Sage/cp5_radiation_reaction.sage` [E8]: radiation reaction: the first-law state premise selects the Landau-Lifshitz force (no runaways, no pre-acceleration)
- `Layer2/Lean/CP5_RadiationReaction.lean` [E8]: radiation reaction in Lean: Larmor power >= 0, ALD runaways and pre-acceleration, the first-order (LL) force unique

### Special relativity (Supplementary Materials Sec. S4)

- `Layer2/Sage/lorentz_group_covariance.sage` [S1]: Poincare symmetry of the near-equilibrium metric; Maxwell and the Lorentz force covariant
- `Layer2/Lean/LorentzCovariance.lean` [S1]: covariance for every element of Physlib's LorentzGroup d
- `Layer2/Sage/relativistic_mechanics.sage` [S2]: relativistic mechanics from the integrating factor: momentum, Lagrangian, Hamiltonian, E^2 = (pc)^2 + (mc^2)^2
- `Layer2/Sage/relativistic_kinematics.sage` [S3]: proper time as arc length: dilation, contraction, simultaneity, velocity addition
- `Layer2/Sage/doppler_aberration.sage` [S4]: relativistic Doppler shift (incl. transverse) and aberration of light

### Newtonian mechanics (Supplementary Materials Sec. S5)

- `Layer2/Sage/newtonian_limit.sage` [N1]: the limit v << c: ma = F, H = T + V, and the first relativistic corrections

## Licence

See `LICENSE`.
