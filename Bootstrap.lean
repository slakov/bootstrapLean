import Bootstrap.Absorb
import Bootstrap.AxisFace
import Bootstrap.Backward
import Bootstrap.BaseEstimate
import Bootstrap.Bernoulli
import Bootstrap.Binomial
import Bootstrap.BlockGrowth
import Bootstrap.BoundarySum
import Bootstrap.BoundedBase
import Bootstrap.Box
import Bootstrap.BoxAboveHalf
import Bootstrap.BoxDensity
import Bootstrap.BoxSchedule
import Bootstrap.CandidateCubes
import Bootstrap.CanonicalLines
import Bootstrap.CellProbability
import Bootstrap.Cells
import Bootstrap.Concentration
import Bootstrap.Continuity
import Bootstrap.Cover
import Bootstrap.CoverProbability
import Bootstrap.CoverStages
import Bootstrap.CriticalCut
import Bootstrap.CubeCover
import Bootstrap.Density
import Bootstrap.DensityLimit
import Bootstrap.DensityTheorem
import Bootstrap.Dynamics
import Bootstrap.FaceMaximum
import Bootstrap.FaceSurvival
import Bootstrap.FaceTranslation
import Bootstrap.FaceTwoRounds
import Bootstrap.Faces
import Bootstrap.Finner
import Bootstrap.FirstCrossing
import Bootstrap.FirstRound
import Bootstrap.FixedFaces
import Bootstrap.FixedInternal
import Bootstrap.FixedLine
import Bootstrap.FixedRate
import Bootstrap.GeometricUnion
import Bootstrap.GridProbability
import Bootstrap.Growth
import Bootstrap.GrowthFailure
import Bootstrap.GrowthHeight
import Bootstrap.GrowthStep
import Bootstrap.Holder
import Bootstrap.InternalFace
import Bootstrap.InternalPacking
import Bootstrap.InternalSchedule
import Bootstrap.InternalTail
import Bootstrap.LeadingUpper
import Bootstrap.LinearLower
import Bootstrap.LinearUpper
import Bootstrap.LinesProbability
import Bootstrap.LoadBound
import Bootstrap.LocalIndependence
import Bootstrap.MainTheorems
import Bootstrap.Mean
import Bootstrap.Multiscale
import Bootstrap.NucleusGrowth
import Bootstrap.NucleusProbability
import Bootstrap.PeriodicCover
import Bootstrap.ProductPolynomial
import Bootstrap.ProfileDeficit
import Bootstrap.RateAlgebra
import Bootstrap.ReadChernoff
import Bootstrap.RealAspect
import Bootstrap.RealCritical
import Bootstrap.RealDensity
import Bootstrap.RealLinear
import Bootstrap.Rectangles
import Bootstrap.ScaleGrowth
import Bootstrap.ScheduledFaces
import Bootstrap.ShortBoxes
import Bootstrap.ShortPath
import Bootstrap.SlabBound
import Bootstrap.SlabPatches
import Bootstrap.SlabScale
import Bootstrap.SlabToCube
import Bootstrap.Slabs
import Bootstrap.SmallCells
import Bootstrap.SubcriticalDensity
import Bootstrap.Tilt
import Bootstrap.TorusSurvival
import Bootstrap.Tower
import Bootstrap.Transition
import Bootstrap.TwoRounds
import Bootstrap.UniformLower
import Bootstrap.UniformUpper
import Bootstrap.Witness

import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit transitive axiom dependencies of every theorem in this library. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if (`Bootstrap).isPrefixOf name then
      if let .thmInfo _ := info then
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unexpected axiom {dep} in {name}"
        checked := checked + 1
  if checked == 0 then throwError "No Bootstrap theorems were found"
  logInfo m!"Audited axiom dependencies of {checked} Bootstrap theorems"
