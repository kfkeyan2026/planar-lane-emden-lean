import ArxivResults
import ArxivRelated
import Lean

open Lean Elab Command

/- Reject every nonstandard transitive axiom in the listed theorem modules.
   Include private theorems. Require a nonzero count in every module. -/
run_cmd do
  let modules : Array String := #[
  "AllPathSourceRobinGivenPath",
  "ArxivAtomicLimit",
  "ArxivCompactInverse",
  "ArxivConcentration",
  "ArxivCoreData",
  "ArxivDisk",
  "ArxivDiskLimits",
  "ArxivEnergy",
  "ArxivOuterCriterion",
  "ArxivSchur",
  "ArxivTightness",
  "BoundedGapOriginalStatement",
  "CommonConcentrationOriginalStatement",
  "ComponentComparison",
  "ConstructedNondegenerateOriginalStatement",
  "ConstructionOriginalQuantifiers",
  "CorrectionOriginalStatement",
  "DiskAllPathEnergyOriginalStatement",
  "DiskAllPositiveOriginalStatement",
  "DiskBoundedPeakOriginalStatement",
  "DiskDirichletComplete",
  "DiskEndpointInnerActualPathOriginalStatement",
  "DiskSourceConcentration",
  "EnergyBoundaryOriginalStatement",
  "FineScalesOriginalStatement",
  "FiniteExpansionComplete",
  "FinitePowerGlobalComplete",
  "FiniteTailComplete",
  "FirstCorrectionOriginalStatement",
  "GeneralEndpointSourceOriginalStatement",
  "GeneralEnergyMainOriginalStatement",
  "GeometricComplete",
  "GreenQuotientOriginalStatement",
  "IndividualPeaksOriginalStatement",
  "KnownEntireOriginalStatement",
  "LeastEnergyOriginalStatement",
  "LinearCoreLogComplete",
  "LinearOriginalProjectedInverse",
  "MainPropertiesOriginalStatement",
  "MatchingComplete",
  "NecessaryOriginalStatement",
  "NonlinearComplete",
  "NonlinearOriginalSpatial",
  "NormalizedBoundaryOriginalStatement",
  "OwnMassGreenOriginalStatement",
  "PDEEnergyOriginalStatement",
  "PeakLemma",
  "PolynomialUniquenessActualRigidity",
  "PolynomialUniquenessOriginalStatement",
  "PowerParameterComplete",
  "ProfileEndpointsOriginalStatement",
  "ProjectionFormulaComplete",
  "RadialFiniteMassIntervalComplete",
  "RadialInitialValueEstimate",
  "RadialMassCoordinateComplete",
  "RadialMassCoordinatePlanar",
  "RadialShootingComplete",
  "ReducedOriginalLimit",
  "ReducedOriginalStatement",
  "RefinedOriginalStatement",
  "ResidualComplete",
  "ReversePohozaevNoAdditionalMassOriginal",
  "ReversePohozaevOriginalStatement",
  "RobinMinimumOriginalStatement",
  "SharpOriginalFullInverse",
  "SignedGreenComplete",
  "TransportOriginalCurveData",
  "TubeModulationOriginalStatement",
  "TubeUniquenessOriginalStatement",
  "UniqueReducedZeroOriginalStatement"]
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : Std.HashMap String Nat := {}
  for mod in modules do
    let some i := env.getModuleIdx? mod.toName | throwError "Missing module {mod}"
    for info in env.header.moduleData[i.toNat]!.constants do
      unless info.isTheorem do continue
      let name := info.name
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {name}"
      found := found.insert mod (found.getD mod 0 + 1)
      logInfo m!"PROOF  {mod}  {name}  {axioms.toList}"
    unless found.contains mod do throwError "No theorem audited in module {mod}"
  let definitions : Array Name := #[``PlanarArxiv.schurKernelEquiv, ``PlanarArxiv.interiorCore,
    ``PlanarArxiv.ExteriorGreen, ``PlanarArxiv.BoundedEnergyConcentration,
    ``PlanarArxiv.CommonAtomicLimit, ``PlanarArxiv.corePower,
    ``PlanarArxiv.P, ``PlanarArxiv.atomMass, ``PlanarArxiv.sigma]
  for name in definitions do
    let axs ← collectAxioms name
    unless axs.all allowed.contains do throwError "Unexpected axioms {axs} in definition {name}"
    logInfo m!"DEFINITION  {name}  {axs.toList}"
  logInfo m!"AUDIT_OK  modules={found.size}  theorems={found.toList.foldl (fun s p => s+p.2) 0}  definitions={definitions.size}"
