import ChenXiao

/-!
Run with lake env lean Inspect.lean, or inspect interactively in VS Code.
#print expands the data supplied to the results. #check reports their types.
-/

open ChenXiao

-- The ruled example and the obstruction
#print Results.Canonical
#print Residue.ResidueTheory
#print Residue.Geometry
#check Residue.nonsplit
#check Grauert.holomorphicJet
#check Grauert.noPower
#check Results.Canonical.theorem11
#check Results.Canonical.theorem12
#check Results.productGap

-- Finite regularity, smoothness, analyticity and bounded metrics
#print Regularity.Class
#print RadialData
#print Annulus.Charts
#print NormData
#check Regularity.theorem34
#check boundedLine
#check Regularity.corollary36
#check Regularity.analyticVector
#check boundedVector
#check Modification.invariance

-- The two surface branches, descent and singular examples
#print Analysis.DiscResolution
#check Analysis.Support.maximum
#check Analysis.descendPsh
#check Analysis.DiscResolution.equivalence
#print Surface.Separation
#print Surface.NormalData
#check Surface.smoothSurface
#check Boundary.uniformBoundary
#check theorem13
#check Surface.nodalOrbit
#check Surface.singularLine

-- Compact or Stein components
#print FiberGeometry
#print Stein.Reductions
#print Stein.LocalRules
#check theorem14
#check Stein.corollary64
#check Stein.corollary65
#check Stein.corollary66
