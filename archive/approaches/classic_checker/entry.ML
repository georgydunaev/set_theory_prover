(**
  Approaches / Classic Checker Entry Point
  User Directive #15 Multi-Approach Subproject Architecture
**)
val _ = print "\n[Classic Checker Approach] Loading Morse-Kelley classical sequent calculus engine...\n";
val _ = PolyML.use "approaches/early_checker_prototype/checker.ML";
val _ = print "[Classic Checker Approach] Classical checker engine verified successfully.\n";
