# Lambda Calculus & AST Manipulation Prototype (String Terms)

## Description
This directory contains experimental prototypes exploring lambda calculus representation via string-based ASTs, simple types, and substitution algorithms:
- `lang.ML`, `language.ML`: Generalized expression syntax `('value, 'type) GExpr`.
- `lambda.ML`, `untyped_lam.ML`: Untyped and simple lambda calculus.
- `QUOTE_SML_DEADEND.ML`: Explicitly documented dead-end attempt at PolyML quote/antiquote integration.
- `advanced_typing.ML`, `combinetypes.ML`, `container.ML`, `funk.ML`, `equality.ML`: Exploratory drafts.

## Status: Superseded
- Superseded by the Obelisk Dependent Language (`dependent_syntax.ML`, `dependent_typechecker.ML`, `obelisk_compiler.ML`), which targets value-dependent types and "compile to check" semantics without runtime code execution.
- Isolated here per author instructions to prevent mixing incompatible AST representations.
