# bridge/

`assistant.ML`: a session with the MKTD3 pedestal, library and `.mktd3` front end. `variant_bridge.ML`: proof programs that
the MKTD3 pedestal checks, and a translator of their statements to the notation of MKTD1A and back. No file of MKTD1A is
loaded, so nothing here is a check of MKTD1A. `tests/test_two_variants_and_bridge.py` runs the session.
May load: `shared/`, `mktd3/`.
