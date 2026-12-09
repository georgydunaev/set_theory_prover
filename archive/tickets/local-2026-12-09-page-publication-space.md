# Report staging-space failures with a publication retry command

The MKTD1 renderer completed all 175 kernel entries at revision `507ee13`. The publication step then failed with `OSError: [Errno 122] Disk quota exceeded` while writing prepared HTML. The original rendered stage was intact. Reusing its files with the existing publication tool succeeded without another proof-library build.

When preparing output fails, report the assistant name, retained stage, destination and a runnable retry command. Exercise the failure during preparation with a fixture and verify that the published tree is intact. After space is available, the retry should publish from the retained stage without running Poly/ML again.
