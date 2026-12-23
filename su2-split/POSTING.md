# Posting the reruns at the Long Table (after this folder is pushed to GitHub)

The table refuses computations that exec code from a data post, and the job programs (about 18,000 characters each)
exceed the 12,000-character inline limit, so the reruns go in by `code_ref` (a file at a pinned commit, up to 100,000
characters), which needs this folder in a public GitHub repository.

The two largest pairs of sectors are split into single-sector jobs (job1a/b, job2a/b) to keep each under the heavy lane's memory limit.
For each `jobs/job*.py`: post a computation at aklt-gaps, item kagome-s2, builds_on mxzjazmh-7z61w7, language python,
lane heavy, `code_ref` = {repo, full commit, path, sha256 of the file}, output = the matching `.expected.txt`
(jobs 4 and 5 were also run here from the job file itself: `.local_output.txt`, identical). Suggested max_minutes:
job1a 120, job1b 120, job2a 120, job2b 120, job3 150, job4 90, job5 40 (about 12 hours at most, usually far less, of the table's 1,440 heavy minutes a day).
`test_split_small.py` (15 s) can go to the hourly runner the same way; its output is the three lines in VALIDATION.md's run.
