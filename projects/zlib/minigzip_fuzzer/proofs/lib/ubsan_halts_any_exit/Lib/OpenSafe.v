(** * Lib.OpenSafe — the safety of a read-only open of a name with no slash (         h1, 2026-11-24)

    A driver opens argv[1]; [Run.valid_argv] keeps it free of slashes (and of "..").  With the hub's [nsafe] on
    the two short names ([Lib.OpenShort]) and the walk lemma for any one-component name
    ([Lib.WalkSafe.ores_noslash_modeled]), such an open is safe whenever a descriptor is free, given the two launch
    clauses as LEMMA HYPOTHESES ONLY ([WalkSafe.cwd_off_rootb], [WalkSafe.links_off_proc_sysb]: local names of the
    clauses #2049 adds to [Run.valid_image]; see                        ). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Nodes WalkSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.

Lemma open_noslash_nsafe : forall mo p,
  cwd_off_rootb (m_cwd mo) = true -> links_off_proc_sysb (m_fs mo) = true ->
  path_has_slash p = false -> lowest_fd_none (m_fds mo) = false -> nsafe (NOpen p) mo.
Proof.
  intros mo p Hcwd Hl Hp Hfree. cbn [nsafe].
  destruct (orel0x_cases p) as [(Hne & Hlen) | Hs]; [right| left; exact Hs].
  split; [exact Hne|]. split; [exact Hlen|]. split; [exact (noslash_procfd p Hp)|].
  split; [exact (ores_noslash_modeled mo p Hcwd Hl Hne Hp)| exact Hfree].
Qed.
