(** * MgP.MgHcallGC — HMODELB for minigzip_fuzzer on lps #2049, the names its users take

    MgP.MgHcallG's [prog_mg_model_ok_GB] / [prog_mg_s_model_ok_GB] (S3 at MgP.MgKI's instance over [TDOF], the four
    gz TD facts from MgT.TdInstC, OUTB from MgTG.TdOutB's [outb_ok]) under the names MgH.MgHaltsG and
    MgU.MgH.MgHaltsU read:
    - [prog_mg_model_ok_GBC] / [prog_mg_s_model_ok_GBC]: HMODELB at [nstep_fo_b].
    Section premises left: [GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel] and the [RunRnd] context (MgT.TdInstC's), SE,
    FIN1 / FIN2, R2L and the adapter's OUT; the tops take the launch clauses [cwd_off_rootb], [links_off_proc_sysb]
    and [links_off_devb] of the input as premises.  No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF
  Decode Image WalkSafe WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver MSafeFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWClose MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain MgHcallG.
Import ListNotations.
Open Scope Z_scope.

Section HcallGC.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).

Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis R2 : R2L.

Variable rstage : Z.
Variable out : list Z -> Monad.M GSt unit.
Hypothesis OUT : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (out l) (fun _ => own_k X F FS).

Theorem prog_mg_model_ok_GBC : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true -> links_off_devb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo.
Proof. exact (prog_mg_model_ok_GB vsnprintf gfuel strerror GFUEL SE FIN1 FIN2 R2 rstage out OUT). Qed.

Theorem prog_mg_s_model_ok_GBC : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  cwd_off_rootb (in_cwd inp) = true -> links_off_proc_sysb (in_fs inp) = true -> links_off_devb (in_fs inp) = true ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg_s gops gfuel strerror out segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg_s gops gfuel strerror out segs rstage mo (in_argv inp)) mo.
Proof. exact (prog_mg_s_model_ok_GB vsnprintf gfuel strerror GFUEL SE FIN1 FIN2 R2 rstage out OUT). Qed.

End HcallGC.
