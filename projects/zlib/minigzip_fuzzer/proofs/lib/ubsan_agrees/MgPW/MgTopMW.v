(** * MgPW.MgTopMW — S7 over lps's FULL relation for the fixed harness, under the names the canon rows read
      (mgz-ag1, 2026-11-25)

    [prog_mg_model_ok_MF] / [prog_mg_s_model_ok_MF]: the statements W1's MgP/MgTopMF gave (the program model safe over
    [nstep], its leaves unreachable), now from MgPW/MgHcallW's [prog_mg_model_ok_W] / [prog_mg_s_model_ok_W] with
    FIN1T / FIN2T discharged by Mg3/MgS3Fin's [fin1T_ok] / [fin2T_ok] and the three launch clauses by MgH/MgHaltsG's
    [lc_mg_ok] (Run.valid_image's read-back lemmas).  Section premises: GFUEL and the RunRnd context, SE, R2L, OUTM.
    The old route (W1's MgP/MgTopMF, MgTopM, MgS3G, MgKInv, MgFoOpen, MgDriverM, MgHrunM, GzM/MHarness, GzM/MApiS) is
    not used.  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF
  Decode Image WalkSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgHaltsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWClose MgS3J MgS3Fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgPW Require Import MgHcallW.
Import ListNotations.
Open Scope Z_scope.

Section TopMW.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable strerror : Z -> list Z.
Local Notation gops := (gr_opsMg vsnprintf).

Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (strerror e) < 2 ^ 62.
Hypothesis R2 : R2L.

Variable rstage : Z.
Variable out : list Z -> Monad.M GSt unit.
Hypothesis OUTM : forall X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec (own_k X F FS) (out l) (fun _ => own_k X F FS).

Theorem prog_mg_model_ok_MF : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep nsafe (prog_mg gops gfuel strerror out segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim en inp Hsegs Hve Hvi Htop.
  destruct (lc_mg_ok inp Hvi) as (Hc & Hp & Hd).
  exact (prog_mg_model_ok_W vsnprintf gfuel strerror GFUEL SE fin1T_ok fin2T_ok R2 rstage out OUTM
           segs pc ph lim en inp Hsegs Hve Hvi Hc Hp Hd Htop).
Qed.

Theorem prog_mg_s_model_ok_MF : forall segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep (prog_mg_s gops gfuel strerror out segs rstage mo (in_argv inp)) mo
  /\ tsafe nstep nsafe (prog_mg_s gops gfuel strerror out segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim en inp Hsegs Hve Hvi Htop.
  destruct (lc_mg_ok inp Hvi) as (Hc & Hp & Hd).
  exact (prog_mg_s_model_ok_W vsnprintf gfuel strerror GFUEL SE fin1T_ok fin2T_ok R2 rstage out OUTM
           segs pc ph lim en inp Hsegs Hve Hvi Hc Hp Hd Htop).
Qed.

End TopMW.
