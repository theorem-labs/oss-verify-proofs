(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzWrite GzRead GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require GzEqStmt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBInst LBHandle LBCore LBOpen LBHarness
  LBEmit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require LBWrite LBRead.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Top.
Context {RN__ : RunRnd}.
Context {ISof : Type -> Type}.
Variable i_init2_of : forall (St ptr : Type),
  (Z -> Monad.M St (option ptr)) -> (option ptr -> Monad.M St unit) -> (ptr -> Z -> Monad.M St (list Z)) ->
  Monad.M St (ISof ptr + Z).
Variable i_inflate_of : forall (St ptr : Type), ISof ptr -> list Z -> Z -> Monad.M St (ISof ptr * Z * list Z * Z * option (list Z)).
Variable i_reset_of : forall ptr : Type, ISof ptr -> ISof ptr.
Variable i_end_of : forall (St ptr : Type), (option ptr -> Monad.M St unit) -> ISof ptr -> Monad.M St Z.
Variable ibl : ISof gptr -> list (gptr * Z).
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Hypothesis I_BND : forall i, (length (ibl i) <= 6)%nat /\ Forall (fun xb => 0 <= snd xb) (ibl i)
  /\ szsumG (map gpz (ibl i)) <= 131072.
Hypothesis I_INIT : forall (CE__ : Ceiling) X, iroom X ->
  mspecLS LBUDGET (QIp X) (i_init2_of GSt gptr g_malloc g_free g_fresh)
    (fun r => QIp (match r with inl i => ibl i | inr _ => [] end ++ X)).
Hypothesis I_END : forall (CE__ : Ceiling) X i,
  mspecLS LBUDGET (QIp (ibl i ++ X)) (i_end_of GSt gptr g_free i) (fun _ => QIp X).
Hypothesis I_INFL : forall (CE__ : Ceiling) Q i inb ao,
  mspecLS LBUDGET Q (i_inflate_of GSt gptr i inb ao)
    (fun r s mo => Q s mo /\ ibl (fst (fst (fst (fst r)))) = ibl i
                   /\ (forall m, snd r = Some m -> zlen m <= 4096)).
Hypothesis I_RESET : forall i, ibl (i_reset_of gptr i) = ibl i.

Section AtCeiling.
Context {CE__ : Ceiling}.
Local Notation G := (gzst gptr GDS (ISof gptr)).
Local Notation gops := (LBHandle.gops i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf).
Local Notation hinv := (LBHandle.hinv ibl).

Theorem run_LS_top : run_LS_stmt (fun cfg payload => target_run_p gops ghops gfuel payload [cfg]).
Proof.
  pose proof (I_INIT CE__) as I_INIT'. pose proof (I_END CE__) as I_END'. pose proof (I_INFL CE__) as I_INFL'.
  assert (H_INIT : forall Y (g : G), g_size g = 0 ->
            mspecLS LBUDGET (hinv Y GZ_WRITE (Some g)) (gz_init gops g) (fun p => hinv Y GZ_WRITE (Some (fst p))))
    by (intros; eapply gz_init_LS; eassumption).
  assert (H_LOAD : forall Y (g : G) len,
            mspecLS LBUDGET (hinv Y GZ_READ (Some g)) (gz_load gops gfuel g len)
              (fun r => hinv Y GZ_READ (Some (fst (fst r)))))
    by (intros; eapply gz_load_LS; eassumption).
  assert (H_AVAIL : forall Y (g : G),
            mspecLS LBUDGET (hinv Y GZ_READ (Some g)) (gz_avail gops gfuel g) (fun r => hinv Y GZ_READ (Some (fst r))))
    by (intros; eapply gz_avail_LS; eassumption).
  assert (H_LOOK : forall Y (g : G),
            mspecLS LBUDGET (hinv Y GZ_READ (Some g)) (gz_look gops gfuel g) (fun r => hinv Y GZ_READ (Some (fst r))))
    by (intros; eapply gz_look_LS; eassumption).
  eapply (@run_p_LS CE__ ISof i_init2_of i_inflate_of i_reset_of i_end_of ibl vsnprintf gfuel emit_out).
  all: intros; first
    [ eassumption
    | apply I_BND
    | apply I_END'
    | apply emit_out_LS
    | eapply LBWrite.gzputc_LS; eassumption
    | eapply LBWrite.gzputs_LS; eassumption
    | eapply LBWrite.gzfwrite_LS; eassumption
    | eapply LBWrite.gzflush_LS; eassumption
    | eapply LBWrite.gzsetparams_LS; eassumption
    | eapply LBWrite.gzprintf_LS; eassumption
    | eapply LBWrite.gz_seek_pending_hinv; eassumption
    | eapply LBWrite.gz_comp_hinv; eassumption
    | eapply LBRead.gzread_LS; eassumption
    | eapply LBRead.gzfread_LS; eassumption
    | eapply LBRead.gzgetc_LS; eassumption
    | eapply LBRead.gzungetc_LS; eassumption
    | eapply LBRead.gzgets_LS; eassumption
    | eapply LBRead.gzdirect_LS; eassumption
    | eapply LBRead.gzbuffer_LS; eassumption
    | eapply LBRead.gzrewind_LS; eassumption
    | eapply LBRead.gzseek_LS; eassumption
    | eapply LBRead.gzoffset_LS; eassumption
    | eapply LBRead.gzclearerr_LS; eassumption ].
Qed.

End AtCeiling.

(** GzEq/PDCanonRow's [RUN_LS_ALL], at every ceiling. *)
Theorem run_LS_all : forall CE : Ceiling,
  @run_LS_stmt CE (run_g (@GzEqStmt.pops CE ISof i_init2_of i_inflate_of i_reset_of i_end_of vsnprintf) ghops gfuel).
Proof. intros CE. exact (@run_LS_top CE). Qed.

End Top.
