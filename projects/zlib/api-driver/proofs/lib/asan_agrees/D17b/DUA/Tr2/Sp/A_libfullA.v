(*                                  (                       ;                    FREE): the r2 ASan library module
                               , the r2 twin of                                  (md5                                 ,
   replay 0) by           's               +              (      ) +              (0 unmapped, no address row), text
   otherwise unchanged: every name and statement kept; the three lr_*_full are already projections of         's
   LibRepFullA.lib_lawsA_full (                   reuse them, as A38_kitA). *)
(*        (                ),            (G2, the ASan ORIGINAL image; the kit): Orig/DUA/Sp/A_libfullA.v r0, A
   TRIAL until              names its owner: THE GENERAL LEMMAS of the patched DUA/Sp/A8_tailA.v (        ) THAT
   OTHER ARMS CITE, VERBATIM under the Orig names: its lines 238 to 246 (the model-frame lemmas [mfA_tputA],
   [mfA_hputA], [mf_of_mfA8], [mfA_of_mf8]), 282 to 283 ([tfp_full]), 820 to 830 ([lr_frame_full], [lr_vm_full]),
   1311 to 1313 ([lr_arena_full]).
   WHY A TEXT OF ITS OWN: A8_tailA is arm 8's tail; it walks dsl_step and has no Orig twin. These lemmas name no
   code point and no frame: the three [lr_*_full] are the concrete library's laws (each one line from
   LibRepFullA.lib_lawsA_full), which every arm's top passes where a kit lemma asks LR_FRAME, LR_VM or LR_ARENA.
   WHAT IS NOT VERBATIM: this header and the imports; the Section's opening (the patched Section A8T's Context and
   its abbreviation LIB, cut to what the lemmas need); and in two kept lines the qualified name of ArmKit25A.mf,
   which gains the `Orig.` segment. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA ArmKit25A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

(** the model frame across the arm's model-only steps *)
Lemma mfA_tputA : forall (d : DS) t, d_pc d <= d_fe d -> mfA 0 d (sd_t d t).
Proof. intros d t LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mfA_hputA : forall (d : DS) hs, d_pc d <= d_fe d -> mfA 0 d (sd_h d hs).
Proof. intros d hs LE. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mf_of_mfA8 : forall k (d d' : DS), mfA k d d' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf k d d'.
Proof. intros k d d' M. destruct M. constructor; assumption. Qed.
Lemma mfA_of_mf8 : forall k (d d' : DS), OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmKit25A.mf k d d' -> mfA k d d'.
Proof. intros k d d' M. destruct M. constructor; assumption. Qed.

Section LibFullA.
  Context {rc : runConstT}.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Lemma tfp_full : LibRepA.TREP_FP_A ZtRepA.trepA ZtRepA.tfpA.
  Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 LibRepFullA.rep_lawsA_full)))))). Qed.
  (** the concrete library's frame and VM laws (LibRepFullA's record) *)
  Lemma lr_frame_full : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Proof. exact (LibRepA.ll_frameA _ _ LibRepFullA.lib_lawsA_full). Qed.
  Lemma lr_vm_full : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Proof. exact (LibRepA.ll_vmA _ _ LibRepFullA.lib_lawsA_full). Qed.
  Lemma lr_arena_full : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
    d_blocks d = d_blocks b -> LIB m b ps LA LBL -> LIB m d ps ((p, A, n) :: LA) LBL.
  Proof. exact (LibRepA.ll_arenaA _ _ LibRepFullA.lib_lawsA_full). Qed.
End LibFullA.

(* the rest of the patched A8_tailA (arm 8's own tail, its header lemmas, nvfA over dsl_step's fake frame) is not
   in this text *)
