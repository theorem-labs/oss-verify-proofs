(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzReadPW.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variables f_gz_decomp f_gz_read f_gzread : Z.
  Variables GZDECOMP_DEPTH_S GZREAD_DEPTH_S GZREADX_DEPTH_S : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation wz := GzReadP.wz.
  #[local] Abbreviation rd_contractB :=
    (GzReadP.rd_contractB (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
       bmapS gz_defrep gz_infrep).
  #[local] Abbreviation rd_hpost := (GzReadP.rd_hpost psegsS gz_defrep gz_infrep).
  #[local] Abbreviation buf_pre := (GzReadP.buf_pre psegsS SYS_B sched_fp).
  #[local] Abbreviation buf_bytes := (GzReadP.buf_bytes psegsS).
  #[local] Abbreviation rep_hn := (GzReadP.rep_hn psegsS gz_defrep gz_infrep).

   
  Definition rd_hpostW {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option block) -> Prop :=
    fun res m' L' => rd_hpost gres p res m' L' /\ GzReadRun.gz_wq (gres res) /\ GzReadRun.gz_ui (gres res).

  Definition gz_decomp_user_stmtPW : Prop :=
    forall p g a1 a2 b n, 0 < n -> n < 2 ^ 32 -> exists f0, forall f, (f0 <= f)%nat ->
      rd_contractB GZDECOMP_DEPTH_S GzReadP.GZDECOMP_TICKS_S f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ gz_how g = GZIP /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g)
        (fun m L tp => rw_cells psegsS m (p + 160) [C8 (wz b)] /\ rw_cells psegsS m (p + 168) [C4 (wz n)]
           /\ buf_pre p g b n m L tp)
        (GzReadP.in_buf b n)
        (fun r m' L' => let '(_, bytes, g') := r in
           rep_hn m' L' p g' (Z.of_nat (length bytes)) b /\ GzReadM.gz_rhinv (gz_set_have 0 g')
           /\ GzReadRun.gz_wq g' /\ GzReadRun.gz_ui g'
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytes b bytes m').

  Definition gz_read_stmtPW : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rd_contractB GZREAD_DEPTH_S GzReadP.GZREAD_TICKS_S f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2
        (fun g => GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g)
        (buf_pre p g b len) (GzReadP.in_buf b len)
        (fun r m' L' => rd_hpostW snd p r m' L' /\ buf_bytes b (fst r) m').

  Definition gzread_stmtPW : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len ->
      a2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.sx32 a2 -> exists f0, forall f, (f0 <= f)%nat ->
      rd_contractB GZREADX_DEPTH_S GzReadP.GZREADX_TICKS_S f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => fst (fst r)) p g a1 a2 (fun g => GzReadM.gz_rhinv g /\ GzReadRun.gz_wq g /\ GzReadRun.gz_ui g)
        (buf_pre p g b len) (GzReadP.in_buf b len)
        (fun r m' L' => let '(_, bytes, g') := r in rd_hpostW (fun _ => g') p r m' L' /\ buf_bytes b bytes m').
End GzReadPW.
