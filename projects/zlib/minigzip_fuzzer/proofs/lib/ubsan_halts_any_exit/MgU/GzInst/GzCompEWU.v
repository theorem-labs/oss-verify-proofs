(** * MgU.GzInst.GzCompEWU — gz_comp's four 1.4 E statements at MU's W world, for any gz ops record and stream
      relations (S6, 2026-11-13; a PROPOSAL for S3's tree: what MgU/GzInst/GzOblMgEU's gz_comp rows become at 1.4)

    The 1.4 GzU/UGzCompE takes, beside the hypotheses of its 1.3.1 text: the refusal relation [wr_refused]; the keep
    variants of gz_error and strerror; the four errno laws of GzU/UErrno14 in place of an __errno_location contract;
    for the stale retry a write contract at [write_spec_r] and the short source's read pick.  This text discharges
    all of them that are facts of MU's W world, once:
    - [wr_refused] := MU's GzBridgesWEU [wr_refusedW]; [errno_at] := MU's GzBridgesRW [errno_atW];
    - the keep variants by MgU/GzInst/GzBridgesWRU from the BASE contracts ([GZERR], [STRERR]);
    - the errno laws by MgU/GzInst/GzErrnoWU; the env laws by MU's GzEnvW.
    What stays a premise is what an instance already has for the 1.3.1 rows: its ops record's four equations
    (reflexivity for gr_opsMg; GMALLOC / GFREE are GzBridgesWR.fdfs_keep_g_malloc / _g_free), gz_init, write,
    deflate, deflateReset, the base gz_error and strerror, the stream relations' laws and the stack budgets
    ([es_room] is 80 + .. at 1.4, it was 96 + ..).
    [gz_compE1_WU] / [gz_compE_WU] / [gz_compEf_WU] / [gz_compEs_WU]. No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzCalleesE
  GzContractsE GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzWriteApiE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzBridgesWR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzBridgesWEU GzBridgesWRU GzErrnoWU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzBridgesRW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzCompE UErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UImage GzPcU.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section CompEWU.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS IS : Type}.
Variable gops : gz_ops (M GSt) gptr DS IS.
Variable gfuel : nat.
Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis GBIND : forall (A B : Type) (c : M GSt A) (k : A -> M GSt B), gbind gops c k = mbind c k.
Hypothesis GUNR : forall (A : Type), gunr gops (A:=A) = munr.
Hypothesis GMALLOC : forall n, GzBridgesWR.fdfs_keep (gmalloc gops n).
Hypothesis GFREE : forall o, GzBridgesWR.fdfs_keep (gfree gops o).
Variable stk : gz_fn -> Z.
Variable cs : gz_callee -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variable wr_ok : GSt -> Z -> Prop.
Variables es ss : Z.
Local Notation errno_atW := MgU.GzInst.GzBridgesRW.errno_atW.

Hypothesis INIT : gz_init_stmt usegs gops gzio_pc_u stk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks genvW
                    gframeW.
Hypothesis WRITE : write_spec_e usegs gops gzio_callee_pc_u cs gaddr genvW gframeW wr_ok wr_refusedW errno_atW.
Hypothesis DEFL : deflate_spec usegs gops gzio_callee_pc_u cs gaddr zrd d_tin d_tout dblocks genvW gframeW.
Hypothesis DRESET : dreset_spec usegs gops gzio_callee_pc_u cs gaddr zrd d_tin d_tout dblocks genvW gframeW.
(** The BASE contracts: the keep variants come from them (GzBridgesWRU). *)
Hypothesis GZERR : gz_error_stmt usegs gops gzio_pc_u stk gaddr genvW gframeW.
Hypothesis STRERR : MgU.GzR.GzReadCallsG.strerror_spec usegs gops ss genvW gframeW.
Hypothesis CS_NN : forall cf, 0 <= cs cf.
Hypothesis STK_NN : forall f, 0 <= stk f.
Hypothesis B_INIT : 80 + stk FGz_init <= stk FGz_comp.
Hypothesis B_WRITE : 80 + cs CWrite <= stk FGz_comp.
Hypothesis B_DEFL : 80 + cs CDeflate <= stk FGz_comp.
Hypothesis B_DRESET : 80 + cs CDeflateReset <= stk FGz_comp.
Hypothesis B_ERR : 80 + stk FGz_error <= stk FGz_comp.
Hypothesis B_ES : UGzCompE.es_room es ss (stk FGz_comp).
Hypothesis ZRD_FRAME : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (dblocks d)) ->
  zrd b m' S d.
Hypothesis ZRD_KEEP : zrd_keep_law usegs gaddr zrd dblocks.
Hypothesis ZRI_KEEP : zri_keep_law usegs gaddr zri iblocks.
Hypothesis ZRD_WEAK : zrd_weak_law zrd.
Hypothesis WR_FRAME : law_wr_frame gframeW wr_ok.

(** One hypothesis of the walk, picked by the goal's head (no failed [exact] between two callee statements). *)
Local Ltac guc_hyp :=
  lazymatch goal with
  | |- context [GzWriteApiE.gz_error_stmt_r] =>
      exact (gz_error_r_of_baseU gops GRET GBIND GMALLOC GFREE _ _ _ GZERR)
  | |- context [UGzCompE.strerror_spec_ru] => exact (strerror_ru_of_baseU gops GRET ss STRERR)
  | |- context [gz_init_stmt] => exact INIT
  | |- context [write_spec_e] => exact WRITE
  | |- context [deflate_spec] => exact DEFL
  | |- context [dreset_spec] => exact DRESET
  | |- context [env_laws] => exact gW_env_laws
  | |- context [law_owned_align] => exact gW_owned_align
  | |- context [law_heap_below] => exact gW_heap_below
  | |- context [law_wr_frame] => exact WR_FRAME
  | |- context [UErrno14.errno_cell_lawU] => exact gWU_errno_cell
  | |- context [UErrno14.errno_write_lawU] => exact gWU_errno_write
  | |- context [UErrno14.errno_ptr_lawU] => exact gWU_errno_ptr
  | |- context [UErrno14.errno_at_lawU] => exact gWU_errno_at
  | |- context [zrd_keep_law] => exact ZRD_KEEP
  | |- context [zri_keep_law] => exact ZRI_KEEP
  | |- context [zrd_weak_law] => exact ZRD_WEAK
  | |- context [UGzCompE.es_room] => exact B_ES
  | |- _ <= _ => first [exact B_INIT | exact B_WRITE | exact B_DEFL | exact B_DRESET | exact B_ERR]
  | |- forall (f : gz_fn), _ => exact STK_NN
  | |- forall (cf : gz_callee), _ => exact CS_NN
  | |- forall (A : Type) (a : A), _ => exact GRET
  | |- forall (A B : Type), _ => exact GBIND
  | |- forall (A : Type), _ => exact GUNR
  | |- forall (b : bool), _ => exact ZRD_FRAME
  | |- ?G => fail "guc_hyp: no rule for" G
  end.

Lemma gz_compE1_WU : gz_comp_stmtE1 usegs gops gfuel gzio_pc_u stk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks genvW gframeW wr_ok wr_refusedW.
Proof.
  eapply UGzCompE.gz_comp_okE1 with (cstack_of := cs) (client := gclientW) (errno_at := errno_atW)
    (errno_stack := es) (strerror_stack := ss).
  all: guc_hyp.
Qed.

Lemma gz_compE_WU : gz_comp_stmtE usegs gops gfuel gzio_pc_u stk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks genvW gframeW wr_ok wr_refusedW.
Proof.
  eapply UGzCompE.gz_comp_okE with (cstack_of := cs) (client := gclientW) (errno_at := errno_atW)
    (errno_stack := es) (strerror_stack := ss).
  all: guc_hyp.
Qed.

Lemma gz_compEf_WU : gz_comp_stmtEf usegs gops gfuel gzio_pc_u stk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks genvW gframeW wr_ok.
Proof.
  eapply UGzCompE.gz_comp_okEf with (cstack_of := cs) (client := gclientW) (errno_at := errno_atW)
    (errno_stack := es) (strerror_stack := ss) (wr_refused := wr_refusedW).
  all: guc_hyp.
Qed.

(** The stale retry (gzclose_w after a failed large write): the write at [write_spec_r] and the read pick. *)
Section Stale.
Hypothesis WRITE_R : write_spec_r usegs gops gzio_callee_pc_u cs gaddr genvW gframeW wr_ok wr_refusedW errno_atW.
Hypothesis PICK : forall (p : gptr) (n : Z) (s : GSt) (Q : list Z -> GSt -> machine_state -> Prop) (ms : machine_state)
  (bs : list Z), zlen bs = n -> Forall (fun c => 0 <= c < 256) bs -> Q bs s ms -> implM usegs (gfresh gops p n) s Q ms.

Lemma gz_compEs_WU : gz_comp_stmtEs usegs gops gfuel gzio_pc_u stk gaddr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks genvW gframeW wr_ok wr_refusedW.
Proof.
  eapply UGzCompE.gz_comp_okEs with (cstack_of := cs) (client := gclientW) (errno_at := errno_atW)
    (errno_stack := es) (strerror_stack := ss).
  all: lazymatch goal with
       | |- context [write_spec_r] => exact WRITE_R
       | |- context [gfresh] => exact PICK
       | |- _ => guc_hyp
       end.
Qed.
End Stale.

End CompEWU.
