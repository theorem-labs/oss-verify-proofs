(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzCloseM GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzCloseCalleeAt.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable f_gz_error : Z.
  Variable GZERROR_STACK_S : Z.
  Variable gz_ptr_ok : Z -> Prop.

  #[local] Abbreviation cpre := (GzCallP.gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation ids_listed := (GzCloseCalleeS.ids_listed bmapS).
  #[local] Abbreviation msg_frees := GzCloseCalleeS.msg_frees.
  #[local] Abbreviation callee_post :=
    (GzCloseCalleeS.callee_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS).

   
  Definition gz_error_null_spec_zS_stmt_at (T : Z) : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p ma : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> gz_ptr_ok p -> bv_unsigned a1 = 0 -> bv_unsigned a2 = 0 ->
      rw_cells psegsS m (p + 120) [c4 (gz_err g)] ->
      - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
      rw_cells psegsS m (p + 128) [c8 ma] ->
      msg_ok psegsS m (bmapS (DState.d_blocks d) LBL) g ma ->
      (exists kS : block, In kS LBL /\ blk_addr kS = p /\ 248 <= blk_size kS) ->
      (forall (b : N) (s : list Z) (k : block), gz_msg g = GzMsg b s -> bmapS (DState.d_blocks d) LBL b = Some k ->
         blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) ->
      ids_listed d LBL (msg_frees g) ->
      cpre GZERROR_STACK_S T m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
        (callee_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B m d
           (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) (msg_frees g)
           (fun m' => rw_cells psegsS m' (p + 120) [c4 0] /\ rw_cells psegsS m' (p + 128) [c8 0]))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 f_gz_error) fc None m (seg_rom psegsS)).

   
  Lemma gz_error_null_at_ticks :
    gz_error_null_spec_zS_stmt_at GzOpenS.GZERROR_TICKS
    <-> @GzCloseCalleeS.gz_error_null_spec_zS_stmt rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
          prelro0S bmapS f_gz_error GZERROR_STACK_S gz_ptr_ok.
  Proof. split; intros H; exact H. Qed.
End GzCloseCalleeAt.
