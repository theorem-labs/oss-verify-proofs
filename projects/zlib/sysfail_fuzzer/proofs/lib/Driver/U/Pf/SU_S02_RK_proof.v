(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc EquivShared.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import F_memset AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzTsysLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 dsl_zalloc_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require dsl_zalloc_walkE_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP.Sp Require PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame ArmStmtSU SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S02_R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_S02_R_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S02_RK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FrRepSUK.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  Hypothesis MALLOCE : RMallocE.rmalloc_stmt_e.
  Hypothesis SYSM_RESET : TrampSysStmtSU.tramp_sysm_resetSU_stmt.
  #[local] Abbreviation mem := (word -> option byte).
  Lemma cb_sizeRSUK : forall n bs, Z.of_nat (cells_size [CB n bs]) = Z.of_nat n.
  Proof using. intros n bs. cbn [cells_size csize fold_right]. rewrite ?Nat.add_0_r. reflexivity. Qed.
  Lemma of_nat_40001RSUK : Z.of_nat 40001 = 40001. Proof using. vm_compute. reflexivity. Qed.
  Ltac dvcbnSUK :=
    cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
         d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
         d_nbits d_sched32 d_alloc_n d_t
         sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
         sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
         sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
         app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
         mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
         set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd].
  Ltac dvcbnSU_inK H :=
    cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
         d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
         d_nbits d_sched32 d_alloc_n d_t
         sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
         sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
         sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t hclr
         app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len mv_repeats mv_terse mv_step_max
         mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed mv_alloc_base mv_out_bytes
         mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch
         set_pc set_op_off set_fe set_hdr set_bits set_h set_arena set_out set_rng fst snd] in H.
  Ltac sbFK := lazymatch goal with H : AddrUS.img_hi + 65536 <= _ |- _ => clear - H end.
  Ltac dsjFK := cbn [disjoint_from]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, PDSL_STATICS; cbn; sbFK; lia.
  Ltac crngFK := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST;
                right; left; cbn; sbFK; lia.
  Ltac nwinFK := unfold r3_winSU, vwin_al, PDSL_STATICS; cbn; sbFK; intros; lia.
  Ltac stkFK := left; sbFK; lia.

  Lemma frag_R_keep_proofSU : frag_R_keep_stmtSU zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
  Proof.
    unfold frag_R_keep_stmtSU. intros F K d st m s sv rep s10v x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x25 x27 x28 x29 x30 x31 FR fc
      SP RH SPR SL DP DCF DA VMWF RR FRM.
    pose proof RH as RHc.
    destruct RH as ((vjunk & VJ & VJS) & (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC) & HP
                    & (XAE & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB & BRK & MEMI & ST & AUX)).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    pose proof XAE as (AEF1 & AEF2 & AEF3 & rest & LR & AEF4).
    pose proof (vw_alloc_n _ VMWF) as AN. cbv delta [fresh_dstate] in AN. dvcbnSU_inK AN.
    pose proof (pconst_ok_ofSU F K s SP SL R1 R4) as KOK.
    pose proof KOK as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    assert (SPBIG : AddrUS.img_hi + 65536 <= ac_sp F) by lia.
    unfold hregsSU, lregsSU, wz in *.

    unfold rinitD. apply PSpMD.implM_getD. apply PSpMD.implMD_put_bind.
    set (dF := fresh_dstate _ _ _ _ _ _ _ _ _ _ _ _) in VMWF |- *.
    cbn [dtD_begin zlib_targetSP zlib_targetS zlib_targetS_e].

    apply PSpMD.implM_prefix.
    replace (Z_to_bv 64 (ac_cfg F)) with (Z_to_bv 64 (pk_cfg (ac_k F))) by (rewrite KCF; reflexivity).
    eapply (tr_RpreSU _ (ac_sp F) rep (d_alloc_n d) (ps_af s) s10v (ac_k F) vjunk armed far pad1 pad2 (repeat (Z_to_bv 8 0) 48)
                      (Z_to_bv 64 (d_sched32 d)) m FR fc);
      [lia| lia| exact A16| exact RR| lia| exact KOK| exact L1| exact L2| apply repeat_length| exact AR| rewrite FAR; lia
      | exact BD| exact VJ| exact VJS| exact STC| exact AEF2| exact MEMI|].
    intros m1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V1 BD1 STC1 AEF1' MU1 WM1 MI1. apply evt_done.
    assert (HP1 : RHEAP st (ac_lb F) m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia|].
      constructor; [right; left; unfold PDSL_STATICS, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]. }
    assert (AUX1 : rauxv_ok m1 (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]. unfold PDSL_STATICS, RAUXV_CELL.
      constructor; [cbn; lia| constructor; [cbn; lia| constructor]]. }
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]).
    assert (ERR1 : rw_cells psegsUS m1 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { unfold RERRNO in *. eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]. }

    eapply PSpMD.implM_post_evt.
    { eapply (tr_R3SU MALLOCE (ac_sp F) (ac_lo F) (ac_ab F) rep (d_alloc_n d) (ac_k F) dF st (ac_lb F) armed far pad1 pad2 m1 FR fc
                      (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
        [lia| lia| exact A16| exact KOK| lia| reflexivity| exact V1| exact STC1| exact HP1| exact AUX1| exact ST1| exact CE| lia
        | unfold ZALLOC_STACK, RMALLOC_STACK; lia| exact ERR1| exact MI1| exact FRM| unfold RMallocE.rbrk_untried; exact BRK]. }
    cbv beta. intros [[] d''] st' ms' PO. unfold tr_R3_postSU in PO. cbn [snd] in PO.
    destruct PO as (p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & z1 & z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31
                    & m' & ED & -> & V' & BR1 & BR2 & BR3 & BR4 & HP' & BLK1 & BLK2 & BLK3 & BLK4 & STC' & MI' & ST' & ERR' & AUX' & SOE & NU' & ZP).
    pose proof BR1 as (B1a & _ & _ & B1d & B1e). pose proof BR2 as (B2a & _ & _ & B2d & B2e).
    pose proof BR3 as (B3a & _ & _ & B3d & B3e). pose proof BR4 as (B4a & _ & _ & B4d & B4e).

    assert (T : forall A cs, rw_cells psegsUS m A cs ->
              disjoint_from [(ac_sp F + 432, ac_sp F + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ r3_winSU (ac_sp F) a) ->
              rw_cells psegsUS m' A cs).
    { intros A cs H D R NX. eapply rpres_rw_cells; [exact ZP| | exact R| exact NX]. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| exact D]. }

    assert (SYS' : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d))).
    { eapply sys_cells_rpresSU; [exact ZP| unfold r3_winSU, vwin_al, PDSL_STATICS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; sbFK; intros; lia|].
      eapply sys_cells_munchSU; [exact SYS| exact MU1| exact WM1| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, PDSL_STATICS; cbn; sbFK; lia]. }
    assert (SPRE : TrampSysStmt.sys_pre psegsUS AddrUS.d_fabsent 16 m' (DslZlibS.zt_sys (d_t d)) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 RATP) (ac_lo F)).
    { unfold TrampSysStmt.sys_pre. rewrite !unsigned_lit by (unfold RATP; lia).
      split; [exact SYS'|]. split; [exact ST'|]. split; [lia|]. split; [exact MI'|].
      split; [left; unfold TrampSysStmt.SYS_END; sbFK; lia| unfold RATP; lia]. }
    pose proof SYSM_RESET as SR. unfold TrampSysStmtSU.tramp_sysm_resetSU_stmt, TrampSysStmt.tramp_sysm_reset_stmt, TrampSysStmt.entry_ms in SR.
    unfold slregsSU. zstep.
    eapply evt_cut; [eapply SR; exact SPRE|]. clear SR.
    cbv beta. intros ms5 (r5 & PO5). unfold TrampSysStmt.sys_post in PO5.
    destruct PO5 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & m5 & -> & MU5 & WM5 & MI5 & ST5 & SYS5).
    rewrite app_nil_r, !unsigned_lit in MU5 by lia. rewrite unsigned_lit in ST5 by lia.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x230)))) with (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x230)))
      by (symmetry; apply ret_pc_even; [lia| reflexivity]).

    assert (TT : forall A cs, rw_cells psegsUS m A cs ->
              disjoint_from [(ac_sp F + 432, ac_sp F + 1080); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ r3_winSU (ac_sp F) a) ->
              disjoint_from [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] A (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m5 A cs).
    { intros A cs H D R NX D5. eapply rw_cells_transport; [apply T; assumption| exact MU5| exact WM5| exact D5]. }
    assert (T5 : forall A cs, rw_cells psegsUS m' A cs ->
              disjoint_from [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] A (Z.of_nat (cells_size cs)) ->
              rw_cells psegsUS m5 A cs).
    { intros A cs H D5. eapply rw_cells_transport; [exact H| exact MU5| exact WM5| exact D5]. }
    assert (V5 : VATU m5 (ac_sp F + 432) (set_arena (fresh_vmcSU (ac_k F) (d_alloc_n d)) A4 LIVE4SU)).
    { eapply vat_transportSU; [exact V'| exact MU5| exact WM5| unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; sbFK; lia]. }
    assert (HP5 : RHEAP st' ((p4, A4, 32784) :: (p3, A3, 32784) :: (p2, A2, 16400) :: (p1, A1, 8208) :: ac_lb F) m5).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP'| exact MU5| exact WM5|].
      constructor; [left; cbn; lia| constructor; [apply GzTsysLawsU.tsys_sys_write_ok| constructor]]. }
    assert (AUX5 : rauxv_ok m5 (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX'| exact MU5| exact WM5|]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RAUXV_CELL.
      constructor; [cbn; lia| constructor; [cbn; lia| constructor]]. }
    assert (D5B : forall A n, rblock_range A n -> disjoint_from [(ac_sp F - 16, ac_sp F); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] A n).
    { intros A n (BA & _ & BN & BT & BL). cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. clear - BA BN BT BL CE ALO AL. lia. }
    assert (BLK1' : rw_cells psegsUS m5 A1 (BCSU 0 8208)) by (apply T5; [exact BLK1| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR1]).
    assert (BLK2' : rw_cells psegsUS m5 A2 (BCSU A1 16400)) by (apply T5; [exact BLK2| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR2]).
    assert (BLK3' : rw_cells psegsUS m5 A3 (BCSU A2 32784)) by (apply T5; [exact BLK3| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR3]).
    assert (BLK4' : rw_cells psegsUS m5 A4 (BCSU A3 32784)) by (apply T5; [exact BLK4| unfold BCSU; rewrite blk_cells_sizeSU by lia; apply D5B; exact BR4]).
    clear BLK1 BLK2 BLK3 BLK4. rename BLK1' into BLK1. rename BLK2' into BLK2. rename BLK3' into BLK3. rename BLK4' into BLK4.
    assert (STC5 : rw_cells psegsUS m5 PDSL_STATICS (statics_cells armed far pad1 pad2 (A1 + 16) (A2 + 16) (A3 + 16) (A4 + 16) (repeat (Z_to_bv 8 0) 48))).
    { apply T5; [exact STC'| unfold statics_cells; dsjFK]. }
    assert (ERR5 : rw_cells psegsUS m5 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { apply T5; [exact ERR'| unfold RERRNO; dsjFK]. }
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.

    assert (TB : forall A bs, bytes_at psegsUS m A bs -> blk_addr (ac_buf F) <= A -> A + zlength bs <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegsUS m5 A bs).
    { intros A bs H LO HI. unfold zlength in HI. clear - H LO HI MU1 MU5 ZP INB R1 R4 R5 CE ALO AL.
      eapply bytes_at_transport; [| exact MU5| cbn [disjoint_from]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      eapply rpres_bytes_at; [exact ZP| | |].
      - eapply bytes_at_transport; [exact H| exact MU1| cbn; lia].
      - right; right. exists (ac_buf F). split; [exact INB| lia].
      - unfold r3_winSU, vwin_al, PDSL_STATICS; cbn; intros; lia. }

    assert (PRL5 : prelro_cells0 m5).
    { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. clear - Ha UR MU1 ZP MU5 SPBIG CE ALO AL.
      rewrite MU5; [| unfold wz; rewrite unsigned_lit by lia; apply outside2SU; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia].
      eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| unfold r3_winSU, vwin_al, PDSL_STATICS; cbn; lia|].
      rewrite <- (UR a Ha). apply MU1. unfold wz. rewrite unsigned_lit by lia. cbn. lia. }
    assert (SB5 : sbufs_cellsSU m5).
    { eapply sbufs_munchSU; [| exact MU5| exact WM5| unfold PDSL_STATICS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; cbn; sbFK; lia].
      eapply sbufs_rpresSU; [exact ZP| unfold r3_winSU, vwin_al, PDSL_STATICS; sbFK; intros; lia|].
      eapply sbufs_munchSU; [exact SB| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; sbFK; lia]. }

    assert (PRS : presSU F (winSpSU F) m m5)
      by exact (presSU_frR F st st' [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] m m1 m' m5 HP HP1 HP' CE ALO MU1 WM1 ZP MU5 WM5).
    assert (KEEPA : astr_okSU m -> astr_okSU m5).
    { intros (saK & B3K & AOKK). exists saK. split; [| exact AOKK].
      pose proof (TT _ _ B3K) as TA. rewrite (cb_sizeRSUK 40001 saK), of_nat_40001RSUK in TA.
      apply TA; [unfold SU_SC_ASTR; dsjFK| unfold SU_SC_ASTR; crngFK| unfold SU_SC_ASTR; nwinFK| unfold SU_SC_ASTR; dsjFK]. }

    assert (SPV : sprivSU F s sv m5).
    { unfold sprivSU, SUCONSTS in *. unfold SU_S_OFF, SU_SAVES_OFF, SU_BAND_OFF in *.
      split; [| split; [| split]].
      - exists scr; apply (TT _ _ SCR); [dsjFK| stkFK| nwinFK| dsjFK].
      - apply (TT _ _ BD); [unfold const_cellsSU; dsjFK| stkFK| unfold const_cellsSU; nwinFK| unfold const_cellsSU; dsjFK].
      - exists line; apply (TT _ _ LINE); [dsjFK| stkFK| nwinFK| dsjFK].
      - apply (TT _ _ SAV); [unfold sv_cellsSU, saves_cells; dsjFK| stkFK| unfold sv_cellsSU, saves_cells; nwinFK| unfold sv_cellsSU, saves_cells; dsjFK]. }

    assert (BG : BegunPSU hp F (begun_dSU dF p1 p2 p3 p4) st' m5).
    { exists (set_arena (fresh_vmcSU (ac_k F) (d_alloc_n d)) A4 LIVE4SU), [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)],
             armed, far, pad1, pad2, p1, p2, p3, p4, A1, A2, A3, A4.
      split; [exact V5|].
      split. { unfold begun_dSU, zgrant; subst dF; cbv delta [fresh_dstate]; dvcbnSUK.
               unfold vm_rel, fresh_vmcSU; dvcbnSUK. rewrite ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8.
               assert (SEED : seed_of (nth 1 (k_cfg K) 0) = pk_seed (ac_k F)).
               { rewrite N9. apply seed_of_SU. destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
                 exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
               rewrite SEED.
               repeat (split; [first [reflexivity| unfold DSL_NONE; reflexivity| unfold SU_FNV_BASIS, fnv_basis; reflexivity| exact (hs_rel_empty16SU hp LR_HP_NONE)]|]).
               reflexivity. }
      split; [exact (begun_wfSU dF p1 p2 p3 p4 VMWF eq_refl)|].
      unfold begun_dSU, zgrant. subst dF. cbv delta [fresh_dstate]. dvcbnSUK.
      split. {
        unfold BCSU in BLK1, BLK2, BLK3, BLK4; change (8208 - 16) with 8192 in BLK1; change (16400 - 16) with 16384 in BLK2; change (32784 - 16) with 32768 in BLK3, BLK4.
        apply (proj1 (rw_cells_app psegsUS m5 A4 [C8 (Z_to_bv 64 A3); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK4.
        apply (proj1 (rw_cells_app psegsUS m5 A3 [C8 (Z_to_bv 64 A2); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK3.
        apply (proj1 (rw_cells_app psegsUS m5 A2 [C8 (Z_to_bv 64 A1); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])) in BLK2.
        apply (proj1 (rw_cells_app psegsUS m5 A1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])) in BLK1.
        destruct BLK1 as [H1 _]; destruct BLK2 as [H2 _]; destruct BLK3 as [H3 _]; destruct BLK4 as [H4 _].
        cbn; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A3; split; [exact H4|].
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A2; split; [exact H3|].
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A1; split; [exact H2|].
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists 0; split; [exact H1|]; reflexivity. }
      split; [reflexivity|]. split; [reflexivity|].
      split. { eapply RHEAP_perm; [exact HP5|].
               apply (Permutation_app_comm [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (ac_lb F)). }
      assert (SPLIT : forall A x y n, 0 <= n -> rw_cells psegsUS m5 A [C8 x; C8 y; CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
                      rw_cells psegsUS m5 (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).
      { intros A x y n N0 H. apply (proj1 (rw_cells_app psegsUS m5 A [C8 x; C8 y] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in H.
        destruct H as [_ H]. cbn [cells_size csize Nat.add] in H. replace (A + Z.of_nat 16) with (A + 16) in H by lia. exact H. }
      unfold BCSU in BLK1, BLK2, BLK3, BLK4. change (8208 - 16) with 8192 in BLK1. change (16400 - 16) with 16384 in BLK2.
      change (32784 - 16) with 32768 in BLK3, BLK4.
      split; [apply (SPLIT _ _ _ 8192 ltac:(lia) BLK1)|]. split; [apply (SPLIT _ _ _ 16384 ltac:(lia) BLK2)|].
      split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK3)|]. split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK4)|].
      split; [exact AR|]. split; [exact FAR|]. split; [exact L1|]. split; [exact L2|]. split; [unfold PDSL_STATICS; exact STC5|].

      eapply (basePSU_frR F d _ st st' m m5 SPBIG TT TB (proj2 (proj2 (proj2 RHc))));
        [reflexivity| reflexivity| symmetry; exact DCF| symmetry; exact DP| reflexivity| reflexivity| exact SOE| exact ERR5| exact PRL5
        | exact SYS5| exact SB5| unfold RMallocE.rbrk_untried in NU'; exact NU'| exact MI5| exact ST5| exact AUX5]. }

    unfold fresh_vmcSU in V5. vat_open V5.
    zstep. zstep. zstep.
    rewrite <- N4. rewrite ED.
    destruct (Z.ltb_spec 0 (pk_pay_len (ac_k F))) as [PLp|PL0].
    - br_f Br. clear Br. apply evt_done.
      do 17 eexists. exists FR, fc, m5.
      split; [try rewrite (proj2 (Z.ltb_lt _ _) PLp); unfold SU_LOOP_HEAD, KLink.wz; reflexivity|].
      split; [exact FRM|]. split; [exact BG|]. split; [exact SPV|]. exact (conj PRS KEEPA).
    - br_t Br. clear Br. apply evt_done.
      do 17 eexists. exists FR, fc, m5.
      split; [try rewrite (proj2 (Z.ltb_ge _ _) PL0); unfold SU_TD_HEAD, KLink.wz; reflexivity|].
      split; [exact FRM|]. split; [exact BG|]. split; [exact SPV|]. exact (conj PRS KEEPA).
  Qed.
End FrRepSUK.
