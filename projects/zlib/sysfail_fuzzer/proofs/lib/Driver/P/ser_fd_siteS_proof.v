(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS ZSerS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_kindsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ser_fd_raw_S.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Local Definition TSYS_IVS : Z * Z := (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent).

Local Lemma disjT_tsysS : forall W lo hi A n, wbelow W lo hi -> (A + n <= lo \/ hi <= A) ->
  (A + n <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent \/ TrampSysStmt.SYS_END AddrPS.d_fabsent <= A) ->
  disjoint_from (TSYS_IVS :: W) A n.
Proof.
  intros W lo hi A n WB H1 H2. unfold TSYS_IVS. cbn [disjoint_from]. split; [exact H2|]. eapply wbelow_disjoint; [exact WB| exact H1].
Qed.

Local Lemma outT_tsysS : forall W lo hi x, wbelow W lo hi -> (x < lo \/ hi <= x) ->
  ~ (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= x < TrampSysStmt.SYS_END AddrPS.d_fabsent) -> outside (TSYS_IVS :: W) x.
Proof.
  intros W lo hi x WB H1 H2. unfold TSYS_IVS. cbn [outside]. split; [exact H2|]. eapply wbelow_outside; [exact WB| exact H1].
Qed.

 
Local Ltac tsys_lia := unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.

Section TsysFramesS.
  Context {rc : runConstT}.

  Local Lemma arena_chain_frameTS : forall st L m m' W lo hi head ar LA,
    arena_chain psegsS m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch (TSYS_IVS :: W) m m' -> wmono psegsS m m' -> wbelow W lo hi -> ATOP <= lo ->
    arena_chain psegsS m' head ar LA.
  Proof using.
    intros st L m m' W lo hi head ar LA CH HP SUB MU WM WB CE. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia].
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Local Lemma scratch_ok_frameTS : forall st L m m' W lo hi (d : DS) LA,
    scratch_ok m d LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch (TSYS_IVS :: W) m m' -> wmono psegsS m m' -> wbelow W lo hi -> ATOP <= lo ->
    scratch_ok m' d LA.
  Proof using.
    intros st L m m' W lo hi d LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3) HP SUB MU WM WB CE.
    unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    pose proof ATOP_lo as AL.
    assert (BR : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrPS.img_lo \/ AddrPS.img_hi <= A)).
    { intros p A sz HIN. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ HIN)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia. }
    assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (BR _ _ _ I1) as B1. pose proof (BR _ _ _ I2) as B2. pose proof (BR _ _ _ I3) as B3. clear BR.
    split. { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SC| exact MU| exact WM|].
             cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. eapply disjT_tsysS; [exact WB| lia| tsys_lia]. }
    split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
             rewrite (zcs8192 j1). eapply disjT_tsysS; [exact WB| lia| tsys_lia]. }
    split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
             rewrite (zcs16384 j2). eapply disjT_tsysS; [exact WB| lia| tsys_lia]. }
    eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
    rewrite (zcs32768 j3). eapply disjT_tsysS; [exact WB| lia| tsys_lia].
  Qed.

  Local Lemma aef_cells_frameTS : forall m m' W lo hi (d : DS),
    aef_cells psegsS PAEF_BLOCK PAEF_EXT m d -> munch (TSYS_IVS :: W) m m' -> wmono psegsS m m' -> wbelow W lo hi -> AddrPS.img_hi <= lo ->
    aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d.
  Proof using.
    intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
      change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
      eapply disjT_tsysS; [exact WB| lia| tsys_lia].
  Qed.

  Local Lemma stdout_file_frameTS : forall m m' W lo hi so,
    stdout_file m so -> munch (TSYS_IVS :: W) m m' -> wmono psegsS m m' -> wbelow W lo hi -> AddrPS.img_hi <= lo -> stdout_file m' so.
  Proof using.
    intros m m' W lo hi so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM WB GT.
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]].
  Qed.

  Local Lemma stdout_ptr_cells_frameTS : forall m m' W lo hi,
    stdout_ptr_cells m -> munch (TSYS_IVS :: W) m m' -> wmono psegsS m m' -> wbelow W lo hi -> AddrPS.img_hi <= lo -> stdout_ptr_cells m'.
  Proof using.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]].
  Qed.

  Local Lemma prelro_cells0_frameTS : forall m m' W lo hi,
    prelro_cells0 m -> munch (TSYS_IVS :: W) m m' -> wbelow W lo hi -> AddrPS.img_hi <= lo -> prelro_cells0 m'.
  Proof using.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. eapply outT_tsysS; [exact WB| lia| tsys_lia].
  Qed.

  Local Lemma sbufs_cellsS_frameTS : forall m m' W lo hi,
    sbufs_cellsS m -> munch (TSYS_IVS :: W) m m' -> wmono psegsS m m' -> wbelow W lo hi -> AddrPS.img_hi <= lo -> sbufs_cellsS m'.
  Proof using.
    intros m m' W lo hi ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)) MU WM WB GT.
    unfold sbufs_cellsS. unfold S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN in *.
    split; [| split; [| split]].
    - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). eapply disjT_tsysS; [exact WB| lia| tsys_lia].
    - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). eapply disjT_tsysS; [exact WB| lia| tsys_lia].
    - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). eapply disjT_tsysS; [exact WB| lia| tsys_lia].
    - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). eapply disjT_tsysS; [exact WB| lia| tsys_lia].
  Qed.

  Local Lemma bytes_at_block_frameTS : forall st L m m' W lo hi b A bs,
    bytes_at psegsS m A bs -> RHEAP st L m -> blk_addr b <= A -> In b L -> A + zlength bs <= blk_addr b + blk_size b ->
    munch (TSYS_IVS :: W) m m' -> wbelow W lo hi -> ATOP <= lo ->
    bytes_at psegsS m' A bs.
  Proof using.
    intros st L m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & R5).
    eapply bytes_at_transport; [exact BA| exact MU|]. unfold zlength in END.
    eapply disjT_tsysS; [exact WB| lia| tsys_lia].
  Qed.
End TsysFramesS.

Section CloseFdS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.

  

  Local Lemma minvc_close_fdS : forall F (d : DS) st m m' W (c : vmc),
    sactx_ok F -> MemInvSc librep hp F d st m c ->
    munch (TSYS_IVS :: W) m m' -> wmono psegsS m m' -> wbelow W (ac_lo F) (ac_sp F + S_V_OFF) ->
    mem_inv psegsS m' -> stk psegsS m' (ac_lo F) (ac_sp F) ->
    TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys (d_t d)) ->
    MemInvSc librep hp F d st m' c.
  Proof using LR_FRAME_S.
    intros F d st m m' W c AOK MC MU WM WBV MI' ST' SYS'.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                    & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    assert (WB : wbelow W (ac_lo F) (ac_sp F + S_V_OFF + 648)) by (eapply wbelow_weaken; [exact WBV| lia| lia]).
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    exists LA, LBL.
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
             eapply disjT_tsysS; [exact WBV| right; lia| right; unfold TrampSysStmt.SYS_END, S_V_OFF; lia]. }
    split; [exact REL|]. split; [exact WF|].
    unfold S_V_OFF in *.
    split. { eapply (arena_chain_frameTS st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frameTS st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor.
             - unfold TSYS_IVS, rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [fst snd]. right. left. tsys_lia.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { apply (LR_FRAME_S m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : (0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a)) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
             unfold PDSL_STATICS in R. rewrite wa_unsigned by lia. eapply outT_tsysS; [exact WB| lia| tsys_lia]. }
    split; [eapply aef_cells_frameTS; [exact AEF| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frameTS; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frameTS st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frameTS st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply disjT_tsysS; [exact WB| cbn; lia| cbn; tsys_lia]]. }
    split; [eapply stdout_ptr_cells_frameTS; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frameTS; [exact UR| exact MU| exact WB| lia]|].
    split; [exact SYS'|].
    split; [eapply sbufs_cellsS_frameTS; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|]. split.
    2: { 

         lazymatch goal with
         | |- _ /\ _ =>
           destruct GZ as [GZ (saK & CK & AOKK)]; split; [exact GZ|]; exists saK; split; [| exact AOKK];
           eapply rw_cells_transport; [exact CK| exact MU| exact WM|];
           replace (Z.of_nat (Cells.cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
           unfold S_SC_ASTR; eapply disjT_tsysS; [exact WB| lia| tsys_lia]
         | _ => exact GZ
         end. }
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor.
    - unfold TSYS_IVS, RAUXV_CELL. cbn [fst snd]. tsys_lia.
    - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.
End CloseFdS.

Section SerFdS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis FD : TrampSysStmtS.tramp_sysm_fd_info_stmtS.

  Theorem ser_fd_siteS_gen : ser_fd_stmtS ZSerS.ser_fdS librep hp.
  Proof using LR_FRAME_S FD.
    unfold ser_fd_stmtS, ser_stmtS.
    intros F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in AAB, ALO.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
    assert (SE : stream = ZSerS.ser_fdS (d_t d) n) by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; reflexivity).
    subst stream.
    unfold wz in *. unfold PS_cells0S in S0. unfold K_FD.
    epose proof (ser_fd_raw_S.dsl_ser_fd_specS FD (ac_sp F) (ac_lo F) (ac_sp F + S_S_OFF) n [] (d_t d) m FR fc) as SPEC.
    eapply evt_mono.
    { eapply SPEC;
        [ exact MEMI | exact ST | clear - ALO; lia | exact A16 | exact RAE
        | clear - CE AL; lia
        | unfold RATP; rewrite unsigned_lit by lia; lia
        | unfold RATP; rewrite unsigned_lit by lia; clear - CE AL; lia
        | clear - A16; unfold S_S_OFF; Z.div_mod_to_equations; lia | clear - CE ALO AL; unfold S_S_OFF; lia
        | clear - AAB AB47; unfold S_S_OFF; lia | clear; unfold S_S_OFF; lia
        | exact S0 | exact SYS ]. }
    intros ms' PO.
    destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & SYS' & SC').
    cbn [app] in SC'.
    set (W := [(ac_sp F - 80, ac_sp F); (ac_sp F + S_S_OFF, ac_sp F + S_S_OFF + 20)]) in *.
    assert (WBV : wbelow W (ac_lo F) (ac_sp F + S_V_OFF)) by (subst W; unfold S_S_OFF, S_V_OFF; repeat constructor; cbn; lia).
    assert (MUT : munch (TSYS_IVS :: W) m m').
    { eapply munch_weaken; [| exact MU]. unfold sub_fp, TSYS_IVS. subst W. cbn [outside]. tauto. }
    assert (MC' : MemInvSc librep hp F d s m' c).
    { eapply (minvc_close_fdS librep hp LR_FRAME_S F d s m m' W c); [exact AOK| exact MC| exact MUT| exact WM| exact WBV| exact MI'| exact ST'| exact SYS']. }
    unfold ser_postS. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|]. split; [exists c; exact MC'|].
    split; [unfold PS_cellsNS, wz; cbv zeta; exact SC'|].
    

    intros a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn [outside].
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; unfold winVS, winTRS in *.
    - refine (conj _ (conj _ (conj _ I))); unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
    - destruct HC as (b & Hb & Hr).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & R5).
      refine (conj _ (conj _ (conj _ I))); unfold S_S_OFF, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
    - unfold GLOBALS_TOP in HC. refine (conj _ (conj _ (conj _ I))); [unfold S_S_OFF; lia| | unfold S_S_OFF; lia].
      intros X. apply NU. left. unfold PLIB_W_LO, PLIB_W_HI. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in X. lia.
  Qed.
End SerFdS.
