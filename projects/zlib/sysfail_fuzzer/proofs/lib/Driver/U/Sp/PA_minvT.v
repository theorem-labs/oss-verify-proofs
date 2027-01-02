(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition TSYS_IV : Z * Z := (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent).

Lemma disjT_tsys : forall W lo hi A n, wbelow W lo hi -> (A + n <= lo \/ hi <= A) ->
  (A + n <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent \/ TrampSysStmt.SYS_END AddrUS.d_fabsent <= A) ->
  disjoint_from (TSYS_IV :: W) A n.
Proof.
  intros W lo hi A n WB H1 H2. unfold TSYS_IV. cbn [disjoint_from]. split; [exact H2|]. eapply wbelow_disjoint; [exact WB| exact H1].
Qed.

Lemma outT_tsys : forall W lo hi x, wbelow W lo hi -> (x < lo \/ hi <= x) ->
  ~ (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= x < TrampSysStmt.SYS_END AddrUS.d_fabsent) -> outside (TSYS_IV :: W) x.
Proof.
  intros W lo hi x WB H1 H2. unfold TSYS_IV. cbn [outside]. split; [exact H2|]. eapply wbelow_outside; [exact WB| exact H1].
Qed.

 
Ltac tsys_lia := unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.

Section TsysFrames.
  Context {rc : runConstT}.

  Lemma arena_chain_frameT : forall st L m m' W lo hi head ar LA,
    arena_chain psegsUS m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch (TSYS_IV :: W) m m' -> wmono psegsUS m m' -> wbelow W lo hi -> ATOP <= lo ->
    arena_chain psegsUS m' head ar LA.
  Proof using.
    intros st L m m' W lo hi head ar LA CH HP SUB MU WM WB CE. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia].
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma scratch_ok_frameT : forall st L m m' W lo hi (d d' : DS) LA,
    scratch_ok m d LA -> d_t d' = d_t d -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch (TSYS_IV :: W) m m' -> wmono psegsUS m m' -> wbelow W lo hi -> ATOP <= lo ->
    scratch_ok m' d' LA.
  Proof using.
    intros st L m m' W lo hi d d' LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3) ET HP SUB MU WM WB CE.
    unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    pose proof ATOP_lo as AL.
    assert (BR : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrUS.img_lo \/ AddrUS.img_hi <= A)).
    { intros p A sz HIN. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ HIN)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia. }
    assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (BR _ _ _ I1) as B1. pose proof (BR _ _ _ I2) as B2. pose proof (BR _ _ _ I3) as B3. clear BR.
    split. { unfold PDSL_STATICS in *. eapply rw_cells_transport; [exact SC| exact MU| exact WM|].
             cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. eapply disjT_tsys; [exact WB| lia| tsys_lia]. }
    split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
             rewrite cells_size_CB1, Z_of_nat_8192. eapply disjT_tsys; [exact WB| lia| tsys_lia]. }
    split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
             rewrite cells_size_CB1, Z_of_nat_16384. eapply disjT_tsys; [exact WB| lia| tsys_lia]. }
    eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
    rewrite cells_size_CB1, Z_of_nat_32768. eapply disjT_tsys; [exact WB| lia| tsys_lia].
  Qed.

  Lemma aef_cells_frameT : forall m m' W lo hi (d : DS),
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> munch (TSYS_IV :: W) m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
  Proof using.
    intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
      change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
      eapply disjT_tsys; [exact WB| lia| tsys_lia].
  Qed.

  Lemma stdout_file_frameT : forall m m' W lo hi so,
    stdout_file m so -> munch (TSYS_IV :: W) m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> stdout_file m' so.
  Proof using.
    intros m m' W lo hi so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6) MU WM WB GT.
    exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
    - eapply rw_cells_transport; [exact F1| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact F3| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]].
  Qed.

  Lemma stdout_ptr_cells_frameT : forall m m' W lo hi,
    stdout_ptr_cells m -> munch (TSYS_IV :: W) m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> stdout_ptr_cells m'.
  Proof using.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]].
  Qed.

  Lemma prelro_cells0_frameT : forall m m' W lo hi,
    prelro_cells0 m -> munch (TSYS_IV :: W) m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> prelro_cells0 m'.
  Proof using.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. eapply outT_tsys; [exact WB| lia| tsys_lia].
  Qed.

  Lemma sbufs_cellsSU_frameT : forall m m' W lo hi,
    sbufs_cellsSU m -> munch (TSYS_IV :: W) m m' -> wmono psegsUS m m' -> wbelow W lo hi -> AddrUS.img_hi <= lo -> sbufs_cellsSU m'.
  Proof using.
    intros m m' W lo hi ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)) MU WM WB GT.
    unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
    split; [| split; [| split]].
    - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). eapply disjT_tsys; [exact WB| lia| tsys_lia].
    - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). eapply disjT_tsys; [exact WB| lia| tsys_lia].
    - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). eapply disjT_tsys; [exact WB| lia| tsys_lia].
    - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). eapply disjT_tsys; [exact WB| lia| tsys_lia].
  Qed.

  Lemma bytes_at_block_frameT : forall st L m m' W lo hi b A bs,
    bytes_at psegsUS m A bs -> RHEAP st L m -> blk_addr b <= A -> In b L -> A + zlength bs <= blk_addr b + blk_size b ->
    munch (TSYS_IV :: W) m m' -> wbelow W lo hi -> ATOP <= lo ->
    bytes_at psegsUS m' A bs.
  Proof using.
    intros st L m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & R5).
    eapply bytes_at_transport; [exact BA| exact MU|]. unfold zlength in END.
    eapply disjT_tsys; [exact WB| lia| tsys_lia].
  Qed.
End TsysFrames.

Section AMinvT.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.

  

  Lemma minvc_step_tsys : forall F (d d' : DS) st m m' W (c c' : vmc),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    munch (TSYS_IV :: W) m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d')) ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->
    MemInvSUc librep hp F d' st m' c'.
  Proof using LR_FRAME_S LR_VM.
    intros F d d' st m m' W c c' AOK MC MU WM WB MI' ST' SYS' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB
                    & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    exists LA, LBL.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frameT st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frameT st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact ET| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. constructor.
             - unfold TSYS_IV, rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [fst snd]. right. left. tsys_lia.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split; [exact CB|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME_S m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : (0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
             unfold PDSL_STATICS in R. rewrite wa_unsigned by lia. eapply outT_tsys; [exact WB| lia| tsys_lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frameT; [exact AEF| exact MU| exact WM| exact WB| lia]. }
    split; [eapply stdout_file_frameT; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { rewrite EP. eapply (bytes_at_block_frameT st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frameT st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply disjT_tsys; [exact WB| cbn; lia| cbn; tsys_lia]]. }
    split; [eapply stdout_ptr_cells_frameT; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frameT; [exact UR| exact MU| exact WB| lia]|].
    split; [exact SYS'|].
    split; [eapply sbufs_cellsSU_frameT; [exact SB| exact MU| exact WM| exact WB| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. constructor.
             - assert (AA : ATOP <= ac_ab F) by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
               unfold TSYS_IV, RAUXV_CELL. cbn [fst snd]. tsys_lia.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia. }
    first [ rewrite EH, EST; exact G23
          | split; [ rewrite EH, EST; exact G23
                   | destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
                     unfold SU_SC_ASTR in CK |- *; eapply rw_cells_transport; [exact CK| exact MU| exact WM|];
                     replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
                     eapply disjT_tsys; [exact WB| lia| tsys_lia] ] ].
  Qed.
End AMinvT.
