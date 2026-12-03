(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import HclearListS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS P_fr_td LR_FD_RANGE_lawS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS hget0_siteS hgetN_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A34_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A34.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Definition FMT_closeS : list Z := str "fd_close fd=%d rc=%d err=%d" ++ [10; 0].
Definition close_lineS (fd r e : Z) : list Z :=
  s"fd_close fd=" ++ sdecZ fd ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e ++ [10].
Lemma line_closeS : forall fd r e, -2^31 <= fd < 2^31 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  renders FMT_closeS [PA_i fd; PA_i r; PA_i e] (close_lineS fd r e).
Proof. intros fd r e R1 R2 R3. unfold FMT_closeS, close_lineS. pp_line. Qed.
Lemma close_lineS_len : forall fd r e, 1 <= zlength (close_lineS fd r e) <= 239.
Proof.
  intros fd r e. unfold close_lineS, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length fd) as L1. pose proof (PA_model.sdecZ_length r) as L2.
  pose proof (PA_model.sdecZ_length e) as L3. cbv delta [DslBytes.byte] in L1, L2, L3.
  generalize dependent (sdecZ fd). generalize dependent (sdecZ r). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma close_lineS_bytes : forall fd r e, Forall (fun ch => 0 <= ch < 256) (close_lineS fd r e).
Proof.
  intros. unfold close_lineS.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
 
 
 
Lemma close_re : forall s fd r e s', SysState.sysm_close s 0 fd = (r, e, s') ->
  (r = 0 /\ e = 0) \/ (r = -1 /\ e = SysState.EBADF).
Proof.
  intros s fd r e s' H. unfold SysState.sysm_close in H.
  destruct (SysState.desc_of s fd); injection H as <- <- _; auto.
Qed.

 
Lemma zle_split : forall a b v, 0 <= v ->
  Z_to_le_bytes (a + b) v = Z_to_le_bytes a v ++ Z_to_le_bytes b (Z.shiftr v (8 * Z.of_nat a)).
Proof.
  induction a as [|a IH]; intros b v Hv.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite IH by (apply Z.shiftr_nonneg; lia). rewrite Z.shiftr_shiftr by lia.
    replace (8 * Z.of_nat (S a)) with (8 + 8 * Z.of_nat a) by lia. reflexivity.
Qed.

 
Lemma c8_c4c4 : forall (m : word -> option byte) A n, 0 <= n < 2^32 ->
  rw_cells psegsS m A [C8 (Z_to_bv 64 n)] -> rw_cells psegsS m A [C4 (Z_to_bv 64 n); C4 (Z_to_bv 64 0)].
Proof.
  intros m A n R [[Hwf Hb] Hw]. split; [split|].
  - cbn. tauto.
  - cbn [cells_bytes cbytes] in *. rewrite app_nil_r in *. rewrite !le4_Z_to_bv. rewrite le8_Z_to_bv in Hb.
    replace (Z_to_le_bytes 8 n) with (Z_to_le_bytes 4 n ++ Z_to_le_bytes 4 0) in Hb; [exact Hb|].
    change 8%nat with (4 + 4)%nat. rewrite zle_split by lia. f_equal. f_equal.
    rewrite Z.shiftr_div_pow2 by lia. change (8 * Z.of_nat 4) with 32. symmetry. apply Z.div_small. lia.
  - cbn [cells_size csize] in *. exact Hw.
Qed.

 
Lemma mf_t : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mf_h : forall (d : DS) hs, d_pc d <= d_fe d -> mf 0 d (sd_h d hs).
Proof. intros d hs P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma vm_rel_t : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_t : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma zt_errno_same : forall (t : DslZlibS.zt) s',
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t s') (DslZlibS.zt_errno t) = DslZlibS.zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.
Lemma sd_h_same : forall (d : DS), sd_h d (d_h d) = d.
Proof. intros d. destruct d. reflexivity. Qed.

 
Lemma presS_of_munch_out34 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

 
Lemma stk_over_cells : forall (m m' : word -> option byte) lo hi A cs,
  stk psegsS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch [(A, A + Z.of_nat (cells_size cs))] m m' -> wmono psegsS m m' -> rw_cells psegsS m' A cs ->
  stk psegsS m' lo hi.
Proof.
  intros m m' lo hi A cs ST L H MU WM C.
  destruct (stk_split psegsS m lo A hi ST ltac:(lia)) as [S1 S23].
  destruct (stk_split psegsS m A (A + Z.of_nat (cells_size cs)) hi S23 ltac:(lia)) as [_ S3].
  assert (S1' : stk psegsS m' lo A)
    by (eapply (stk_transport_disjoint psegsS); [exact S1| exact MU| exact WM| cbn; split; [lia| exact I]]).
  assert (S3' : stk psegsS m' (A + Z.of_nat (cells_size cs)) hi)
    by (eapply (stk_transport_disjoint psegsS); [exact S3| exact MU| exact WM| cbn; split; [lia| exact I]]).
  pose proof (stk_of_rw_cells psegsS m' A cs C) as S2.
  exact (stk_merge psegsS m' lo A hi S1' (stk_merge psegsS m' A _ hi S2 S3' ltac:(lia)) ltac:(lia)).
Qed.

 
Definition ff_match (kind : Z) (same : DslZlibS.zobj -> bool) (e : handle DslZlibS.zobj) : bool :=
  (h_kind e =? kind) && (match h_p e with Some o => same o | None => false end).
Lemma forget_first_none : forall kind same hs,
  (forall j, (j < length hs)%nat -> ff_match kind same (nth j hs h_empty) = false) -> DslZlibS.forget_first kind same hs = hs.
Proof.
  intros kind same. induction hs as [|e hs IH]; intros H; [reflexivity|]. cbn [DslZlibS.forget_first].
  pose proof (H 0%nat ltac:(cbn; lia)) as H0. cbn [nth] in H0. unfold ff_match in H0. rewrite H0.
  f_equal. apply IH. intros j Hj. apply (H (S j)). cbn. lia.
Qed.
Lemma forget_first_at : forall kind same hs i, (i < length hs)%nat ->
  (forall j, (j < i)%nat -> ff_match kind same (nth j hs h_empty) = false) -> ff_match kind same (nth i hs h_empty) = true ->
  DslZlibS.forget_first kind same hs = set_nth i hs h_empty.
Proof.
  intros kind same. induction hs as [|e hs IH]; intros i L H Hi; [cbn in L; lia|].
  destruct i as [|i]; cbn [DslZlibS.forget_first set_nth].
  - cbn [nth] in Hi. unfold ff_match in Hi. rewrite Hi. reflexivity.
  - pose proof (H 0%nat ltac:(lia)) as H0. cbn [nth] in H0. unfold ff_match in H0. rewrite H0.
    f_equal. apply IH; [cbn in L; lia| |].
    + intros j Hj. apply (H (S j)). lia.
    + exact Hi.
Qed.

Section Arm34S.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis Z34S : zstepS 34%N = SysArmsS.op_fd_close ps_so set_so_ps.
  Hypothesis BK34S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 34%N.
  Hypothesis BKK34S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 34%N.
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis LR_CLEAR : LR_CLEAR_lawS librep.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis LR_FD : LR_FD_RANGE_lawS.LR_FD_RANGE_lawS librep.
  Hypothesis hgetN_siteS : hgetN_siteS.hgetN_siteS_stmt.

  Theorem fdclose_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 34%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GROOM _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((34 =? 27)%N) with false. change ((28 <=? 34)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z34S. unfold SysArmsS.op_fd_close.
    rewrite <- S_C_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
     
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
     
    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [112; 8; 112]%nat LOC ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB 112 ?b0 :: Cells.CB 8 ?b1 :: Cells.CB 112 ?b2 :: _) =>
      set (l0 := b0) in LS; set (j8 := b1) in LS; set (l2 := b2) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [Cells.CB 112 l0] 1 j8 [Cells.CB 112 l2] LS) as LS2. clear LS.
    cbn [zcells zjunks app map] in LS2.
    lazymatch type of LS2 with rw_cells _ _ _ (_ :: C8 ?w0 :: _) => set (u := w0) in LS2 end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS2) as [L0 LS3]. cbn [cells_size csize Nat.add] in LS3. clear LS2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS3) as [U0 L2]. cbn [cells_size csize Nat.add] in L2. clear LS3.
    replace (ac_sp F - 336 + Z.of_nat 112) with (ac_sp F - 336 + 112) in U0 by lia.
    replace (ac_sp F - 336 + Z.of_nat 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) in L2 by lia.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (s34_s0 _ (ac_sp F - 336) m FR fc u); [lia| lia| exact U0| exact MEMI|].
    intros m1 U1 MU1 WM1 MI1.
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cells m m1 _ _ (ac_sp F - 336 + 112) [C8 (Z_to_bv 64 0)]); [exact ST| lia| cbn; lia| | exact WM1| exact U1].
      cbn [cells_size csize]. replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact MU1. }
    assert (V1 : VAT psegsS m1 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V| exact MU1| exact WM1|].
      cbn [disjoint_from]. unfold S_V_OFF. split; [lia| exact I]. }
    assert (MC1 : MemInvSc librep hp F d st m1 c).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m1 [(ac_sp F - 336 + 112, ac_sp F - 336 + 120)] c c);
        try reflexivity;
        first [ exact AOK| exact MC| exact MU1| exact WM1| exact MI1| exact ST1| exact V1| exact REL| exact WF
              | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ]. }
    apply evt_done.
     
    eapply implMD_bind.
    { unfold hget0_siteS.S_DSL_HGET0 in *.
      eapply (hgetN_siteS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d st m1 c K_FD
                (ac_sp F - 336 + 112) (Z_to_bv 64 0));
        first [ exact AOK| exact MC1| exact U1| (cbn; tauto) | (unfold S_DS_FRAME, S_DS_SAVES_OFF; lia)
              | (match goal with |- ?G => idtac "S34_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y13 & y14 & y15 & y16 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S_C_RET_HGET) by (unfold S_C_RET_HGET; cbn; lia).
    unfold wz in *.
    assert (PCB : d_pc d <= hget0_siteS.hget0_pcS d <= d_fe d).
    { unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    set (d2 := sd_pc d (hget0_siteS.hget0_pcS d)) in *.
    set (c2 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
    assert (PC2 : d_pc d2 <= d_fe d2) by (unfold d2; destruct d; cbn in *; lia).
    assert (WH2 : forall A n, A + n <= ac_sp F - 336 + 112 \/ ac_sp F - 336 + 120 <= A -> 0 <= n -> A + n <= ac_sp F ->
                   disjoint_from [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 + 112, ac_sp F - 336 + 112 + 8)] A n).
    { intros A n H1 H2 H3. cbn [disjoint_from]. unfold S_V_OFF. split; [lia| split; [lia| exact I]]. }
    assert (SV2 : rw_cells psegsS m2 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsS); [exact SV| exact MU1| exact WM1|].
        cbn [disjoint_from]. rewrite cells_size_map_C8G, LSV. unfold S_DS_SAVES_OFF. split; [lia| exact I].
      - rewrite cells_size_map_C8G, LSV. apply WH2; unfold S_DS_SAVES_OFF; lia. }
    assert (L02 : rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 112 l0]).
    { eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2| apply WH2; cbn; lia].
      eapply (rw_cells_transport psegsS); [exact L0| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (L22 : rw_cells psegsS m2 (ac_sp F - 336 + 120) [Cells.CB 112 l2]).
    { eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2| apply WH2; cbn; lia].
      eapply (rw_cells_transport psegsS); [exact L2| exact MU1| exact WM1| cbn; split; [lia| exact I]]. }
    assert (PR012 : presS F (winArmS F) m m2).
    { eapply PA_fr_lib.presS_trans; [| exact PR2].
      apply (presS_of_munch_out34 F _ _ m m1 MU1 WM1). intros a Ha HC. cbn [outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - split; [| exact I]. destruct (Z_lt_le_dec a (ac_sp F - 336 + 120)) as [LT|GE]; [| lia].
        destruct (Z_lt_le_dec a (ac_sp F - 336 + 112)) as [LT'|GE']; [lia|].
        exfalso. apply H2. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        split; [lia| exact I].
      - split; [| exact I]. unfold PRELRO_LO, GLOBALS_TOP in H1. lia. }
    assert (MF2 : mf 0 d d2) by (apply mf_sd_pcG; exact PCB).
    destruct w as [[slot e]|].
    2: {  
      cbv iota. apply implMD_ret.
      apply s34_skip. apply evt_done.
      assert (LOC2 : exists loc', rw_cells psegsS m2 (ac_sp F - 336) [Cells.CB 232 loc']).
      { assert (X : rw_cells psegsS m2 (ac_sp F - 336) ([Cells.CB 112 l0] ++ [C8 (Z_to_bv 64 0)] ++ [Cells.CB 112 l2])).
        { apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact L02|]. cbn [cells_size csize Nat.add].
          apply (proj2 (rw_cells_app psegsS _ _ _ _)).
          replace (ac_sp F - 336 + Z.of_nat 112) with (ac_sp F - 336 + 112) by lia. split; [exact FOUND|].
          cbn [cells_size csize Nat.add]. replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact L22. }
        pose proof (rw_cells_merge psegsS m2 (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact X))) as Y.
        cbn [app cells_size csize Nat.add] in Y. eexists. exact Y. }
      destruct LOC2 as (loc' & LOC2).
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
      split; [eexists; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PR012|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    destruct FOUND as (SL & EE & HK & HPN & HPA & P0 & U2).
    cbn [fst] in A0R |- *.
    set (pv := hget0_siteS.hget0_a0S c (Some (slot, e))) in *.
    destruct (proj1 (MemInvSc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
    pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
    pose proof WF2 as WF20. destruct WF20 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL2 _ _ _ _ _].
    destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & KFD).
    assert (EN : nthN slot (d_h d2) h_empty = e) by (rewrite DH2; symmetry; exact EE).
    assert (EIN : In e (d_h d2)).
    { rewrite <- EN. rewrite nthN_nth. apply nth_In. rewrite WHL2. lia. }
    pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & _ & KFDe).
    destruct (proj1 KFDe HK) as (fd & HPF).
    pose proof (KFD slot fd SL ltac:(rewrite EN; exact HPF)) as (PSF & HNF).
    rewrite EN in HNF.
    assert (PV : pv = fd + 1) by (unfold pv, hget0_siteS.hget0_a0S; exact PSF).
    pose proof (LR_FD m2 d2 (pws c2) LA2 LBL2 slot fd LR2 ltac:(rewrite EN; exact HPF)) as FDR.
    unfold SysState.FD_BASE, SysState.NFD in FDR.
     
    rewrite HPF. cbv iota. rewrite HNF.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    destruct (SysState.sysm_close (DslZlibS.zt_sys (d_t d2)) 0 fd) as [[r e'] s'] eqn:CL.
    pose proof (close_re _ _ _ _ _ CL) as RE.
    assert (RR : r = 0 \/ r = -1) by (destruct RE as [[-> _]|[-> _]]; auto).
    assert (ER : 0 <= e' < 2^31) by (destruct RE as [[_ ->]|[_ ->]]; unfold SysState.EBADF; lia).
    assert (EEQ : (if r =? 0 then 0 else e') = e') by (destruct RE as [[-> ->]|[-> ->]]; reflexivity).
    apply PA_fr_lib.implMD_modify_bind.
    set (d3 := sd_t d2 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) s') e')).
    apply PA_fr_lib.implMD_modify_bind.
    set (d4 := sd_h d3 (DslZlibS.forget_fd fd (d_h d3))).
     
    pose proof (c8_c4c4 m2 (ac_sp F - 336 + 112) fd ltac:(lia) ltac:(rewrite <- HNF; exact U2)) as U2'.
    apply PA_fr_lib.implM_prefix'.
    eapply (s34_s1 _ (ac_sp F - 336) pv fd m2 FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) (Z_to_bv 64 0));
      [lia| lia| lia| lia| exact ERR2| exact U2'| exact MEMI2|].
    intros m3 E3 MU3 WM3 MI3.
    destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - 336) (ac_sp F) ST2 ltac:(lia)) as [STL2 STH2].
    assert (DE : forall A n, A + n <= RERRNO \/ RERRNO + 4 <= A -> disjoint_from [(RERRNO, RERRNO + 4)] A n).
    { intros A n H. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (STL3 : stk psegsS m3 (ac_lo F) (ac_sp F - 336)).
    { eapply (stk_transport_disjoint psegsS); [exact STL2| exact MU3| exact WM3|]. apply DE. unfold RERRNO. lia. }
    assert (SYS3 : TrampSysStmtS.sys_cells m3 (DslZlibS.zt_sys (d_t d2))).
    { eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsS _ m2 m3 MU3 WM3)| | exact SYS2].
      intros a Ha. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *. split; [lia| exact I]. }
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
    eapply evt_cut.
    { pose proof F_tramp_sysm_close.tramp_sysm_close_spec as G.
      unfold TrampSysStmt.tramp_sysm_close_stmt in G.
      specialize (G (Z_to_bv 64 S_C_RET_CLOSE) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 2) (Z_to_bv 64 fd) (Z_to_bv 64 K_FD)
                    (Z_to_bv 64 (ac_sp F - 336 + 112)) y13 y14 y15 y16 a7 (Z_to_bv 64 pv) (Z_to_bv 64 RERRNO)
                    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m3 (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 0) fd (ac_lo F)).
      change (bv_unsigned (Z_to_bv 64 0)) with 0 in G. rewrite CL in G. apply G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS3 (conj STL3 (conj _ (conj MI3 (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - unfold TrampSysStmt.errno_pre. rewrite EA, SPDR.
        refine (conj E3 (conj _ _)); unfold RERRNO, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
      - reflexivity.
      - lia. }
    cbv beta. intros ms4 (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4
                          & -> & MU4 & WM4 & MI4 & STK4 & SYS4 & ERR4).
    rewrite (ret_pc_even S_C_RET_CLOSE) by (unfold S_C_RET_CLOSE; cbn; lia).
    rewrite SPDR in MU4, STK4. rewrite EA in ERR4. unfold TrampSysStmt.errno_ivl in MU4. rewrite EA in MU4.
    pose proof (wmono_trans psegsS _ _ _ WM3 WM4) as WM34.
     
    assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
              outside [(ac_sp F - 336 - 16, ac_sp F - 336);
                       (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent);
                       (RERRNO, RERRNO + 4)] a).
    { intros a H1 H2. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch ([(ac_sp F - 336 - 16, ac_sp F - 336)] ++ minvc_sysS.sys_winS) m2 m4).
    { unfold minvc_sysS.sys_winS. cbn [app].
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU3) (munch_weaken _ _ _ _ _ MU4)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X3| exact I].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _).
        split; [lia| split; [exact X2| split; [exact X3| exact I]]]. }
    assert (STH4 : stk psegsS m4 (ac_sp F - 336) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STH2| exact MUc| exact WM34|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsS m4 (ac_lo F) (ac_sp F - 336) (ac_sp F) STK4 STH4 ltac:(lia)).
    assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V2| exact MUc| exact WM34|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LR4 : librep m4 d3 (pws c2) LA2 LBL2).
    { apply (LR_TSYS m2 m4 d2 d3 (pws c2) LA2 LBL2 s' e' LR2); try reflexivity; try (clear - ER; lia).
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
        unfold minvc_sysS.sys_winS. cbn [app].
        destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
        cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MC4 : MemInvSc librep hp F d3 st m4 c2).
    { eapply (minvc_sysS.minvc_sysS librep hp F d2 d3 st m2 m4 [(ac_sp F - 336 - 16, ac_sp F - 336)] c2 c2 LA2 LBL2 s'
                e' AOK NL2); try reflexivity.
      all: first [ exact MUc | exact WM34 | exact MI4 | exact ST4 | exact SYS4 | exact ERR4 | exact V4 | exact LR4
                 | exact (vm_rel_t hp _ _ d2 c2 _ REL2) | exact (vm_wf_t d2 _ WF2)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia) ]. }
     
    assert (U4 : rw_cells psegsS m4 (ac_sp F - 336 + 112) [C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0)]).
    { eapply (rw_cells_transport psegsS); [| exact MUc| exact WM34|].
      - exact U2'.
      - unfold minvc_sysS.sys_winS. cbn [disjoint_from app cells_size csize Nat.add].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (SV4 : rw_cells psegsS m4 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV2| exact MUc| exact WM34|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app]. rewrite cells_size_map_C8G, LSV.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_SAVES_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (L04 : rw_cells psegsS m4 (ac_sp F - 336) [Cells.CB 112 l0]).
    { eapply (rw_cells_transport psegsS); [exact L02| exact MUc| exact WM34|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app cells_size csize].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (L24 : rw_cells psegsS m4 (ac_sp F - 336 + 120) [Cells.CB 112 l2]).
    { eapply (rw_cells_transport psegsS); [exact L22| exact MUc| exact WM34|].
      unfold minvc_sysS.sys_winS. cbn [disjoint_from app cells_size csize].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (PR24 : presS F (winArmS F) m2 m4).
    { apply (presS_of_munch_out34 F _ _ m2 m4 MUc WM34). intros a Ha HC.
      unfold minvc_sysS.sys_winS. cbn [app].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_FRAME in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; lia.
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [unfold S_DS_FRAME; lia|]. split.
        + intros X. apply H2. unfold plib_wS. left.
          unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
        + split; [| exact I]. intros X. apply H2. unfold plib_wS. right; left. unfold ralloc_static. right; left. exact X. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (unfold d3; destruct d2; cbn in *; lia).
    assert (MF3 : mf 0 d2 d3) by (apply mf_t; exact PC2).
    assert (DH3 : d_h d3 = d_h d2) by (unfold d3; destruct d2; reflexivity).
    assert (PC4 : d_pc d4 <= d_fe d4) by (unfold d4; destruct d3; cbn in *; lia).
    assert (MF4 : mf (0 + (0 + 0)) d d4).
    { eapply mf_trans; [exact MF2| eapply mf_trans; [exact MF3| apply mf_h; exact PC3| lia| lia]| lia| lia]. }
    assert (OB4 : d_out_bytes d4 = d_out_bytes d) by (unfold d4, d3, d2; destruct d; reflexivity).
     
    assert (WFC : vmc_wf c2).
    { pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 ltac:(apply in_or_app; left; exact INB)) as BR.
      unfold rblock_range in BR.
      eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2); unfold zlength in *; try lia.
      - pose proof (PA_fr_lib.arena_head_range st _ m2 _ _ _ CH2 HP2
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V2)). }
    assert (HL2 : length (mv_h c2) = 16%nat) by exact (wf_h_len c2 WFC).
    assert (MATCH : forall j, (j < 16)%nat -> ff_match K_FD (DslZlibS.same_fd fd) (nth j (d_h d3) h_empty) = true ->
                     slot_isP (mv_h c2) (Z.of_nat j) 6 pv).
    { intros j Hj FM. rewrite DH3 in FM. unfold ff_match in FM. apply andb_prop in FM as [FK FS].
      apply Z.eqb_eq in FK.
      destruct (h_p (nth j (d_h d2) h_empty)) as [o|] eqn:HO; [| discriminate].
      destruct o; cbn [DslZlibS.same_fd] in FS; try discriminate. apply Z.eqb_eq in FS. subst fd0.
      assert (HOj : h_p (nthN (N.of_nat j) (d_h d2) h_empty) = Some (DslZlibS.ZO_fd fd))
        by (rewrite nthN_nth, Nat2N.id; exact HO).
      pose proof (KFD (N.of_nat j) fd ltac:(lia) HOj) as (PSj & _).
      destruct (P_fr_td.slot_facts gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d2 c2 m2 (pws c2) LA2 LBL2
                  (Z.of_nat j) REL2 WF2 LR2 ltac:(lia))
        as (kd & p & n & NTH & EKD & _ & _ & _ & _ & _ & _ & _).
      rewrite Nat2Z.id in NTH. exists n. rewrite Nat2Z.id. rewrite NTH.
      replace (Z.to_N (Z.of_nat j)) with (N.of_nat j) in EKD by lia.
      rewrite nthN_nth, Nat2N.id in EKD. rewrite <- EKD in FK.
      pose proof (P_fr_td.pws_nthN c2 (Z.of_nat j) kd p n ltac:(lia) ltac:(rewrite Nat2Z.id; exact NTH)) as PP.
      replace (Z.to_N (Z.of_nat j)) with (N.of_nat j) in PP by lia. rewrite PP in PSj. unfold K_FD in FK.
      rewrite FK, PSj, PV. reflexivity. }
    assert (MATCHR : forall i, 0 <= i < 16 -> slot_isP (mv_h c2) i 6 pv ->
                      ff_match K_FD (DslZlibS.same_fd fd) (nth (Z.to_nat i) (d_h d3) h_empty) = true).
    { intros i IR (n & NTH). rewrite DH3.
      destruct (P_fr_td.slot_facts gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS F d2 c2 m2 (pws c2) LA2 LBL2
                  i REL2 WF2 LR2 IR)
        as (kd & p & n' & NTH' & EKD & _ & _ & _ & _ & _ & _ & _).
      rewrite NTH in NTH'. injection NTH' as <- <- <-.
      rewrite nthN_nth in EKD. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) in EKD by lia.
      set (ei := nth (Z.to_nat i) (d_h d2) h_empty) in *.
      assert (EIi : In ei (d_h d2)) by (unfold ei; apply nth_In; rewrite WHL2; lia).
      pose proof (KE ei EIi) as (_ & _ & _ & _ & _ & _ & _ & KFDi).
      destruct (proj1 KFDi ltac:(unfold K_FD; lia)) as (fdi & HPi).
      assert (HPi' : h_p (nthN (Z.to_N i) (d_h d2) h_empty) = Some (DslZlibS.ZO_fd fdi))
        by (rewrite nthN_nth; replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia; exact HPi).
      pose proof (KFD (Z.to_N i) fdi ltac:(lia) HPi') as (PSi & _).
      pose proof (P_fr_td.pws_nthN c2 i 6 pv n ltac:(lia) NTH) as PP. rewrite PP in PSi.
      unfold ff_match. rewrite HPi. cbn [DslZlibS.same_fd]. rewrite <- EKD.
      apply andb_true_intro. split; apply Z.eqb_eq; unfold K_FD; lia. }
    match goal with |- evt _ ?QQ _ => set (QQ0 := QQ) end.
     
    assert (TAIL : forall (mX : mem) (cX : vmc) (a0w a1w a3w : word),
      MemInvSc librep hp F d4 st mX cX ->
      rw_cells psegsS mX (ac_sp F - 336 + 112) [C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0)] ->
      rw_cells psegsS mX (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsS mX (ac_sp F - 336) [Cells.CB 112 l0] -> rw_cells psegsS mX (ac_sp F - 336 + 120) [Cells.CB 112 l2] ->
      presS F (winArmS F) m mX ->
      evt psegsS QQ0 (MS (mkR (Z_to_bv 64 S_C_RET_CLOSE) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                           z5 z6 z7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 r) a0w a1w (Z_to_bv 64 6) a3w
                           (Z_to_bv 64 (if r =? 0 then 0 else e')) z15 z16 z17 (Z_to_bv 64 pv) (Z_to_bv 64 RERRNO)
                           s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31)
                      FR (Z_to_bv 64 S_C_NOTE) fc None mX (seg_rom psegsS))).
    { intros mX cX a0w a1w a3w MCX UX SVX L0X L2X PRX. unfold QQ0.
      eapply (s34_s4 _ (ac_sp F - 336) fd mX FR fc (Z_to_bv 64 0)); [lia| lia| lia| exact UX|].
      apply evt_done.
      rewrite EEQ.
      change (s"fd_close fd=" ++ sdecZ fd ++ s" rc=" ++ sdecZ r ++ s" err=" ++ sdecZ e' ++ [10]) with (close_lineS fd r e').
      assert (ASTAT : Pf_iface.args_static ([Z_to_bv 64 fd; Z_to_bv 64 r; Z_to_bv 64 e'; z15; z16; z17] ++ [])
                        [PA_i fd; PA_i r; PA_i e']).
      { cbn [Pf_iface.args_static Pf_iface.arg_static app].
        split; [split; [lia|]|]; [rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64);
                                  apply mod64_mod32G|].
        split; [split; [destruct RR as [-> | ->]; lia|]|]; [rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                                  change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G|].
        split; [| exact I]. split; [lia|]. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
        change (2 ^ Z.of_N 64) with (2 ^ 64). apply mod64_mod32G. }
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d4 st mX cX FMT_closeS (close_lineS fd r e')
                  [PA_i fd; PA_i r; PA_i e'] S_FMT_CLOSE [] []);
          first [ exact AOK| exact MCX| exact FRM| exact SPD16| (apply rw_cells_nilG; lia)
                | (apply line_closeS; destruct RR as [-> | ->]; lia)
                | apply close_lineS_len | apply close_lineS_bytes
                | exact ASTAT
                | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
                | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG; lia)
                | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
                | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia)
                | (rewrite OB4; lia)
                | lia
                | (match goal with |- ?G => idtac "S34_NOTE_LEFT" G end; fail 1) ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & mN & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      apply implMD_ret.
      rewrite (ret_pc_even S_C_RET_NOTE) by (unfold S_C_RET_NOTE; cbn; lia).
      eapply (s34_s5 _ r mN FR6 fc6); [exact RR|].
      apply evt_done.
       
      assert (SV6 : rw_cells psegsS mN (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [exact SVX| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
      assert (LOW6 : rw_cells psegsS mN (ac_sp F - 336)
                       ([Cells.CB 112 l0] ++ [C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0)] ++ [Cells.CB 112 l2])).
      { eapply (rw_cells_presSG F (winVS F)); [| exact PR6| unfold S_DS_FRAME; lia|].
        - apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact L0X|]. cbn [cells_size csize Nat.add].
          apply (proj2 (rw_cells_app psegsS _ _ _ _)).
          replace (ac_sp F - 336 + Z.of_nat 112) with (ac_sp F - 336 + 112) by lia. split; [exact UX|].
          cbn [cells_size csize Nat.add]. replace (ac_sp F - 336 + 112 + Z.of_nat 8) with (ac_sp F - 336 + 120) by lia. exact L2X.
        - intros q Hq X. cbn [app cells_size csize Nat.add] in Hq. unfold winVS, S_V_OFF in *. lia. }
      assert (LOC6 : exists loc', rw_cells psegsS mN (ac_sp F - 336) [Cells.CB 232 loc']).
      { pose proof (rw_cells_merge psegsS mN (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact LOW6))) as X.
        cbn [app cells_size csize Nat.add] in X. eexists. exact X. }
      destruct LOC6 as (loc' & LOC6).
      assert (PRA6 : presS F (winArmS F) m mN).
      { eapply PA_fr_lib.presS_trans; [exact PRX|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
      pose proof (close_lineS_len fd r e') as LL.
      assert (MF6 : mf (0 + (0 + 0) + 1) d (note_siteGS.vnote_d_S true (close_lineS fd r e') d4)).
      { eapply mf_trans; [exact MF4| apply PA_model.vnote_d_mf; [lia| exact PC4]| lia| lia]. }
      unfold arm_postS.
      do 31 eexists. split; [destruct RR as [-> | ->]; reflexivity|].
      split; [exact FRM6|]. split; [destruct (r =? 0); unfold DSL_OK, DSL_LIBERR; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
      eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]. }
     
    assert (ERR4' : rw_cells psegsS m4 RERRNO [C4 (Z_to_bv 64 e')]) by exact ERR4.
    eapply (s34_s2 _ (ac_sp F + S_V_OFF) r e' m4 FR fc); [exact RR| exact ER| unfold S_V_OFF; lia| unfold S_V_OFF; lia| exact ERR4'|].
    eapply (s34_scan _ (ac_sp F + S_V_OFF) pv c2 m4 FR fc); [exact V4| exact WFC| unfold S_V_OFF; lia| unfold VSIZE, S_V_OFF; lia
                                                            | exact MI4| lia| |].
    -  
      intros NOM y13'.
      assert (FFN : DslZlibS.forget_fd fd (d_h d3) = d_h d3).
      { unfold DslZlibS.forget_fd. apply forget_first_none. intros j Hj.
        destruct (ff_match K_FD (DslZlibS.same_fd fd) (nth j (d_h d3) h_empty)) eqn:FM; [exfalso| reflexivity].
        rewrite DH3, WHL2 in Hj.
        apply (NOM (Z.of_nat j)); [lia|]. apply MATCH; [exact Hj| exact FM]. }
      assert (D43 : d4 = d3) by (unfold d4; rewrite FFN; apply sd_h_same).
      apply (TAIL m4 c2); [rewrite D43; exact MC4| exact U4| exact SV4| exact L04| exact L24|].
      eapply PA_fr_lib.presS_trans; [exact PR012| exact PR24].
    -  
      intros i IR SI FIRST m5 y13' V5 MU5 WM5 MI5.
      assert (FFA : DslZlibS.forget_fd fd (d_h d3) = set_nth (Z.to_nat i) (d_h d3) h_empty).
      { unfold DslZlibS.forget_fd. apply forget_first_at.
        - rewrite DH3, WHL2. lia.
        - intros j Hj. destruct (ff_match K_FD (DslZlibS.same_fd fd) (nth j (d_h d3) h_empty)) eqn:FM; [exfalso| reflexivity].
          apply (FIRST (Z.of_nat j)); [lia|]. apply MATCH; [lia| exact FM].
        - exact (MATCHR i IR SI). }
      assert (D4 : d4 = hclr (Z.to_N i) d3).
      { unfold d4, hclr. rewrite FFA, set_nthN_set_nth. f_equal. f_equal. lia. }
      set (c5 := set_h c2 (hclear_list (mv_h c2) (Z.to_nat i))) in *.
      destruct (proj1 (MemInvSc_NL librep hp F d3 st m4 c2) MC4) as (LA4 & LBL4 & NL4 & LR4b).
      pose proof NL4 as (V4b & REL4 & WF4 & CH4 & SCR4 & HP4 & CB4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                         & ERR4b & UP4 & UR4 & SYS4b & SB4 & MEMI4 & ST4b & AUX4 & GZ4).
      assert (WB5 : PA_fr_lib.wbelow [(ac_sp F + S_V_OFF + 192 + 24 * i, ac_sp F + S_V_OFF + 192 + 24 * i + 24)]
                      (ac_lo F) (ac_sp F + S_V_OFF + 648)) by (unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_V_OFF; lia).
      assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
      { eapply (stk_transport_disjoint psegsS); [exact ST4| exact MU5| exact WM5| cbn; unfold S_V_OFF; split; [lia| exact I]]. }
      assert (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) (hclr (Z.to_N i) d3) c5).
      { subst c5. unfold hclr. pose proof REL4 as RRl. unfold vm_rel in RRl |- *. PA_fr_lib.dvcbn_in RRl. PA_fr_lib.dvcbn.
        vmcbn_in RRl. vmcbn.
        repeat match type of RRl with _ /\ _ => destruct RRl as [? RRl] end.
        repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
        rewrite set_nthN_set_nth. replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
        apply (P_fr_td.hs_rel_clear hp LR_HP_NONE); [assumption| rewrite HL2; lia]. }
      assert (PWS5 : pws c5 = set_nthN (Z.to_N i) (pws c2) 0).
      { subst c5. rewrite (P_fr_td.pws_hclear c2 (Z.to_nat i) ltac:(rewrite HL2; lia)), set_nthN_set_nth.
        f_equal. lia. }
      assert (NLP : lib_payload (h_p (nthN (Z.to_N i) (d_h d3) h_empty)) = false).
      { pose proof (MATCHR i IR SI) as FM. unfold ff_match in FM. rewrite nthN_nth.
        replace (N.to_nat (Z.to_N i)) with (Z.to_nat i) by lia.
        destruct (h_p (nth (Z.to_nat i) (d_h d3) h_empty)) as [o|]; [| reflexivity].
        destruct o; cbn [DslZlibS.same_fd] in FM; rewrite ?andb_false_r in FM; try discriminate; reflexivity. }
      pose proof (P_fr_td.minv_reframe_clear librep hp LR_FRAME LR_CLEAR F d3 (Z.to_N i) st m4 m5
                    [(ac_sp F + S_V_OFF + 192 + 24 * i, ac_sp F + S_V_OFF + 192 + 24 * i + 24)] c2 c5 LA4 LBL4
                    V4b REL4 WF4 CH4 SCR4 HP4 CB4 LR4b AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4b UP4 UR4 SYS4b SB4 AUX4 GZ4 AOK
                    IB34 ltac:(unfold zlength in *; lia) (PA_fr_lib.arena_chain_blocks_of _ _ _ _ CH4) NLP
                    ltac:(replace (ac_sp F + S_V_OFF + 192 + 24 * i) with (ac_sp F + S_V_OFF + 192 + 24 * i) by lia; exact MU5)
                    WM5 WB5 MI5 ST5 V5 REL5 eq_refl PWS5 ltac:(rewrite HL2; lia)) as MS5.
      destruct MS5 as (c5' & MC5).
      rewrite <- D4 in MC5.
      apply (TAIL m5 c5'); [exact MC5| | | | |].
      + eapply (rw_cells_transport psegsS); [exact U4| exact MU5| exact WM5| cbn; unfold S_V_OFF; split; [lia| exact I]].
      + eapply (rw_cells_transport psegsS); [exact SV4| exact MU5| exact WM5|].
        cbn. rewrite cells_size_map_C8G, LSV. unfold S_V_OFF, S_DS_SAVES_OFF. split; [lia| exact I].
      + eapply (rw_cells_transport psegsS); [exact L04| exact MU5| exact WM5| cbn; unfold S_V_OFF; split; [lia| exact I]].
      + eapply (rw_cells_transport psegsS); [exact L24| exact MU5| exact WM5| cbn; unfold S_V_OFF; split; [lia| exact I]].
      + eapply PA_fr_lib.presS_trans; [eapply PA_fr_lib.presS_trans; [exact PR012| exact PR24]|].
        apply (presS_of_munch_out34 F _ _ m4 m5 MU5 WM5). intros a Ha HC. cbn [outside].
        unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        * split; [| exact I]. destruct (Z_lt_le_dec a (ac_sp F + S_V_OFF + 192 + 24 * i)) as [LT|GE]; [lia|].
          destruct (Z_lt_le_dec (ac_sp F + S_V_OFF + 192 + 24 * i + 24) a) as [GT|LE']; [lia|].
          exfalso. apply H2. left. unfold winVS, S_V_OFF in *. lia.
        * pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
          split; [unfold S_V_OFF in *; lia| exact I].
        * split; [| exact I]. unfold PRELRO_LO, GLOBALS_TOP, S_V_OFF in *. lia.
  Qed.

   
  Theorem S_A34_proof : S_A34.S_A34_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A34.S_A34_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 34%N
             fdclose_S_core BK34S BKK34S).
  Qed.
End Arm34S.
