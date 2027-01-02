(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 zinl_grantO_r2_proofS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import dsl_zalloc_walkE_r2 zalloc_siteAS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZallocSiteASHelpers.
  Context {rc : runConstT}.

   
  Lemma rpres_img_cellsS : forall LB sp X m m' A0 cs,
    rpres LB sp X m m' -> (forall a, AddrPS.seg2_lo <= a < AddrPS.img_hi -> ~ X a) -> rw_cells psegsS m A0 cs ->
    AddrPS.seg2_lo <= A0 -> A0 + Z.of_nat (cells_size cs) <= AddrPS.img_hi ->
    (A0 + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A0) ->
    (A0 + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A0) ->
    rw_cells psegsS m' A0 cs.
  Proof using rc.
    intros LB sp X m m' A0 cs PR NX H I1 I2 I3 I4 I5 I6.
    eapply rpres_rw_cells; [exact PR| exact H| right; left; repeat split; assumption| intros a Ha; apply NX; lia].
  Qed.

   
  Lemma sys_cells_rpresS : forall LB sp X m m' (z : SysState.sysS),
    rpres LB sp X m m' -> (forall a, AddrPS.seg2_lo <= a < AddrPS.img_hi -> ~ X a) ->
    TrampSysStmtS.sys_cells m z -> TrampSysStmtS.sys_cells m' z.
  Proof using rc.
    intros LB sp X m m' z PR NX SC.
    pose proof (fun A0 cs => rpres_img_cellsS LB sp X m m' A0 cs PR NX) as TI.
    unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WFs).
    pose proof WFs as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
    assert (Z3 : Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))]) = 1536) by (vm_compute; reflexivity).
    assert (Z4 : Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))]) = 1048576) by (vm_compute; reflexivity).
    assert (Z5 : Z.of_nat (cells_size [CB 4096 junk]) = 4096) by (vm_compute; reflexivity).
    split; [| split; [| split; [| split; [| split]]]].
    - apply (TI _ _ S1); cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - apply (TI _ _ S2); rewrite ?cells_size_app, ?C4L, ?CDL, ?LF, ?LL, ?LP, ?LC; unfold SysState.NFD;
        unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - apply (TI _ _ S3); rewrite ?Z3; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - apply (TI _ _ S4); rewrite ?Z4; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exists junk. apply (TI _ _ S5); rewrite ?Z5; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exact WFs.
  Qed.

   
  Lemma sbufs_rpresS : forall LB sp X m m',
    rpres LB sp X m m' -> (forall a, AddrPS.seg2_lo <= a < AddrPS.img_hi -> ~ X a) ->
    sbufs_cellsS m -> sbufs_cellsS m'.
  Proof using rc.
    intros LB sp X m m' PR NX SB.
    pose proof (fun A0 cs => rpres_img_cellsS LB sp X m m' A0 cs PR NX) as TI.
    unfold sbufs_cellsS in *. destruct SB as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
    assert (Z1 : Z.of_nat (cells_size [CB 32769 io]) = 32769) by (vm_compute; reflexivity).
    assert (Z2 : Z.of_nat (cells_size [CB 65536 fb]) = 65536) by (vm_compute; reflexivity).
    assert (Z3 : Z.of_nat (cells_size [CB 40001 sa]) = 40001) by (vm_compute; reflexivity).
    assert (Z4 : Z.of_nat (cells_size [CB 32768 sw]) = 32768) by (vm_compute; reflexivity).
    split; [| split; [| split]].
    - exists io. apply (TI _ _ B1); rewrite ?Z1; unfold S_SC_IO, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exists fb. apply (TI _ _ B2); rewrite ?Z2; unfold S_SC_FILE, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exists sa. apply (TI _ _ B3); rewrite ?Z3; unfold S_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exists sw. apply (TI _ _ B4); rewrite ?Z4; unfold S_SER_WIN, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
  Qed.
End ZallocSiteASHelpers.

Lemma mod16_mod8_offS : forall sp k, sp mod 16 = 0 -> (sp + 8 * k) mod 8 = 0.
Proof.
  intros sp k H. pose proof (Z_div_mod_eq_full sp 16) as E. rewrite H, Z.add_0_r in E. rewrite E.
  replace (16 * (sp / 16) + 8 * k) with ((2 * (sp / 16) + k) * 8) by lia. apply Z_mod_mult.
Qed.

 
Theorem zalloc_siteAS_proof {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlibS.zobj -> Z -> Prop) : zalloc_siteAS_stmt librep hp.
Proof.
  unfold zalloc_siteAS_stmt. intros LR_FRAME LR_VM LR_ARENA MALLOC TW. unfold zalloc_siteAS_body.
  intros until x31. intros AOK V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SBUF MEMI AUX ST LOZ SPS SP16 NR FRM.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & _). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold S_TR_FRAME, ARM_STACK_S, S_V_OFF, S_DS_FRAME, P_ZALLOC_STACK, RMALLOC_STACK in *. unfold wz.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
  pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
  assert (WFC : vmc_wf c).
  { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
    all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
    all: exact (proj1 (VAT_lengths _ _ _ V)). }
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
  pose proof (vw_live _ WF) as RL.
  eapply implMD_mono.
  { eapply (dsl_zalloc_walk_e _ _ MALLOC DslZlib.Lz eq_refl eq_refl eq_refl sp (ac_sp F + 480) n (ac_lo F) (ac_ab F) c d st
              (ac_lb F ++ LA ++ LBL) m FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
      [ exact V| exact WFC| replace (ac_sp F + 480) with (ac_sp F + 8 * 60) by lia; apply mod16_mod8_offS; exact A16| lia| unfold VSIZE; lia
      | exact E26| rewrite E26; exact RL| lia| exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| lia
      | unfold P_ZALLOC_STACK, RMALLOC_STACK; lia| exact SP16| exact ERR| exact MEMI| exact FRM| exact BRK ]. }
  cbv beta. intros [b d'] st' ms' (PO & ERRX & NU'). unfold P_dsl_zalloc_post in PO.
  destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & SOE & ZP & CASE).
  cbn [ms_mem] in ERRX. clear ERR'.
   
  assert (T : forall A0 cs, rw_cells psegsS m A0 cs -> rclient_range (ac_lb F ++ LA ++ LBL) sp A0 (Z.of_nat (cells_size cs)) ->
              (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> ~ vwin_al (ac_sp F + 480) a) -> rw_cells psegsS m' A0 cs).
  { intros A0 cs H R NX. eapply rpres_rw_cells; [exact ZP| exact H| exact R| exact NX]. }
  assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                 rw_cells psegsS m A0 cs -> rw_cells psegsS m' A0 cs).
  { intros b0 A0 cs Hb B1 B2 H. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
    apply (T _ _ H); [right; right; exists b0; split; [exact HbL| lia]| unfold vwin_al; intros; lia]. }
   
  assert (NXI : forall a, AddrPS.seg2_lo <= a < AddrPS.img_hi -> ~ vwin_al (ac_sp F + 480) a).
  { intros a Ha. unfold vwin_al. clear -Ha AL CE ALO. lia. }
  assert (COMMON : zsite_common F st st' d LA LBL sp m m' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))).
  { unfold zsite_common. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERRX|]. split; [exact AUX'|]. split; [exact SOE|].
    split. { destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LRr & AEF4). unfold aef_cells.
             split; [apply (T _ _ AEF1); [crngO| nwinO]|]. split; [apply (T _ _ AEF2); [crngO| nwinO]|]. split; [apply (T _ _ AEF3); [crngO| nwinO]|].
             exists rest. split; [exact LRr|].
             apply (T _ _ AEF4);
               match goal with |- context [Z.of_nat (cells_size ?cs)] => replace (Z.of_nat (cells_size cs)) with 4096 by reflexivity end.
             - unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_EXT. right; left. cbn. lia.
             - unfold vwin_al, PAEF_EXT. cbn. intros; lia. }
    split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
             exists flags, mode, tail, bufbytes. split; [apply (T _ _ F1); [crngO| nwinO]|]. split; [exact F2|]. split; [apply (T _ _ F3); [crngO| nwinO]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegsS m A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegsS m' A0 bs).
    { intros A0 bs H B1 B2. eapply rpres_bytes_at; [exact ZP| exact H| right; right; exists (ac_buf F); split; [apply in_or_app; left; exact INB| lia]| unfold vwin_al; intros; lia]. }
    split. { apply (TB _ _ PAY); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { destruct UP as [U1 U2]. split; [apply (T _ _ U1); [crngO| nwinO]| apply (T _ _ U2); [crngO| nwinO]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha.
             eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| unfold vwin_al; lia| exact (UR a Ha)]. }
    split. { intros A0 cs H LO HI. unfold S_V_OFF in HI. apply (T _ _ H); [left; exact LO| unfold vwin_al; intros; lia]. }
    split. { eapply (presS_of_rpresV F st (LA ++ LBL) m m' sp); [exact HP| unfold S_V_OFF; exact ZP| unfold S_DS_FRAME; lia| lia]. }
    unfold S_V_OFF. exact ZP. }
   
  pose proof (sys_cells_rpresS _ _ _ m m' _ ZP NXI SYS) as SYS'.
  pose proof (sbufs_rpresS _ _ _ m m' ZP NXI SBUF) as SBUF'.
   
  pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
  assert (IN1 : In (p1, A1, 8208) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (IN2 : In (p2, A2, 16400) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (IN3 : In (p3, A3, 32784) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (SCC' : rw_cells psegsS m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
    by (apply (T _ _ SCC); [crngO| nwinO]).
  assert (J1' : rw_cells psegsS m' (A1 + 16) [CB 8192 j1]).
  { apply (TBLK _ _ _ IN1); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
  assert (J2' : rw_cells psegsS m' (A2 + 16) [CB 16384 j2]).
  { apply (TBLK _ _ _ IN2); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
  assert (J3' : rw_cells psegsS m' (A3 + 16) [CB 32768 j3]).
  { apply (TBLK _ _ _ IN3); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
  assert (CH' : arena_chain psegsS m' (mv_arena c) (d_arena d) LA).
  { eapply arena_chain_keep; [| exact CH]. intros b0 A0 cs Hb B1 B2 H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact B1| exact B2| exact H]. }
  assert (LR' : librep m' d (pws c) LA LBL).
  { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH].
    intros a Ha.
    assert (HR : 0 <= a < 2^64 /\ rclient_addr (ac_lb F ++ LA ++ LBL) sp a /\ ~ vwin_al (ac_sp F + 480) a).
    { unfold rclient_addr, vwin_al, ralloc_static, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b0 & Hb & Hr). assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
        split; [lia|]. split; [right; right; exists b0; split; [exact HbL| exact Hr]| lia].
      - destruct Ha as (b0 & Hb & Hr). apply In_lib_arena in Hb. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
        split; [lia|]. split; [right; right; exists b0; split; [exact HbL| exact Hr]| lia].
      - split; [lia|]. split; [right; left; lia| lia]. }
    destruct HR as (Ha' & RC & NV). exact (proj1 (ZP a Ha' RC NV)). }
  destruct b.
  -  
    destruct CASE as (p & A & m2 & Ed & Ea0 & BR & LOK & HPR & MU & WM & HEAP' & BLK & V'). subst d'.
    pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
    apply (proj1 (Startup_kit.rw_cells_app psegsS m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
    destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    split; [subst a0; reflexivity|]. split; [exact COMMON|]. split; [exact NU'|]. split; [exact SYS'|]. split; [exact SBUF'|].
    exists p, A. split; [reflexivity|]. split; [exact Ea0|]. split; [exact BR|]. split; [rewrite <- E26; exact LOK|].
    split; [exact V'|]. split; [apply zgrow_rel; exact REL|]. split; [apply zgrow_wf; [exact WF| lia| rewrite <- E26; exact LOK]|].
    split. { pose proof (zgrant_fields d p (16 + n)) as (EA & _). rewrite EA. cbn [arena_chain].
             split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. exists (mv_arena c). split; [exact BH| exact CH']. }
    split. { unfold scratch_ok. pose proof (zgrant_fields d p (16 + n)) as (_ & _ & ET & _). rewrite ET.
             split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists ((p, A, 16 + n) :: LA0), p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [rewrite ELA; reflexivity|].
             split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
    split. { eapply RHEAP_perm; [exact HEAP'|]. apply Permutation_middle. }
    split; [exact LR'| exact BP].
  -  
    destruct CASE as (WHY & Ed & Ea0 & MU & WM & HEAP' & V'). subst d'.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    split; [subst a0; reflexivity|]. split; [exact COMMON|]. split; [exact NU'|]. split; [exact SYS'|]. split; [exact SBUF'|].
    split; [reflexivity|]. split; [exact Ea0|]. split; [exact V'|]. split; [exact CH'|].
    split. { unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|]. split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
    split; [exact HEAP'| exact LR'].
Qed.
