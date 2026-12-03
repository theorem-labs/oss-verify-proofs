(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RMallocE TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 dsl_zalloc_walkE_r2 zalloc_siteA_r2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma zgrow_rel : forall hp PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrant d p t) (zgrow_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *. unfold zgrant, zgrow_c. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

Lemma mod16_mod8_off : forall sp k, sp mod 16 = 0 -> (sp + 8 * k) mod 8 = 0.
Proof.
  intros sp k H. pose proof (Z_div_mod_eq_full sp 16) as E. rewrite H, Z.add_0_r in E. rewrite E.
  replace (16 * (sp / 16) + 8 * k) with ((2 * (sp / 16) + k) * 8) by lia. apply Z_mod_mult.
Qed.

Section ZallocSiteHelpers.
  Context {rc : runConstT}.

   
  Lemma arena_chain_keep : forall m m' head ar LA,
    (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegsUS m A cs -> rw_cells psegsUS m' A cs) ->
    arena_chain psegsUS m head ar LA -> arena_chain psegsUS m' head ar LA.
  Proof.
    intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
    repeat (split; [first [reflexivity| assumption]|]). exists next. split.
    - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
    - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
  Qed.

  

  Lemma presSU_of_rpresV : forall F st L m m' sp,
    RHEAP st (ac_lb F ++ L) m -> rpres (ac_lb F ++ L) sp (vwin_al (ac_sp F + SU_V_OFF)) m m' ->
    sp <= ac_sp F - SU_DS_FRAME -> ATOP <= ac_sp F - SU_DS_FRAME ->
    presSU F (winVSU F) m m'.
  Proof.
    intros F st L m m' sp HP PR SPS CE a Ha HC. pose proof ATOP_lo as AL. apply PR; [exact Ha| |].
    - destruct HC as [[H1 H2]|[HC|[HC NU]]]; [left; lia| right; right; destruct HC as (b & Hb & Hr); exists b; split; [apply in_or_app; left; exact Hb| exact Hr]| right; left].
      unfold plib_wSU, ralloc_static, GLOBALS_TOP, PRELRO_LO in *. split; [lia|]. intros R. apply NU. right; left. exact R.
    - intros Xa. unfold pclientSU, winVSU, vwin_al, plib_wSU, GLOBALS_TOP, PRELRO_LO, SU_V_OFF, SU_DS_FRAME in *.
      destruct HC as [[H1 H2]|[HC|[HC NU]]].
      + clear -H1 H2 Xa AL CE. lia.
      + destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear -Hr Q1 Q4 Q5 Xa AL CE. lia.
      + clear -HC NU Xa AL CE. lia.
  Qed.
   
  Lemma rpres_img_cells : forall LB sp X m m' A0 cs,
    rpres LB sp X m m' -> (forall a, AddrUS.seg2_lo <= a < AddrUS.img_hi -> ~ X a) -> rw_cells psegsUS m A0 cs ->
    AddrUS.seg2_lo <= A0 -> A0 + Z.of_nat (cells_size cs) <= AddrUS.img_hi ->
    (A0 + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A0) ->
    (A0 + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A0) -> (A0 + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A0) ->
    rw_cells psegsUS m' A0 cs.
  Proof.
    intros LB sp X m m' A0 cs PR NX H I1 I2 I3 I4 I5 I6.
    eapply rpres_rw_cells; [exact PR| exact H| right; left; repeat split; assumption| intros a Ha; apply NX; lia].
  Qed.

   
  Lemma sys_cells_rpres : forall LB sp X m m' (z : SysState.sysS),
    rpres LB sp X m m' -> (forall a, AddrUS.seg2_lo <= a < AddrUS.img_hi -> ~ X a) ->
    TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
  Proof.
    intros LB sp X m m' z PR NX SC.
    pose proof (fun A0 cs => rpres_img_cells LB sp X m m' A0 cs PR NX) as TI.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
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

   
  Lemma sbufs_rpres : forall LB sp X m m',
    rpres LB sp X m m' -> (forall a, AddrUS.seg2_lo <= a < AddrUS.img_hi -> ~ X a) ->
    sbufs_cellsSU m -> sbufs_cellsSU m'.
  Proof.
    intros LB sp X m m' PR NX SB.
    pose proof (fun A0 cs => rpres_img_cells LB sp X m m' A0 cs PR NX) as TI.
    unfold sbufs_cellsSU in *. destruct SB as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
    assert (Z1 : Z.of_nat (cells_size [CB 32769 io]) = 32769) by (vm_compute; reflexivity).
    assert (Z2 : Z.of_nat (cells_size [CB 65536 fb]) = 65536) by (vm_compute; reflexivity).
    assert (Z3 : Z.of_nat (cells_size [CB 40001 sa]) = 40001) by (vm_compute; reflexivity).
    assert (Z4 : Z.of_nat (cells_size [CB 32768 sw]) = 32768) by (vm_compute; reflexivity).
    split; [| split; [| split]].
    - exists io. apply (TI _ _ B1); rewrite ?Z1; unfold SU_SC_IO, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exists fb. apply (TI _ _ B2); rewrite ?Z2; unfold SU_SC_FILE, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exists sa. apply (TI _ _ B3); rewrite ?Z3; unfold SU_SC_ASTR, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
    - exists sw. apply (TI _ _ B4); rewrite ?Z4; unfold SU_SER_WIN, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia.
  Qed.
End ZallocSiteHelpers.

 
Ltac crngSU := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS,
                      PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.
Ltac nwinSU := unfold vwin_al, PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, PGOT_STDOUT, PSTDOUT_CONST; cbn; intros; lia.

 
Theorem zalloc_siteA_r2_proof {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlibS.zobj -> Z -> Prop) : zalloc_siteA_r2_stmt librep hp.
Proof.
  unfold zalloc_siteA_r2_stmt. intros LR_FRAME LR_VM LR_ARENA MALLOC TW. unfold zalloc_siteA_r2_body.
  intros until x31. intros AOK V REL WF CH SCR HP BRK LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SBUF MEMI AUX ST LOZ SPS SP16 NR FRM.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & _). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME, ZALLOC_STACK, RMALLOC_STACK in *. unfold wz.
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
   
  pose proof (vw_prog_len _ WF) as PL. pose proof (vw_cfg_len _ WF) as CL.
  assert (WFC : vmc_wf c).
  { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
    all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
    all: exact (proj1 (VAT_lengths _ _ _ V)). }
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & Erest).
  pose proof (vw_live _ WF) as RL.
  eapply implMD_mono.
  { eapply (dsl_zalloc_walk_e _ _ MALLOC DslZlib.Lz eq_refl eq_refl eq_refl sp (ac_sp F + 432) n (ac_lo F) (ac_ab F) c d st
              (ac_lb F ++ LA ++ LBL) m FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
      [ exact V| exact WFC| replace (ac_sp F + 432) with (ac_sp F + 8 * 54) by lia; apply mod16_mod8_off; exact A16| lia| unfold VSIZE; lia
      | exact E26| rewrite E26; exact RL| lia| exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| lia
      | unfold ZALLOC_STACK, RMALLOC_STACK; lia| exact SP16| exact ERR| exact MEMI| exact FRM| exact BRK ]. }
  cbv beta. intros [b d'] st' ms' (PO & ERRX & NU'). unfold dsl_zalloc_post in PO.
  destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & -> & MI' & ST' & ERR' & AUX' & SOE & ZP & CASE).
  cbn [ms_mem] in ERRX. clear ERR'.
   
  assert (T : forall A0 cs, rw_cells psegsUS m A0 cs -> rclient_range (ac_lb F ++ LA ++ LBL) sp A0 (Z.of_nat (cells_size cs)) ->
              (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> ~ vwin_al (ac_sp F + 432) a) -> rw_cells psegsUS m' A0 cs).
  { intros A0 cs H R NX. eapply rpres_rw_cells; [exact ZP| exact H| exact R| exact NX]. }
  assert (TBLK : forall b0 A0 cs, In b0 (LA ++ LBL) -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
                 rw_cells psegsUS m A0 cs -> rw_cells psegsUS m' A0 cs).
  { intros b0 A0 cs Hb B1 B2 H. assert (HbL : In b0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & _).
    apply (T _ _ H); [right; right; exists b0; split; [exact HbL| lia]| unfold vwin_al; intros; lia]. }
   
  assert (NXI : forall a, AddrUS.seg2_lo <= a < AddrUS.img_hi -> ~ vwin_al (ac_sp F + 432) a).
  { intros a Ha. unfold vwin_al. clear -Ha AL CE ALO. lia. }
  assert (COMMON : zsite_common F st st' d LA LBL sp m m' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))).
  { unfold zsite_common. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERRX|]. split; [exact AUX'|]. split; [exact SOE|].
    split. { destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LRr & AEF4). unfold aef_cells.
             split; [apply (T _ _ AEF1); [crngSU| nwinSU]|]. split; [apply (T _ _ AEF2); [crngSU| nwinSU]|]. split; [apply (T _ _ AEF3); [crngSU| nwinSU]|].
             exists rest. split; [exact LRr|].
             apply (T _ _ AEF4);
               match goal with |- context [Z.of_nat (cells_size ?cs)] => replace (Z.of_nat (cells_size cs)) with 4096 by reflexivity end.
             - unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_EXT. right; left. cbn. lia.
             - unfold vwin_al, PAEF_EXT. cbn. intros; lia. }
    split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
             exists flags, mode, tail, bufbytes. split; [apply (T _ _ F1); [crngSU| nwinSU]|]. split; [exact F2|]. split; [apply (T _ _ F3); [crngSU| nwinSU]| auto]. }
    assert (TB : forall A0 bs, bytes_at psegsUS m A0 bs -> blk_addr (ac_buf F) <= A0 -> A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                 bytes_at psegsUS m' A0 bs).
    { intros A0 bs H B1 B2. eapply rpres_bytes_at; [exact ZP| exact H| right; right; exists (ac_buf F); split; [apply in_or_app; left; exact INB| lia]| unfold vwin_al; intros; lia]. }
    split. { apply (TB _ _ PAY); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { apply (TB _ _ CFG); [unfold zlength in *; lia| rewrite to_bytes_length; unfold zlength in *; lia]. }
    split. { destruct UP as [U1 U2]. split; [apply (T _ _ U1); [crngSU| nwinSU]| apply (T _ _ U2); [crngSU| nwinSU]]. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha.
             eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia| unfold vwin_al; lia| exact (UR a Ha)]. }
     
    split; [exact (sys_cells_rpres _ _ _ m m' _ ZP NXI SYS)|].
    split; [exact (sbufs_rpres _ _ _ m m' ZP NXI SBUF)|].
    split. { intros A0 cs H LO HI. unfold SU_V_OFF in HI. apply (T _ _ H); [left; exact LO| unfold vwin_al; intros; lia]. }
    split. { eapply (presSU_of_rpresV F st (LA ++ LBL) m m' sp); [exact HP| unfold SU_V_OFF; exact ZP| unfold SU_DS_FRAME; lia| unfold SU_DS_FRAME; lia]. }
    exact ZP. }
   
  pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
  assert (IN1 : In (p1, A1, 8208) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (IN2 : In (p2, A2, 16400) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (IN3 : In (p3, A3, 32784) (LA ++ LBL)) by (apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (SCC' : rw_cells psegsUS m' (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))])
    by (apply (T _ _ SCC); [crngSU| nwinSU]).
  assert (J1' : rw_cells psegsUS m' (A1 + 16) [CB 8192 j1]).
  { apply (TBLK _ _ _ IN1); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 8192 j1])) with 8192; cbn [blk_addr blk_size fst snd]; lia| exact J1]. }
  assert (J2' : rw_cells psegsUS m' (A2 + 16) [CB 16384 j2]).
  { apply (TBLK _ _ _ IN2); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 16384 j2])) with 16384; cbn [blk_addr blk_size fst snd]; lia| exact J2]. }
  assert (J3' : rw_cells psegsUS m' (A3 + 16) [CB 32768 j3]).
  { apply (TBLK _ _ _ IN3); [cbn [blk_addr fst snd]; lia| change (Z.of_nat (cells_size [CB 32768 j3])) with 32768; cbn [blk_addr blk_size fst snd]; lia| exact J3]. }
  assert (CH' : arena_chain psegsUS m' (mv_arena c) (d_arena d) LA).
  { eapply arena_chain_keep; [| exact CH]. intros b0 A0 cs Hb B1 B2 H. apply (TBLK b0); [apply in_or_app; left; exact Hb| exact B1| exact B2| exact H]. }
  assert (LR' : librep m' d (pws c) LA LBL).
  { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of; exact CH].
    intros a Ha.
    assert (HR : 0 <= a < 2^64 /\ rclient_addr (ac_lb F ++ LA ++ LBL) sp a /\ ~ vwin_al (ac_sp F + 432) a).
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
    apply (proj1 (Startup_kit.rw_cells_app psegsUS m' A [C8 (Z_to_bv 64 (mv_arena c)); C8 (Z_to_bv 64 (16 + n))] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in BLK.
    destruct BLK as [BH BP]. cbn [cells_size csize Nat.add] in BP. replace (A + Z.of_nat 16) with (A + 16) in BP by lia.
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m'.
    split; [subst a0; reflexivity|]. split; [exact COMMON|]. split; [exact NU'|].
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
    split; [subst a0; reflexivity|]. split; [exact COMMON|]. split; [exact NU'|].
    split; [reflexivity|]. split; [exact Ea0|]. split; [exact V'|]. split; [exact CH'|].
    split. { unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
             exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|]. split; [exact SCC'|]. split; [exact J1'|]. split; [exact J2'| exact J3']. }
    split; [exact HEAP'| exact LR'].
Qed.
