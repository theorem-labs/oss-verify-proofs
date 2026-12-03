(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS SysState DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface AllocationControlWalk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP RMallocE TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame ArmStmtS SSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import S_tr_R.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_S02_R.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma seed_of_byteS : forall c1, 0 <= c1 < 256 -> seed_of c1 = seed_ofS c1.
Proof.
  intros c1 B. unfold seed_of, seed_ofS, S_RNG_XOR. cbv zeta.
  destruct (Z.eqb_spec (Z.lxor 11400714819323198485 c1) 0) as [E|E]; [| reflexivity].
  apply (proj1 (Z.lxor_eq_0_iff _ _)) in E. lia.
Qed.

 
Lemma of_nat_32769S : Z.of_nat 32769 = 32769. Proof. vm_compute. reflexivity. Qed.
Lemma of_nat_65536S : Z.of_nat 65536 = 65536. Proof. vm_compute. reflexivity. Qed.
Lemma of_nat_40001S : Z.of_nat 40001 = 40001. Proof. vm_compute. reflexivity. Qed.
Lemma of_nat_32768S : Z.of_nat 32768 = 32768. Proof. vm_compute. reflexivity. Qed.

Section CtxFactsS.
  Context {rc : runConstT}.
   
  Lemma sactx_factsS : forall F : actxS, sactx_ok F ->
    ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME /\ ac_sp F + S_TR_FRAME <= ac_ab F
    /\ ac_ab F <= 2^47 /\ In (ac_buf F) (ac_lb F) /\ pk_cfg (ac_k F) = ac_cfg F.
  Proof using. intros F H. unfold sactx_ok in H. tauto. Qed.
End CtxFactsS.

Section FrRepS.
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
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis MALLOCE : RMallocE.rmalloc_stmt_e.
  Hypothesis TSR : TrampSysStmtS.tramp_sysm_reset_stmtS.

  #[local] Abbreviation TGT := (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd).

   
  Lemma pconst_ok_ofS : forall F K s,
    spctx_okS F K -> slots_invS F K s -> 0 < blk_addr (ac_buf F) -> blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP -> pconst_okS (ac_k F).
  Proof using.
    intros F K s (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS) (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9) BA BE.
    pose proof ATOP_hi as AH.
    assert (SR : 0 <= seed_ofS (nth 1 (k_cfg K) 0) < 2^64).
    { unfold seed_ofS, S_RNG_XOR. assert (B : 0 <= nth 1 (k_cfg K) 0 < 256).
      { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
        exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
      apply PropExec.Z_lxor_range; lia. }
    unfold pconst_okS. rewrite N2, N3, N4, N5, N9. unfold zlength in *. repeat split; lia.
  Qed.

  Lemma hs_rel_empty16S : hs_rel hp (repeatN 16 h_empty) (repeat hzero 16).
  Proof using LR_HP_NONE.
    pose proof (proj2 (LR_HP_NONE 0) eq_refl) as H0.
    cbn. unfold hzero. repeat split; cbn; try reflexivity; try lia; exact H0.
  Qed.

  Ltac nwinS := unfold r3_winS, vwin_alS, sys_winS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, PDSL_STATICS; cbn; intros; lia.
  Ltac crngS := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST;
                right; left; cbn; lia.

  Lemma frag_R_proofS : frag_R_stmtS zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd hp.
  Proof using LR_HP_NONE MALLOCE TSR.
    unfold frag_R_stmtS. intros F K d st m s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 FR fc
      SP RH SPR SL DP DCF DA VMWF RR FRM.
    destruct RH as ((vjunk & VJ & VJS) & (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC) & HP
                    & (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYC & SBF & BRK & MEMI & ST & AUX)).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    assert (NB1 : 0 <= nth 1 (k_cfg K) 0 < 256).
    { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
      exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
    pose proof (sactx_factsS F AOK) as (A16 & CE & ALO & AAB & AB47 & INB & KCF).
    pose proof ATOP_lo as AL. unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & BD & (line & LINE) & SAV).
    unfold SCONSTS, S_BAND_OFF, S_S_OFF, S_SAVES_OFF, S_V_OFF in *.
    pose proof AEF as (AEF1 & AEF2 & AEF3 & rest & LR & AEF4).
    pose proof (vw_alloc_n _ VMWF) as AN. pose proof (vw_sched32 _ VMWF) as S32. cbv delta [fresh_dstate] in AN, S32. dvcbn_in AN. dvcbn_in S32.
    pose proof (pconst_ok_ofS F K s SP SL R1 R4) as KOK.
    pose proof (fresh_vmcS_wf (ac_k F) (d_alloc_n d) KOK AN) as WFC.
    pose proof KOK as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    assert (NU : ~ RMallocE.rbrk_untried st) by exact BRK.
    unfold hregsS, lregsS, wz in *.
     
    unfold rinitD. apply implM_getD. apply implMD_put_bind. cbn [dtD_begin zlib_targetSP zlib_targetS zlib_targetS_e].
    set (dF := fresh_dstate _ _ _ _ _ _ _ _ _ _ _ _) in VMWF |- *.
     
    apply implM_prefix. rewrite <- N2.
    eapply (tr_RpreS _ (ac_sp F) rep (d_alloc_n d) (ps_af s) (ps_rep s) (ac_k F) vjunk armed far 0 0 0 0 pad1 pad2 (repeat (Z_to_bv 8 0) 48) (Z_to_bv 64 (d_sched32 d)) m FR fc);
      [abstract lia| abstract lia| exact A16| exact RR| abstract lia| exact KOK| exact L1| exact L2| apply repeat_length| exact AR| rewrite FAR; lia
      | lia| lia| lia| lia| exact BD| exact VJ| exact VJS| exact STC| exact AEF2| exact MEMI|].
    intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V1 BD1 STC1 AEF1' MU1 WM1 MI1. apply evt_done.
    assert (HP1 : RHEAP st (ac_lb F) m1).
    { abstract (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]; constructor; [left; cbn; lia|]; constructor; [left; cbn; lia|];
      constructor; [right; left; unfold PDSL_STATICS, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]). }
    assert (AUX1 : rauxv_ok m1 (ac_ab F)).
    { abstract (eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]; unfold PDSL_STATICS, RAUXV_CELL;
      constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]). }
    assert (ST1 : stk psegsS m1 (ac_lo F) (ac_sp F)) by abstract (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]).
    assert (ERR1 : rw_cells psegsS m1 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { abstract (unfold RERRNO in *; eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]). }
    assert (SYC1 : TrampSysStmtS.sys_cells m1 (DslZlibS.zt_sys (d_t d))).
    { abstract (unfold TrampSysStmtS.sys_cells in *; eapply (SysCellsP.sys_cells_magree psegsS AddrPS.d_fabsent _ m m1);
        [eapply DrvAgree.magree_of_munch; [exact MU1| exact WM1]| | exact SYC];
      intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; cbn [outside]; unfold PDSL_STATICS; repeat split; lia). }
     
    eapply implM_post_evt.
    { eapply (tr_R3S MALLOCE TSR (ac_sp F) (ac_lo F) (ac_ab F) (d_alloc_n d) (ps_af s) rep (ac_k F) dF st (ac_lb F) armed far 0 0 0 0 pad1 pad2
                     (Z_to_bv 64 (d_sched32 d)) (DslZlibS.zt_sys (d_t d)) m1 FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
        [abstract (unfold RMALLOC_STACK; lia)| abstract lia| exact AB47| exact A16| exact KOK| abstract lia| reflexivity| reflexivity| exact L1| exact L2| exact AR
        | rewrite FAR; lia| lia| lia| lia| lia
        | exact V1| exact BD1| exact STC1| exact AEF1'| exact SYC1| exact HP1| exact AUX1| exact ST1| exact CE| abstract lia| abstract (unfold RMALLOC_STACK; lia)
        | exact ERR1| exact NU| exact MI1| exact FRM]. }
    cbv beta. intros [[] d''] st' ms' PO. unfold tr_R3_postS in PO. cbn [snd] in PO.
    destruct PO as (p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & z1 & z5 & z6 & z7 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m' & ED & -> & V'
                    & BR1 & BR2 & BR3 & BR4 & HP' & BLK1 & BLK2 & BLK3 & BLK4 & BD' & STC' & AEF' & SY' & MI' & ST' & ERR' & AUX' & SOE & NU' & ZP).
    pose proof BR1 as (B1a & _ & _ & B1d & _). pose proof BR2 as (B2a & _ & _ & B2d & _). pose proof BR3 as (B3a & _ & _ & B3d & _). pose proof BR4 as (B4a & _ & _ & B4d & _).
     
    assert (T : forall A cs, rw_cells psegsS m A cs ->
              disjoint_from [(ac_sp F + 216, ac_sp F + 224); (ac_sp F + 480, ac_sp F + 1128); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ (r3_winS (ac_sp F) a \/ sys_winS a)) ->
              rw_cells psegsS m' A cs).
    { intros A cs H D R NX. eapply rpres_rw_cells; [exact ZP| | exact R| exact NX]. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| exact D]. }
     
    assert (TCB : forall A (n : nat) bs, rw_cells psegsS m A [CB n bs] ->
              disjoint_from [(ac_sp F + 216, ac_sp F + 224); (ac_sp F + 480, ac_sp F + 1128); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat n) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat n) ->
              (forall a, A <= a < A + Z.of_nat n -> ~ (r3_winS (ac_sp F) a \/ sys_winS a)) ->
              rw_cells psegsS m' A [CB n bs]).
    { intros A n bs H D R NX. assert (E : Z.of_nat (cells_size [CB n bs]) = Z.of_nat n) by (cbn [cells_size csize fold_right]; rewrite ?Nat.add_0_r; reflexivity).
      apply (T _ _ H); rewrite E; assumption. }
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    apply evt_done. do 21 eexists. split; [rewrite N4; reflexivity|]. split; [exact FRM|].
    split.
    {  
      exists (set_arena (fresh_vmcS (ac_k F) (d_alloc_n d)) A4 (8208 + 16400 + 32784 + 32784)), [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)],
             armed, far, pad1, pad2, p1, p2, p3, p4, A1, A2, A3, A4.
      rewrite ED. unfold begun_dS, zgrantS. subst dF. cbv delta [fresh_dstate]. dvcbn.
      split; [exact V'|].
      split. { abstract (unfold vm_rel, fresh_vmcS; dvcbn; rewrite ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8, ?N9, ?DP, ?DCF, ?(seed_of_byteS _ NB1);
               repeat (split; [first [reflexivity| destruct (k_terse K); reflexivity| unfold DSL_NONE; reflexivity| unfold S_FNV_BASIS, fnv_basis; reflexivity| exact hs_rel_empty16S]|]);
               reflexivity). }
      split. { cbv delta [fresh_dstate] in VMWF. dvcbn_in VMWF. cbn in VMWF.
               abstract (destruct VMWF; constructor; dvcbn; cbn; try assumption; lia). }
      split. {  
        unfold BCS in BLK1, BLK2, BLK3, BLK4. change (8208 - 16) with 8192 in BLK1. change (16400 - 16) with 16384 in BLK2. change (32784 - 16) with 32768 in BLK3, BLK4.
        apply (proj1 (rw_cells_app psegsS m' A4 [C8 (Z_to_bv 64 A3); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK4.
        apply (proj1 (rw_cells_app psegsS m' A3 [C8 (Z_to_bv 64 A2); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK3.
        apply (proj1 (rw_cells_app psegsS m' A2 [C8 (Z_to_bv 64 A1); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])) in BLK2.
        apply (proj1 (rw_cells_app psegsS m' A1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])) in BLK1.
        destruct BLK1 as [H1 _]. destruct BLK2 as [H2 _]. destruct BLK3 as [H3 _]. destruct BLK4 as [H4 _].
        abstract (
        cbn; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A3; split; [exact H4|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A2; split; [exact H3|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A1; split; [exact H2|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists 0; split; [exact H1|]; reflexivity). }
      split; [reflexivity|]. split; [reflexivity|].
      split. { eapply RHEAP_perm; [exact HP'|].
               apply (Permutation_app_comm [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (ac_lb F)). }
      assert (SPLIT : forall A x y n, 0 <= n -> rw_cells psegsS m' A [C8 x; C8 y; CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
                      rw_cells psegsS m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).
      { intros A x y n N0 H. apply (proj1 (rw_cells_app psegsS m' A [C8 x; C8 y] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in H.
        destruct H as [_ H]. cbn [cells_size csize Nat.add] in H. replace (A + Z.of_nat 16) with (A + 16) in H by lia. exact H. }
      unfold BCS in BLK1, BLK2, BLK3, BLK4. change (8208 - 16) with 8192 in BLK1. change (16400 - 16) with 16384 in BLK2. change (32784 - 16) with 32768 in BLK3, BLK4.
      split; [apply (SPLIT _ _ _ 8192 ltac:(lia) BLK1)|]. split; [apply (SPLIT _ _ _ 16384 ltac:(lia) BLK2)|].
      split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK3)|]. split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK4)|].
      split; [exact AR|]. split; [exact FAR|]. split; [exact L1|]. split; [exact L2|]. split; [exact STC'|].
       
      unfold aef_cells. dvcbn. rewrite <- DCF.
      split. { split; [| split; [exact AEF'| split]].
        - abstract (apply (T _ _ AEF1); [cbn; lia| crngS| nwinS]).
        - abstract (apply (T _ _ AEF3); [cbn; lia| crngS| nwinS]).
        - exists rest. split; [exact LR|].
          abstract (apply (TCB _ 4096%nat _ AEF4); change (Z.of_nat 4096%nat) with 4096; [cbn; lia| crngS| nwinS]). }
      split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
               exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
               - abstract (apply (T _ _ F1); [cbn; lia| crngS| nwinS]).
               - abstract (apply (TCB _ 1024%nat _ F3); change (Z.of_nat 1024%nat) with 1024; [cbn; lia| crngS| nwinS]). }
      assert (TB : forall A bs, bytes_at psegsS m A bs -> blk_addr (ac_buf F) <= A -> A + zlength bs <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                   bytes_at psegsS m' A bs).
      { intros A bs H LO HI. unfold zlength in HI. eapply rpres_bytes_at; [exact ZP| | |].
        - eapply bytes_at_transport; [exact H| exact MU1| cbn; lia].
        - right; right. exists (ac_buf F). split; [exact INB| lia].
        - nwinS. }
      split. { abstract (rewrite <- DP; apply (TB _ _ PAY); [lia| unfold zlength; rewrite to_bytes_length; rewrite DP; unfold zlength in *; lia]). }
      split. { abstract (apply (TB _ _ CFG); [lia| unfold zlength; rewrite to_bytes_length; rewrite DCF; unfold zlength in *; lia]). }
      split; [exact IB1|]. split; [first [exact IB2| rewrite DCF in IB2; exact IB2]|]. split; [first [exact IB3| rewrite DP in IB3; exact IB3]|].
      split; [exact ERR'|].
      split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
               - abstract (apply (T _ _ U1); [cbn; lia| crngS| nwinS]).
               - abstract (apply (T _ _ U2); [cbn; lia| crngS| nwinS]). }
      split. { abstract (unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *; intros a Ha; eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| nwinS|];
               rewrite <- (UR a Ha); apply MU1; unfold wz; rewrite unsigned_lit by lia; cbn; lia). }
      split; [exact SY'|].
      split. { unfold sbufs_cellsS in *. destruct SBF as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
               split; [| split; [| split]].
               - exists io. abstract (apply (TCB _ 32769%nat _ B1); rewrite ?of_nat_32769S; [unfold S_SC_IO; cbn; lia| unfold S_SC_IO; crngS| unfold S_SC_IO; nwinS]).
               - exists fb. abstract (apply (TCB _ 65536%nat _ B2); rewrite ?of_nat_65536S; [unfold S_SC_FILE; cbn; lia| unfold S_SC_FILE; crngS| unfold S_SC_FILE; nwinS]).
               - exists sa. abstract (apply (TCB _ 40001%nat _ B3); rewrite ?of_nat_40001S; [unfold S_SC_ASTR; cbn; lia| unfold S_SC_ASTR; crngS| unfold S_SC_ASTR; nwinS]).
               - exists sw. abstract (apply (TCB _ 32768%nat _ B4); rewrite ?of_nat_32768S; [unfold S_SER_WIN; cbn; lia| unfold S_SER_WIN; crngS| unfold S_SER_WIN; nwinS]). }
      split; [exact NU'|].
      split; [exact MI'|]. split; [exact ST'|]. exact AUX'. }
    split.
    {  
      split; [| split; [| split]].
      - abstract (exists scr; apply (T _ _ SCR); [cbn; lia| left; lia| nwinS]).
      - abstract (unfold SCONSTS, set_repS, S_BAND_OFF; cbn [ps_af ps_rep]; exact BD').
      - abstract (exists line; apply (T _ _ LINE); [cbn; lia| left; lia| nwinS]).
      - abstract (unfold S_SAVES_OFF; apply (T _ _ SAV); [unfold sv_cellsS, saves_cells; cbn; lia| left; lia| unfold sv_cellsS, saves_cells; nwinS]). }
    

    assert (HPL : RHEAP st (ac_lb F ++ []) m) by (rewrite app_nil_r; exact HP).
    assert (HPL1 : RHEAP st (ac_lb F ++ []) m1) by (rewrite app_nil_r; exact HP1).
    assert (PR1 : presS F (winSpS F) m m1).
    { apply (presS_of_munch2 F st [] m m1 _ HPL CE ltac:(lia) MU1 WM1).
      apply Forall_cons; [left; cbn [fst snd]; unfold S_TR_FRAME; lia|].
      apply Forall_cons; [left; cbn [fst snd]; unfold S_TR_FRAME; lia|].
      apply Forall_cons; [right; cbn [fst snd]; unfold PLIB_W_LO, PLIB_W_HI; lia|].
      apply Forall_nil. }
    assert (PR2 : presS F (winSpS F) m1 m').
    { apply (presS_of_rpres F st [] (fun a => r3_winS (ac_sp F) a \/ sys_winS a) m1 m' HPL1 ZP ltac:(unfold S_DS_FRAME; lia)).
      unfold r3_winS, vwin_alS, sys_winS, winFS, plib_wS, PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, S_TR_FRAME, PDSL_STATICS.
      intros a [[Xa|Xa]|Xa]; [left; lia| right; left; lia| right; left; lia]. }
    eapply presS_trans; [exact PR1| exact PR2].
  Qed.
End FrRepS.
