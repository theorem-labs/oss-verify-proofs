(*                          (api r2          PLAIN, pin            , lps         ): the proof of target_run segment P_S02_R,
   frag_R_stmtP (D17b/DP/Tr2/Seg/P_S02_R.v, fixed statement, not edited): target_run+0x1a0 (the repeat head) -> target_run+0x39c
   (the loop head), or, for an empty payload, through dsl_unreached's entry target_run+0x3c00 -> target_run+0x3c84 (teardown).
                   11-15                       (frag_R_proof), read from its plain-tactic source in w2, with the r2 frame
   (Tr2/PSpFrame: frame 1328, band A @80, rep @216, FNV prime @272, V @520) and registers.  The machine walk (11-15 P_tr_R.v:
   tr_Rpre, tr_Z1 .. tr_Z4, tr_R3, r2 offsets) is the library module D17b/DP/Tr2/Sp/P_tr_R.v (   , published through       ).
   Version 2: version 1 (            , self-contained) with the walk moved out to Tr2/Sp/P_tr_R; frag_R_proof's text unchanged.
   Section hypotheses (R1,    ):
     LR_HP_NONE : the lr_hp_none field of Tr2/ArmStmtP.arm_machP; 11-15: AMP : arm_machP (P_fr_rep.v:45), used only as
                  lr_hp_none (P_fr_rep.v:70, hs_rel_empty16);
     MALLOC : rmalloc_stmt (11-15 P_fr_rep.v:46 and P_tr_R.v:224). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import F_memset F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ExitKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_tr_R.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S02_R.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** ** frag_R (11-15 P_fr_rep.v, r2 frame) *)
(* ===================================================================== *)
Section CtxFacts.
  Context {rc : runConstT}.
  (** the six conjuncts of [pactx_ok] this proof uses (robust to a conjunct added to [pactx_ok], RULING R6) *)
  Lemma pactx_facts : forall F : actxP, pactx_ok F ->
    ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
    /\ In (ac_buf F) (ac_lb F).
  Proof. intros F H. unfold pactx_ok in H. tauto. Qed.
End CtxFacts.

Section FrRep.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** RULING      the [lr_hp_none] field of Tr2/ArmStmtP.arm_machP (11-15: AMP : arm_machP, P_fr_rep.v:45; used only here, l.70) *)
  Hypothesis LR_HP_NONE : forall pv, hp None pv <-> pv = 0.
  (** 11-15 P_fr_rep.v:46 (and P_tr_R.v:224) *)
  Hypothesis MALLOC : rmalloc_stmt.

  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the band's run inputs are in range ([pconst_ok]) *)
  Lemma pconst_ok_of : forall F K s,
    spctx_ok F K -> slots_inv F K s -> 0 < blk_addr (ac_buf F) -> blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP -> pconst_ok (ac_k F).
  Proof.
    intros F K s (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS) (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9) BA BE.
    pose proof ATOP_hi as AH.
    assert (SR : 0 <= seed_of (nth 1 (k_cfg K) 0) < 2^64).
    { unfold seed_of. assert (B : 0 <= nth 1 (k_cfg K) 0 < 256).
      { destruct (le_lt_dec (length (k_cfg K)) 1) as [LE|LT]; [rewrite nth_overflow by lia; lia|].
        exact (proj1 (Forall_forall _ _) FB2 _ (nth_In _ _ LT)). }
      assert (X : 0 <= Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0) < 2^64) by (apply PropExec.Z_lxor_range; lia).
      destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 (k_cfg K) 0)) 0); lia. }
    unfold pconst_ok. rewrite N2, N3, N4, N5, N9. unfold zlength in *. repeat split; lia.
  Qed.

  Lemma hs_rel_empty16 : hs_rel hp (repeatN 16 h_empty) (repeat hzero 16).
  Proof.
    pose proof (proj2 (LR_HP_NONE 0) eq_refl) as H0.
    cbn. unfold hzero. repeat split; cbn; try reflexivity; try lia; exact H0.
  Qed.

  Ltac nwin := unfold r3_win, vwin_al, PDSL_STATICS; cbn; intros; lia.
  Ltac crng := unfold rclient_range, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PGOT_STDOUT, PSTDOUT_CONST; right; left; cbn; lia.

  Lemma frag_R_proof : frag_R_stmtP zstepD zkill_def zkill_inf zser_def zser_inf hp.
  Proof.
    unfold frag_R_stmtP. intros F K d st m s sv rep x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 FR fc
      SP RH SPR SL DP DCF DA VMWF RR FRM.
    destruct RH as ((vjunk & VJ & VJS) & (armed & far & pad1 & pad2 & AR & FAR & L1 & L2 & STC) & HP & (errv & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX)).
    pose proof SP as (AOK & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KR & KS).
    pose proof (pactx_facts F AOK) as (A16 & CE & ALO & AAB & AB47 & INB).
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5).
    pose proof SL as (N1 & N2 & N3 & N4 & N5 & N6 & N7 & N8 & N9).
    pose proof SPR as ((scr & SCR) & (BD & PRM) & (hn & HN) & (line & LINE) & (loc & LOC) & SAV).
    unfold P_BAND_OFF, P_PRIME_OFF, P_HN_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, P_V_OFF in *.
    pose proof AEF as (AEF1 & AEF2 & AEF3 & rest & LR & AEF4).
    pose proof (vw_alloc_n _ VMWF) as AN. pose proof (vw_sched32 _ VMWF) as S32. cbv delta [fresh_dstate] in AN, S32. dvcbn_in AN. dvcbn_in S32.
    pose proof (pconst_ok_of F K s SP SL R1 R4) as KOK.
    pose proof (fresh_vmc_wf (ac_k F) (d_alloc_n d) KOK AN) as WFC.
    pose proof KOK as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    unfold hregsP, lregsP, wz in *.
    (* the model's head: d0 <- getD ;; putD fresh ;;; z_begin *)
    unfold rinitD. apply implM_getD. apply implMD_put_bind. cbn [dtD_begin zlib_targetDP zlib_targetD].
    set (dF := fresh_dstate _ _ _ _ _ _ _ _ _ _ _ _) in VMWF |- *.
    (* machine: rep, memset V, field stores, alloc_base, memset ihdr *)
    apply implM_prefix. rewrite <- N2.
    eapply (tr_Rpre _ (ac_sp F) rep (d_alloc_n d) (ps_af s) (ps_rep s) (ac_k F) vjunk armed far 0 0 0 0 pad1 pad2 (repeat (Z_to_bv 8 0) 48) (Z_to_bv 64 (d_sched32 d)) m FR fc);
      [abstract lia| abstract lia| exact A16| exact RR| abstract lia| exact KOK| exact L1| exact L2| apply repeat_length| exact AR| rewrite FAR; lia
      | lia| lia| lia| lia| exact BD| exact VJ| exact VJS| exact STC| exact AEF2| exact MEMI|].
    intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V1 BD1 STC1 AEF1' MU1 WM1 MI1. apply evt_done.
    assert (HP1 : RHEAP st (ac_lb F) m1).
    { abstract (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]; constructor; [left; cbn; lia|]; constructor; [left; cbn; lia|];
      constructor; [right; left; unfold PDSL_STATICS, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; cbn; lia| constructor]). }
    assert (AUX1 : rauxv_ok m1 (ac_ab F)).
    { abstract (eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1|]; unfold PDSL_STATICS, RAUXV_CELL;
      constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]). }
    assert (ST1 : stk psegs m1 (ac_lo F) (ac_sp F)) by abstract (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]).
    assert (ERR1 : rw_cells psegs m1 RERRNO [C4 errv]).
    { abstract (unfold RERRNO in *; eapply rw_cells_transport; [exact ERR| exact MU1| exact WM1| unfold PDSL_STATICS; cbn; lia]). }
    (* dsl_begin's four allocations, then the loop test (and, empty program only, dsl_unreached's entry) *)
    eapply implM_post_evt.
    { eapply (tr_R3 MALLOC (ac_sp F) (ac_lo F) (ac_ab F) (d_alloc_n d) (ps_af s) rep (ac_k F) dF st (ac_lb F) armed far 0 0 0 0 pad1 pad2 (Z_to_bv 64 (d_sched32 d)) m1 FR fc errv);
        [abstract (unfold RMALLOC_STACK; lia)| abstract lia| exact AB47| exact A16| exact KOK| abstract lia| reflexivity| reflexivity| exact L1| exact L2| exact AR| rewrite FAR; lia| lia| lia| lia| lia
        | exact V1| exact BD1| exact STC1| exact AEF1'| exact HP1| exact AUX1| exact ST1| exact CE| abstract lia| abstract (unfold RMALLOC_STACK; lia)| exact ERR1| exact MI1| exact FRM]. }
    cbv beta. intros [[] d''] st' ms' PO. unfold tr_R3_post in PO. cbn [snd] in PO.
    destruct PO as (p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & z1 & z5 & z6 & z7 & z13 & z14 & z15 & z16 & z17 & z18 & z28 & z29 & z30 & z31 & m' & errv' & ED & -> & V' & BR1 & BR2 & BR3 & BR4
                    & HP' & BLK1 & BLK2 & BLK3 & BLK4 & BD' & STC' & AEF' & MI' & ST' & ERR' & AUX' & SOE & ZP).
    pose proof BR1 as (B1a & _ & _ & B1d & _). pose proof BR2 as (B2a & _ & _ & B2d & _). pose proof BR3 as (B3a & _ & _ & B3d & _). pose proof BR4 as (B4a & _ & _ & B4d & _).
    (* the two transports every surviving chunk takes: tr_Rpre's footprint (rep slot, V, ihdr), then the allocations' [rpres] *)
    assert (T : forall A cs, rw_cells psegs m A cs ->
              disjoint_from [(ac_sp F + 216, ac_sp F + 224); (ac_sp F + 520, ac_sp F + 1168); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat (cells_size cs)) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat (cells_size cs)) ->
              (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ r3_win (ac_sp F) a) ->
              rw_cells psegs m' A cs).
    { intros A cs H D R NX. eapply rpres_rw_cells; [exact ZP| | exact R| exact NX]. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| exact D]. }
    (* the same for one byte chunk, stated on its length only (keeps the chunk's bytes out of the side goals) *)
    assert (TCB : forall A (n : nat) bs, rw_cells psegs m A [CB n bs] ->
              disjoint_from [(ac_sp F + 216, ac_sp F + 224); (ac_sp F + 520, ac_sp F + 1168); (PDSL_STATICS + 40, PDSL_STATICS + 88)] A (Z.of_nat n) ->
              rclient_range (ac_lb F) (ac_sp F) A (Z.of_nat n) ->
              (forall a, A <= a < A + Z.of_nat n -> ~ r3_win (ac_sp F) a) ->
              rw_cells psegs m' A [CB n bs]).
    { intros A n bs H D R NX. assert (E : Z.of_nat (cells_size [CB n bs]) = Z.of_nat n) by (cbn [cells_size csize fold_right]; rewrite ?Nat.add_0_r; reflexivity).
      apply (T _ _ H); rewrite E; assumption. }
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    apply evt_done. do 21 eexists. split; [rewrite N4; reflexivity|]. split; [exact FRM|].
    split.
    { (* BegunP *)
      exists (set_arena (fresh_vmc (ac_k F) (d_alloc_n d)) A4 90176), [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)],
             armed, far, pad1, pad2, p1, p2, p3, p4, A1, A2, A3, A4.
      rewrite ED. unfold begun_d, zgrant. subst dF. cbv delta [fresh_dstate]. dvcbn.
      split; [exact V'|].
      (* [abstract]: kernel-checked here, not in the final Qed (    sentence gate) *)
      split. { abstract (unfold vm_rel, fresh_vmc; dvcbn; rewrite ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8, ?N9, ?DP, ?DCF;
               repeat (split; [first [reflexivity| destruct (k_terse K); reflexivity| unfold DSL_NONE; reflexivity| unfold P_FNV_BASIS, fnv_basis; reflexivity| exact hs_rel_empty16]|]);
               reflexivity). }
      split. { cbv delta [fresh_dstate] in VMWF. dvcbn_in VMWF. cbn in VMWF.
               abstract (destruct VMWF; constructor; dvcbn; cbn; try assumption; lia). }
      split. { (* arena_chain *)
        unfold BC in BLK1, BLK2, BLK3, BLK4. change (8208 - 16) with 8192 in BLK1. change (16400 - 16) with 16384 in BLK2. change (32784 - 16) with 32768 in BLK3, BLK4.
        apply (proj1 (rw_cells_app psegs m' A4 [C8 (Z_to_bv 64 A3); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK4.
        apply (proj1 (rw_cells_app psegs m' A3 [C8 (Z_to_bv 64 A2); C8 (Z_to_bv 64 32784)] [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))])) in BLK3.
        apply (proj1 (rw_cells_app psegs m' A2 [C8 (Z_to_bv 64 A1); C8 (Z_to_bv 64 16400)] [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))])) in BLK2.
        apply (proj1 (rw_cells_app psegs m' A1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 8208)] [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))])) in BLK1.
        destruct BLK1 as [H1 _]. destruct BLK2 as [H2 _]. destruct BLK3 as [H3 _]. destruct BLK4 as [H4 _].
        abstract (
        cbn; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A3; split; [exact H4|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A2; split; [exact H3|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists A1; split; [exact H2|];
        split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|]; exists 0; split; [exact H1|]; reflexivity). }
      split; [reflexivity|]. split; [reflexivity|].
      split. { eapply RHEAP_perm; [exact HP'|].
               apply (Permutation_app_comm [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (ac_lb F)). }
      assert (SPLIT : forall A x y n, 0 <= n -> rw_cells psegs m' A [C8 x; C8 y; CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
                      rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]).
      { intros A x y n N0 H. apply (proj1 (rw_cells_app psegs m' A [C8 x; C8 y] [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))])) in H.
        destruct H as [_ H]. cbn [cells_size csize Nat.add] in H. replace (A + Z.of_nat 16) with (A + 16) in H by lia. exact H. }
      unfold BC in BLK1, BLK2, BLK3, BLK4. change (8208 - 16) with 8192 in BLK1. change (16400 - 16) with 16384 in BLK2. change (32784 - 16) with 32768 in BLK3, BLK4.
      split; [apply (SPLIT _ _ _ 8192 ltac:(lia) BLK1)|]. split; [apply (SPLIT _ _ _ 16384 ltac:(lia) BLK2)|].
      split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK3)|]. split; [apply (SPLIT _ _ _ 32768 ltac:(lia) BLK4)|].
      split; [exact AR|]. split; [exact FAR|]. split; [exact L1|]. split; [exact L2|]. split; [exact STC'|].
      (* BaseP *)
      exists errv'. unfold aef_cells. dvcbn. rewrite <- DCF.
      split. { split; [| split; [exact AEF'| split]].
        - abstract (apply (T _ _ AEF1); [cbn; lia| crng| nwin]).
        - abstract (apply (T _ _ AEF3); [cbn; lia| crng| nwin]).
        - exists rest. split; [exact LR|].
          abstract (apply (TCB _ 4096%nat _ AEF4); change (Z.of_nat 4096%nat) with 4096; [cbn; lia| crng| nwin]). }
      split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
               exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
               - abstract (apply (T _ _ F1); [cbn; lia| crng| nwin]).
               - abstract (apply (TCB _ 1024%nat _ F3); change (Z.of_nat 1024%nat) with 1024; [cbn; lia| crng| nwin]). }
      assert (TB : forall A bs, bytes_at psegs m A bs -> blk_addr (ac_buf F) <= A -> A + zlength bs <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
                   bytes_at psegs m' A bs).
      { intros A bs H LO HI. unfold zlength in HI. eapply rpres_bytes_at; [exact ZP| | |].
        - eapply bytes_at_transport; [exact H| exact MU1| cbn; lia].
        - right; right. exists (ac_buf F). split; [exact INB| lia].
        - nwin. }
      split. { abstract (rewrite <- DP; apply (TB _ _ PAY); [lia| unfold zlength; rewrite to_bytes_length; rewrite DP; unfold zlength in *; lia]). }
      split. { abstract (apply (TB _ _ CFG); [lia| unfold zlength; rewrite to_bytes_length; rewrite DCF; unfold zlength in *; lia]). }
      split; [exact IB1|]. split; [first [exact IB2| rewrite DCF in IB2; exact IB2]|]. split; [first [exact IB3| rewrite DP in IB3; exact IB3]|]. split; [exact ERR'|].
      split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
               - abstract (apply (T _ _ U1); [cbn; lia| crng| nwin]).
               - abstract (apply (T _ _ U2); [cbn; lia| crng| nwin]). }
      split. { abstract (unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *; intros a Ha; eapply rpres_none; [exact ZP| lia| right; left; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia| unfold r3_win, vwin_al, PDSL_STATICS; cbn; lia|];
               rewrite <- (UR a Ha); apply MU1; unfold wz; rewrite unsigned_lit by lia; cbn; lia). }
      split; [exact MI'|]. split; [exact ST'|]. exact AUX'. }
    split.
    { (* spriv: scratch, band + prime, hn, line, locals, saves *)
      split; [| split; [| split; [| split; [| split]]]].
      - abstract (exists scr; apply (T _ _ SCR); [cbn; lia| left; lia| nwin]).
      - abstract (unfold PCONSTS, set_rep; cbn [ps_af ps_rep]; split; [exact BD'| apply (T _ _ PRM); [cbn; lia| left; lia| nwin]]).
      - abstract (exists hn; apply (T _ _ HN); [cbn; lia| left; lia| nwin]).
      - abstract (exists line; apply (T _ _ LINE); [cbn; lia| left; lia| nwin]).
      - abstract (exists loc; apply (T _ _ LOC); [cbn; lia| left; lia| nwin]).
      - abstract (apply (T _ _ SAV); [cbn; lia| left; lia| nwin]). }
    (* presP *)
    abstract (eapply presP_trans;
      [ (eapply (presP_of_munch2 F st []);
           [rewrite app_nil_r; exact HP| exact CE| lia| exact MU1| exact WM1
           | constructor; [left; cbn; lia| constructor; [left; cbn; lia| constructor; [right; unfold PLIB_W_LO, PLIB_W_HI; cbn; lia| constructor]]]])
      | (eapply (presP_of_rpres F st []);
           [rewrite app_nil_r; exact HP1| exact ZP| lia
           | unfold r3_win, vwin_al, winF, plib_w, PLIB_W_LO, PLIB_W_HI, PDSL_STATICS, P_TR_FRAME; intros a [Xa|Xa]; [left; lia| right; left; lia]]) ]).
  Qed.
End FrRep.
