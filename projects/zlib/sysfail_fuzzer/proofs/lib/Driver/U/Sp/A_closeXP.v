(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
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



Definition hook_XP (a : Z) : Prop :=
  (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (AddrUS.d_fa_n <= a < AddrUS.d_fa_n + AddrUS.dz_fa_n).

 
Definition lupXH (lo sp : Z) (XL : Z -> Prop) (a : Z) : Prop := lupX lo sp XL a \/ hook_XP a.

 
Lemma hook_X_img : forall a, hook_XP a -> AddrUS.seg2_lo <= a /\ AddrUS.img_lo <= a < AddrUS.img_hi.
 
  Proof. intros a [H|H]; unfold PAEF_BLOCK in H; lia. Qed.

Section CloseHookX.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Section TransportsLX.
    Variables (lo sp SPR : Z) (XL : Z -> Prop) (st : PState) (LB LA LBL LBR : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis XLH : libdom LA LBL XL.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp - SU_DS_FRAME.    
    Hypothesis PR : rpres (LB ++ LA ++ LBR) SPR (lupXH lo sp XL) m m'.    

    Let ND := RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP.    

    Lemma In_LBL_LX : forall b, In b LBL -> In b L.  Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. right. exact Hb. Qed.
    Lemma In_LA_LX : forall b, In b LA -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. left. exact Hb. Qed.
    Lemma In_LB_LX : forall b, In b LB -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. left. exact Hb. Qed.

     
    Lemma blk_not_hook : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b -> ~ hook_XP a.
     
  Proof.
      intros b a Hb Ha HX. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      pose proof (hook_X_img a HX). lia.
    Qed.

    Lemma pl_imgX : forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> AddrUS.seg2_lo <= a -> ~ ralloc_static a -> ~ hook_XP a ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros a Ha H35 NS NH. pose proof ATOP_lo as AL. apply PR; [lia| right; left; split; [lia| exact NS]|].
      intros [[X|X]|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia| pose proof (xl_heap XL st LB LA LBL m HP XLH a X); lia| exact (NH X)].
    Qed.

    Lemma pl_blkLBX : forall b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LB_LX b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [lia| right; right; exists b; split; [apply in_or_app; left; exact Hb| exact Ha]|].
      intros [[X|X]|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia| | exact (blk_not_hook b a (In_LB_LX b Hb) Ha X)].
      revert X. apply (xl_not_in XL st LB LA LBL m HP XLH b); [exact (In_LB_LX b Hb)| | | exact Ha].
      - intros HbL. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_intror HbL)))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_lib_arena _ _ HbA))))).
    Qed.

    Lemma pl_hdrX : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_LX b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [lia| right; right; exists b; split; [apply in_or_app; right; apply in_or_app; left; exact Hb| lia]|].
      intros [[X|X]|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia| | exact (blk_not_hook b a (In_LA_LX b Hb) ltac:(lia) X)].
      destruct (XLH a X) as [(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. unfold L in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND. rewrite map_app in ND.
          apply (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. exact (in_map _ _ _ Hb2). }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_LX b Hb) (In_LBL_LX _ Hb2) NE). lia.
      - destruct (bptr_eq_dec (blk_id b) (blk_id b2)) as [E|NE].
        + pose proof (nodup_map_inj blk_id L b b2 ND (In_LA_LX b Hb) (In_LA_LX _ (In_lib_arena _ _ Hb2)) E) as ->. lia.
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_LX b Hb) (In_LA_LX _ (In_lib_arena _ _ Hb2)) NE). lia.
    Qed.

    Lemma pl_scrX : forall b a, In b (scr_tail LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (In_scr_tail _ _ Hb) as HbA.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_LX b HbA)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [lia| right; right; exists b; split; [apply in_or_app; right; apply in_or_app; left; exact HbA| exact Ha]|].
      intros [[X|X]|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia| | exact (blk_not_hook b a (In_LA_LX b HbA) Ha X)].
      revert X. apply (xl_not_in XL st LB LA LBL m HP XLH b); [exact (In_LA_LX b HbA)| | | exact Ha].
      - intros HbL. exact (lbl_not_tail st LB LA LBL m b HP HbL Hb).
      - intros HbR. exact (lib_arena_not_tail st LB LA LBL m b HP HbR Hb).
    Qed.

    Lemma arena_chain_LX : forall head ar LA', arena_chain psegsUS m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegsUS m' head ar LA'.
     
  Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply (rw_cells_agree' m m'); [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pl_hdrX (b', A, sz)); [apply SUB; left; reflexivity| cbn; lia| cbn; lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma img_cells_LX : forall A cs, rw_cells psegsUS m A cs -> AddrUS.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrUS.img_hi ->
      (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
      (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
      (A + Z.of_nat (cells_size cs) <= AddrUS.d_fa_n \/ AddrUS.d_fa_n + AddrUS.dz_fa_n <= A) ->
      (A + Z.of_nat (cells_size cs) <= PAEF_BLOCK + 8 \/ PAEF_BLOCK + 12 <= A) ->
      rw_cells psegsUS m' A cs.
     
  Proof.
      intros A cs RW H1 H2 H3 H4 H5 H6 H7 H8. eapply (rw_cells_agree' m m'); [exact RW|]. intros a Ha.
      apply pl_imgX; unfold ralloc_static, hook_XP; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; lia.
    Qed.

    Lemma scratch_ok_LX : forall (d d' : DS), scratch_ok m d LA -> d_t d' = d_t d -> scratch_ok m' d' LA.
     
  Proof.
      intros d d' (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3) ET.
      unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (TL : scr_tail LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
      { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
        rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
      assert (IN1 : In (p1, A1, 8208) (scr_tail LA)) by (rewrite TL; right; right; left; reflexivity).
      assert (IN2 : In (p2, A2, 16400) (scr_tail LA)) by (rewrite TL; right; left; reflexivity).
      assert (IN3 : In (p3, A3, 32784) (scr_tail LA)) by (rewrite TL; left; reflexivity).
      split. { unfold PDSL_STATICS in *. eapply img_cells_LX; [exact SC| | | | | | | |]; cbn [cells_size csize Nat.add];
               unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; lia. }
      split. { eapply (rw_cells_agree' m m'); [exact J1|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192. intros a Ha. apply (pl_scrX (p1, A1, 8208)); [exact IN1| cbn; lia]. }
      split. { eapply (rw_cells_agree' m m'); [exact J2|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384. intros a Ha. apply (pl_scrX (p2, A2, 16400)); [exact IN2| cbn; lia]. }
      eapply (rw_cells_agree' m m'); [exact J3|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768. intros a Ha. apply (pl_scrX (p3, A3, 32784)); [exact IN3| cbn; lia].
    Qed.

    Lemma ustdout_ptr_cells_LX : stdout_ptr_cells m -> stdout_ptr_cells m'.
     
  Proof.
      intros [U1 U2]. split.
      - eapply (rw_cells_agree' m m'); [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - eapply (rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
    Qed.

    Lemma urelro_cells0_LX : prelro_cells0 m -> prelro_cells0 m'.
     
  Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pl_imgX a ltac:(lia) ltac:(lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia)
                  ltac:(unfold hook_XP, PAEF_BLOCK; lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

     
    Lemma sys_cells_LX : forall (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
    Proof.
       
      intros z SC. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
      destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
      pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
      assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
      assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
      split; [| split; [| split; [| split; [| split]]]].
      - eapply (rw_cells_agree' m m'); [exact S1|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; lia.
      - eapply (rw_cells_agree' m m'); [exact S2|]. intros a Ha.
        rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC in Ha. unfold SysState.NFD in Ha.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; lia.
      - eapply (rw_cells_agree' m m'); [exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 in Ha by reflexivity.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; lia.
      - eapply (rw_cells_agree' m m'); [exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 in Ha by (vm_compute; reflexivity).
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; lia.
      - exists junk. eapply (rw_cells_agree' m m'); [exact S5|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 in Ha by reflexivity.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; lia.
      - exact WF.
    Qed.
    Lemma sbufs_cellsSU_LX : sbufs_cellsSU m -> sbufs_cellsSU m'.
    Proof.
       
      intros ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)). unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply (rw_cells_agree' m m'); [exact B1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity). apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - exists fb. eapply (rw_cells_agree' m m'); [exact B2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity). apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - exists sa. eapply (rw_cells_agree' m m'); [exact B3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity). apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - exists sw. eapply (rw_cells_agree' m m'); [exact B4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity). apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
    Qed.

    Lemma astr_okSU_LX : astr_okSU m -> astr_okSU m'.
     
    Proof.
      intros (saK & CK & AOKK). exists saK. split; [| exact AOKK]. unfold SU_SC_ASTR in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_supd.rw_cells_agree' m m'); [exact CK|]. intros a Ha.
      replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity).
      apply pl_imgX; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static, hook_XP, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.PAEF_BLOCK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia.
    Qed.

    Lemma bytes_at_LBX : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegsUS m A bs -> bytes_at psegsUS m' A bs.
     
  Proof.
      intros b A bs Hb LOb HIb BA. eapply (bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLBX b); [exact Hb| lia].
    Qed.

    Lemma stdout_file_LX : forall so, stdout_file m so -> stdout_file m' so.
     
  Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply (rw_cells_agree' m m'); [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - eapply (rw_cells_agree' m m'); [exact F3|]. intros a Ha. cbn in Ha.
        apply pl_imgX; unfold ralloc_static, hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
    Qed.

    Lemma pl_stackX : forall a, SPR <= a -> sp - SU_DS_FRAME + SU_DS_SAVES_OFF <= a -> ~ (sp + SU_V_OFF <= a < sp + SU_V_OFF + 648) -> a < 2^64 ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
     
  Proof.
      intros a H0 H1 H2 H3. unfold SU_V_OFF in H2. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_DS_FRAME, SU_DS_SAVES_OFF in H1, LOSP. apply PR; [lia| left; exact H0|].
      intros [[X|X]|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia| pose proof (xl_heap XL st LB LA LBL m HP XLH a X); lia| pose proof (hook_X_img a X); lia].
    Qed.
  End TransportsLX.

   
  Lemma minvc_close_hookX : forall F (d d' : DS) st st' m m' XL (c c' : vmc) LA LBL LBL' LBR SPR,
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    suactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBR) SPR (lupXH (ac_lo F) (ac_sp F) XL) m m' -> libdom LA LBL XL ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL') m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ->
    rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL' ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g)
      /\ astr_okSU m) ->    
    MemInvSUc librep hp F d' st' m' c'.
   
  Proof.
    intros F d d' st st' m m' XL c c' LA LBL LBL' LBR SPR V REL WF CH SCR HP PAY CFG IB1 IB2 IB3 UP UR SO SYS SB
           AOK PR XLH MI' ST' HSO HP' CB' AEF' ERR' AUX' LR' V' REL' WF' EAR EA ET EP EC G23.    
    destruct G23 as [G23 ASTRK].
    

    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_TR_FRAME, ARM_STACK_SU in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by lia.
    exists LA, LBL'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_LX(ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split; [eapply (scratch_ok_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); [exact SCR| exact ET]|].
    split; [exact HP'|].
    split; [exact CB'|].
    split; [exact LR'|].
    split; [exact AEF'|].
    split; [rewrite HSO; eapply (stdout_file_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_LBX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; lia| unfold zlength in *; rewrite to_bytes_length; lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_LBX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [rewrite ET; exact ERR'|].
    split; [eapply (ustdout_ptr_cells_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (urelro_cells0_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact UR|].
    split; [rewrite ET; eapply (sys_cells_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact SYS|].
    split; [eapply (sbufs_cellsSU_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact SB|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|]. split; [exact G23|].    
    eapply (astr_okSU_LX (ac_lo F) (ac_sp F) SPR XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); exact ASTRK.    
  Qed.

   
  Lemma presSU_supdX : forall F st LA LBL LBR XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBR) (ac_sp F - SU_DS_FRAME) (lupXH (ac_lo F) (ac_sp F) XL) m m' ->
    libdom LA LBL XL -> presSU F (winArmSU F) m m'.
   
  Proof.
    intros F st LA LBL LBR XL m m' HP AOK PR XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by lia.
     
    unfold pclientSU, winArmSU, winVSU, winDSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, SU_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stackX (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLBX (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_imgX (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME) XL st (ac_lb F) LA LBL LBR m m' HP XLH CE LOSP PR); [lia| lia| |].
      + intros R. apply NU. right. left. exact R.
      + intros HX. apply NU. left. unfold hook_XP, PAEF_BLOCK in HX. lia.
  Qed.

   
  Lemma presSU_callX : forall F st LA LBL LBR XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBR) (ac_sp F - SU_DS_FRAME) (fun a => XL a \/ hook_XP a) m m' ->
    libdom LA LBL XL -> presSU F (fun _ => False) m m'.
  Proof.
    

    intros F st LA LBL LBR XL m m' HP AOK PR XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU in *.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    unfold pclientSU, plib_wSU, GLOBALS_TOP, PRELRO_LO, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 _]|[HC|[HC NU]]].
    - apply PR; [exact Ha| left; exact H1|]. intros [X|X].
      + pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XLH a X). lia.
      + pose proof (hook_X_img a X). lia.
    - destruct HC as (b & Hb & Hr).
      apply PR; [exact Ha| right; right; exists b; split; [apply in_or_app; left; exact Hb| exact Hr]|]. intros [X|X].
      + revert X. apply (xl_not_in XL st (ac_lb F) LA LBL m HP XLH b); [apply in_or_app; left; exact Hb| | | exact Hr].
        * intros HbL. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_intror HbL)))).
        * intros HbA. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_lib_arena _ _ HbA))))).
      + exact (blk_not_hook st (ac_lb F) LA LBL m HP b a ltac:(apply in_or_app; left; exact Hb) Hr X).
    - apply PR; [exact Ha| right; left; split; [lia| intros R; apply NU; right; left; exact R]|]. intros [X|X].
      + pose proof (xl_heap XL st (ac_lb F) LA LBL m HP XLH a X). lia.
      + apply NU. left. unfold hook_XP, PAEF_BLOCK in X. lia.
  Qed.
End CloseHookX.
