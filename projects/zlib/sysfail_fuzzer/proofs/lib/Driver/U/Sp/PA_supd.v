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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).



Definition lupX (lo sp : Z) (XL : Z -> Prop) (a : Z) : Prop :=
  (lo <= a < sp - SU_DS_FRAME + SU_DS_SAVES_OFF \/ sp + SU_V_OFF <= a < sp + SU_V_OFF + 648) \/ XL a.

 
Definition libdom (LA LBL : list block) (XL : Z -> Prop) : Prop :=
  forall a, XL a -> (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b)
                    \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).

Lemma nodup_app_both : forall {B} (l1 l2 : list B) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros B l1 l2 x ND H1 H2. induction l1 as [|y l1 IH]; [destruct H1|]. cbn in ND. inversion ND as [|y' l' NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH ND' H1)].
Qed.

 
Lemma rw_cells_agree' : forall (m m' : mem) A cs,
  rw_cells psegsUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None)) ->
  rw_cells psegsUS m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & BB). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (BB i Hi). unfold mrd.
    rewrite cells_bytes_length in Hi by assumption. destruct (AG (A + Z.of_nat i) ltac:(Lia.lia)) as [E _]. rewrite E. reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct (AG (A + i) ltac:(Lia.lia)) as [_ W]. apply W, WW, Hi.
Qed.

Lemma bytes_at_agree' : forall (m m' : mem) A bs,
  bytes_at psegsUS m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegsUS m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  rewrite (AG (A + Z.of_nat i) ltac:(Lia.lia)). reflexivity.
Qed.

Section ASupd.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Section TransportsL.
    Variables (lo sp : Z) (XL : Z -> Prop) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis XLH : libdom LA LBL XL.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp - SU_DS_FRAME.    
    Hypothesis PR : rpres L (sp - SU_DS_FRAME) (lupX lo sp XL) m m'.

    Let ND := RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP.

    Lemma In_LBL_L : forall b, In b LBL -> In b L.  Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. right. exact Hb. Qed.
    Lemma In_LA_L : forall b, In b LA -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. left. exact Hb. Qed.
    Lemma In_LB_L : forall b, In b LB -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. left. exact Hb. Qed.

     
    Lemma xl_heap : forall a, XL a -> a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a).
    Proof.
      intros a Ha. destruct (XLH a Ha) as [(b & Hb & Hr)|(b & Hb & Hr)].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LBL_L b Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_L b (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    Qed.

     
    Lemma pl_img : forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> AddrUS.seg2_lo <= a -> ~ ralloc_static a ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia|]. pose proof (xl_heap a X). Lia.lia.
    Qed.

     
    Lemma xl_not_in : forall b a, In b L -> ~ In b LBL -> ~ In b (lib_arena LA) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ XL a.
    Proof.
      intros b a Hb N1 N2 Hr Xa. destruct (XLH a Xa) as [(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N1. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LBL_L _ Hb2) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LBL_L _ Hb2) NE). Lia.lia.
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N2. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LA_L _ (In_lib_arena _ _ Hb2)) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LA_L _ (In_lib_arena _ _ Hb2)) NE). Lia.lia.
    Qed.

     
    Lemma pl_blkLB : forall b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LB_L b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LB_L b Hb)| exact Ha]|].
      intros [X|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia|]. revert X. apply (xl_not_in b); [exact (In_LB_L b Hb)| | | exact Ha].
      - intros HbL. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_intror HbL)))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_lib_arena _ _ HbA))))).
    Qed.

     
    Lemma pl_hdr : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_L b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LA_L b Hb)| Lia.lia]|].
      intros [X|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia|]. destruct (XLH a X) as [(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. unfold L in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND. rewrite map_app in ND.
          apply (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. exact (in_map _ _ _ Hb2). }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_L b Hb) (In_LBL_L _ Hb2) NE). Lia.lia.
      - destruct (bptr_eq_dec (blk_id b) (blk_id b2)) as [E|NE].
        + pose proof (nodup_map_inj blk_id L b b2 ND (In_LA_L b Hb) (In_LA_L _ (In_lib_arena _ _ Hb2)) E) as ->. Lia.lia.
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_L b Hb) (In_LA_L _ (In_lib_arena _ _ Hb2)) NE). Lia.lia.
    Qed.

     
    Lemma pl_scr : forall b a, In b (scr_tail LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (In_scr_tail _ _ Hb) as HbA.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_L b HbA)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LA_L b HbA)| exact Ha]|].
      intros [X|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia|]. revert X. apply (xl_not_in b); [exact (In_LA_L b HbA)| | | exact Ha].
      - intros HbL. exact (lbl_not_tail st LB LA LBL m b HP HbL Hb).
      - intros HbR. exact (lib_arena_not_tail st LB LA LBL m b HP HbR Hb).
    Qed.

    Lemma arena_chain_L : forall head ar LA', arena_chain psegsUS m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegsUS m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply (rw_cells_agree' m m'); [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pl_hdr (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma img_cells_L : forall A cs, rw_cells psegsUS m A cs -> AddrUS.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrUS.img_hi ->
      (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
      (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
      rw_cells psegsUS m' A cs.
    Proof.
      intros A cs RW H1 H2 H3 H4 H5 H6. eapply (rw_cells_agree' m m'); [exact RW|]. intros a Ha.
      apply pl_img; unfold ralloc_static; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; Lia.lia.
    Qed.

    Lemma scratch_ok_L : forall (d d' : DS), scratch_ok m d LA -> d_t d' = d_t d -> scratch_ok m' d' LA.
    Proof.
      intros d d' (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3) ET.
      unfold scratch_ok. rewrite ET. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (TL : scr_tail LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
      { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by Lia.lia.
        rewrite skipn_app, skipn_all2 by Lia.lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by Lia.lia. reflexivity. }
      assert (IN1 : In (p1, A1, 8208) (scr_tail LA)) by (rewrite TL; right; right; left; reflexivity).
      assert (IN2 : In (p2, A2, 16400) (scr_tail LA)) by (rewrite TL; right; left; reflexivity).
      assert (IN3 : In (p3, A3, 32784) (scr_tail LA)) by (rewrite TL; left; reflexivity).
      split. { unfold PDSL_STATICS in *. eapply img_cells_L; [exact SC| | | | | |]; cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia. }
      split. { eapply (rw_cells_agree' m m'); [exact J1|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192. intros a Ha. apply (pl_scr (p1, A1, 8208)); [exact IN1| cbn; Lia.lia]. }
      split. { eapply (rw_cells_agree' m m'); [exact J2|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384. intros a Ha. apply (pl_scr (p2, A2, 16400)); [exact IN2| cbn; Lia.lia]. }
      eapply (rw_cells_agree' m m'); [exact J3|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768. intros a Ha. apply (pl_scr (p3, A3, 32784)); [exact IN3| cbn; Lia.lia].
    Qed.

    Lemma aef_cells_L : forall (d d' : DS), aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d ->
      aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'.
    Proof.
      intros d d' (Q1 & Q2 & Q3 & rest & LR & Q4) ES EN EC. unfold aef_cells. rewrite ES, EN, EC. unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply img_cells_L; [exact Q1| | | | | |]; cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply img_cells_L; [exact Q2| | | | | |]; cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply img_cells_L; [exact Q3| | | | | |]; cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - exists rest. split; [exact LR|].
        eapply img_cells_L; [exact Q4| | | | | |]; change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096;
          unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_L : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. split.
      - eapply (rw_cells_agree' m m'); [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma prelro_cells0_L : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pl_img a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

     
    Lemma sys_cells_L : forall (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
    Proof.
       
      intros z SC. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
      destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
      pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
      assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; Lia.lia]. }
      assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
      { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. Lia.lia. }
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
      split; [| split; [| split; [| split; [| split]]]].
      - eapply (rw_cells_agree' m m'); [exact S1|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact S2|]. intros a Ha.
        rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC in Ha. unfold SysState.NFD in Ha.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 in Ha by reflexivity.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 in Ha by (vm_compute; reflexivity).
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; Lia.lia.
      - exists junk. eapply (rw_cells_agree' m m'); [exact S5|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 in Ha by reflexivity.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn in Ha |- *; Lia.lia.
      - exact WF.
    Qed.
    Lemma sbufs_cellsSU_L : sbufs_cellsSU m -> sbufs_cellsSU m'.
    Proof.
       
      intros ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)). unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply (rw_cells_agree' m m'); [exact B1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity).
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - exists fb. eapply (rw_cells_agree' m m'); [exact B2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity).
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - exists sa. eapply (rw_cells_agree' m m'); [exact B3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity).
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - exists sw. eapply (rw_cells_agree' m m'); [exact B4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity).
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma astr_okSU_L : astr_okSU m -> astr_okSU m'.
     
    Proof.
      intros (saK & CK & AOKK). exists saK. split; [| exact AOKK]. unfold SU_SC_ASTR in *.
      eapply (rw_cells_agree' m m'); [exact CK|]. intros a Ha.
      replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity).
      apply pl_img; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; Lia.lia.
    Qed.

    Lemma bytes_at_LB : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegsUS m A bs -> bytes_at psegsUS m' A bs.
    Proof.
      intros b A bs Hb LOb HIb BA. eapply (bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLB b); [exact Hb| Lia.lia].
    Qed.

    Lemma stdout_file_L : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply (rw_cells_agree' m m'); [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact F3|]. intros a Ha. cbn in Ha.
        apply pl_img; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

     
    Lemma pl_stack : forall a, sp - SU_DS_FRAME + SU_DS_SAVES_OFF <= a -> ~ (sp + SU_V_OFF <= a < sp + SU_V_OFF + 648) -> a < 2^64 ->
      m' (wa a) = m (wa a) /\ (wview psegsUS m (wa a) <> None -> wview psegsUS m' (wa a) <> None).
    Proof.
       
      intros a H1 H2 H3. pose proof ATOP_lo as AL. unfold SU_DS_FRAME, SU_DS_SAVES_OFF in H1, LOSP.
      apply PR; [Lia.lia| left; unfold SU_DS_FRAME; Lia.lia|]. intros [X|X]; [unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia|].
      pose proof (xl_heap a X) as XH. Lia.lia.
    Qed.
  End TransportsL.

   
  Lemma minvc_close_supd : forall F (d d' : DS) st m m' XL (c c' : vmc) LA LBL,
     
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    suactx_ok F ->
     
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m' -> libdom LA LBL XL ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m' -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
    rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
     
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g)
      /\ astr_okSU m) ->    
    MemInvSUc librep hp F d' st m' c'.
  Proof.
    intros F d d' st m m' XL c c' LA LBL V REL WF CH SCR HP AEF PAY CFG IB1 IB2 IB3 UP UR SO SYS SB
           AOK PR XLH MI' ST' HP' CB' ERR' AUX' LR' V' REL' WF' EAR EA ET EP EC ES EN GZ'.
    destruct GZ' as [GZ' ASTRK].
    

    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold SU_TR_FRAME, ARM_STACK_SU in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by Lia.lia.
    exists LA, LBL.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split; [eapply (scratch_ok_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact SCR| exact ET]|].
    split; [exact HP'|].
    split; [exact CB'|].
    split; [exact LR'|].
    split; [eapply (aef_cells_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact AEF| exact ES| exact EN| exact EC]|].
    split; [eapply (stdout_file_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_LB (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_LB (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [rewrite ET; exact ERR'|].
    split; [eapply (stdout_ptr_cells_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (prelro_cells0_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UR|].
    split; [rewrite ET; eapply (sys_cells_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SYS|].
    split; [eapply (sbufs_cellsSU_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SB|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact AUX'|]. split; [exact GZ'|].
    eapply (astr_okSU_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact ASTRK.    
  Qed.

   
  Lemma presSU_supd : forall F st LA LBL XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> suactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m' ->
    libdom LA LBL XL -> presSU F (winArmSU F) m m'.
  Proof.
    intros F st LA LBL XL m m' HP AOK PR XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by Lia.lia.
     
    unfold pclientSU, winArmSU, winVSU, winDSU, plib_wSU, GLOBALS_TOP, SU_V_OFF, PLIB_W_LO, PLIB_W_HI, PRELRO_LO in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stack (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *; Lia.lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLB (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_img (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [Lia.lia| Lia.lia|].
      intros R. apply NU. right. left. exact R.
  Qed.
End ASupd.
