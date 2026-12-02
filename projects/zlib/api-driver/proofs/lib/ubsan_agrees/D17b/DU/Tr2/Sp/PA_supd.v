(*                      (          ,       's piece               ,       's yes of       ): D17b/DU/Tr2/Sp/PA_supd.v = the r2
   UBSan (DU) twin of         's                          (md5             ), same module and lemma names (   ), made by
                                     Changes only: the imports (D17b/DU: AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_kit
   / RDriver_iface, DU RMalloc_ifaceP, DU Tr2/{PSpFrame, PSpInv, ArmStmtP}, D17b/DU/Sp/USpPres for PSpPres, DU Tr2/Sp
   {PA_fr_lib, PA_minv}; PA_lib dropped: nothing of it is used); AddrP -> AddrU in xl_heap / pl_img / img_cells_L (the image
   bounds); the V window equation PVO : P_V_OFF = 504 (the r2 UBSan V = SPF + 504, 648 bytes); pactx_ok destructed with 6
   names (the DU ArmStmtP has no C1 conjunct). 11-15 UBSan source D17b/DU/Sp/A_supd.v (the text the 11-15 DP file was made
   from, U -> P names): it differs from the DP text only by the 11-15 UBSan names (U_V_OFF 448 / 1096, MemInvUc, presU,
   uclient, ustdout_ptr_cells, urelro_cells0, actx_ok) and by the band premise PCONSTS_any (absent there): the r2 DU
   vocabulary keeps the plain names and has the band, so the DP r2 text is followed. *)
(*                     (          ,       's layer): r2 port of 11-15 D17b/DP/Sp/PA_supd.v (w2 text, md5         ) to
   D17b/DP/Tr2/Sp/PA_supd.v (RULING      same module and lemma names). Changes only: the imports (Tr2/PSpFrame, Tr2/PSpInv,
   Tr2/ArmStmtP, Tr2/Sp PA_fr_lib / PA_lib / PA_minv); the V window of lupX and pl_stack [sp+536, sp+1184) ->
   [sp + P_V_OFF, sp + P_V_OFF + 648) (Tr2/PSpFrame names: r2 V = SPF + 520, 648 bytes; one section equation PVO lets lia see
   the value); pactx_ok is destructed with 7 names (CHANGES C1: the 7th, PKC, is pk_cfg (ac_k F) = ac_cfg F). *)
(*         (Part D,           ): P ({02,13,14} plain) twin of                (md5           minvc_close_supd / presU_supd,
   the close after a stream-updating library call), made with mmap-port's                   (U -> P names; frame facts
   V 448 -> 496, saves 1096 -> 1144). Used by the P deflate arms that update a stream in place (arm 13's reset). *)
(*                       Orig r1 (inlined design, V = SPF + 536): (1) lupX and pl_stack: the V window is [sp + P_V_OFF, sp + P_V_OFF + 648) = [P_V_OFF, P_V_OFF + 648) (the twin had the patched 496 / 1144); (2) minvc_close_supd takes ONE more premise, PCONSTS_any F m-prime, LAST (ArmStmtP r1 MemInvPc has the constant band after vm_wf; appended last, unit-d A_closeXP form). *)
(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the exclusion set of a stream-updating arm segment: stack below / V window of target_run's frame, the library's domain [XL] *)
Definition lupX (lo sp : Z) (XL : Z -> Prop) (a : Z) : Prop :=
  (lo <= a < sp \/ sp + P_V_OFF <= a < sp + P_V_OFF + 648) \/ XL a.

(** what [XL] may cover: whole library blocks, lib_arena payloads past their 16-byte chain header *)
Definition libdom (LA LBL : list block) (XL : Z -> Prop) : Prop :=
  forall a, XL a -> (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b)
                    \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).

Lemma nodup_app_both : forall {B} (l1 l2 : list B) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros B l1 l2 x ND H1 H2. induction l1 as [|y l1 IH]; [destruct H1|]. cbn in ND. inversion ND as [|y' l' NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH ND' H1)].
Qed.

(** (DU/Sp/A_minvR's two agreement transports, image-free, restated: that file is bound to the UBSan image) *)
Lemma rw_cells_agree' : forall (m m' : mem) A cs,
  rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
  rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & BB). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (BB i Hi). unfold mrd.
    rewrite cells_bytes_length in Hi by assumption. destruct (AG (A + Z.of_nat i) ltac:(Lia.lia)) as [E _]. rewrite E. reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct (AG (A + i) ltac:(Lia.lia)) as [_ W]. apply W, WW, Hi.
Qed.

Lemma bytes_at_agree' : forall (m m' : mem) A bs,
  bytes_at psegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegs m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
  rewrite (AG (A + Z.of_nat i) ltac:(Lia.lia)). reflexivity.
Qed.

Section ASupd.
  (** r2: the V window is stated with Tr2/PSpFrame.P_V_OFF; this equation lets lia see its value *)
  Let PVO : P_V_OFF = 504 := eq_refl.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Section TransportsL.
    Variables (lo sp : Z) (XL : Z -> Prop) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis XLH : libdom LA LBL XL.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp.
    Hypothesis PR : rpres L sp (lupX lo sp XL) m m'.

    Let ND := RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP.

    Lemma In_LBL_L : forall b, In b LBL -> In b L.  Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. right. exact Hb. Qed.
    Lemma In_LA_L : forall b, In b LA -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. left. exact Hb. Qed.
    Lemma In_LB_L : forall b, In b LB -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. left. exact Hb. Qed.

    (** an [XL] address lies in the heap *)
    Lemma xl_heap : forall a, XL a -> a < ATOP /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a).
    Proof.
      intros a Ha. destruct (XLH a Ha) as [(b & Hb & Hr)|(b & Hb & Hr)].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LBL_L b Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_L b (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    Qed.

    (** image data outside the allocator statics rides through (the tick counter too: S-UPD calls do not allocate) *)
    Lemma pl_img : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|X]; [Lia.lia|]. pose proof (xl_heap a X). Lia.lia.
    Qed.

    (** an [XL] address is not inside a block of a DIFFERENT id, nor in a caller block, nor in an arena header, nor in the scratch tail *)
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

    (** a caller block (the input block) rides through *)
    Lemma pl_blkLB : forall b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LB_L b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LB_L b Hb)| exact Ha]|].
      intros [X|X]; [Lia.lia|]. revert X. apply (xl_not_in b); [exact (In_LB_L b Hb)| | | exact Ha].
      - intros HbL. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_intror HbL)))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_lib_arena _ _ HbA))))).
    Qed.

    (** the 16-byte header of any arena block rides through *)
    Lemma pl_hdr : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_L b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LA_L b Hb)| Lia.lia]|].
      intros [X|X]; [Lia.lia|]. destruct (XLH a X) as [(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. unfold L in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND. rewrite map_app in ND.
          apply (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. exact (in_map _ _ _ Hb2). }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_L b Hb) (In_LBL_L _ Hb2) NE). Lia.lia.
      - destruct (bptr_eq_dec (blk_id b) (blk_id b2)) as [E|NE].
        + pose proof (nodup_map_inj blk_id L b b2 ND (In_LA_L b Hb) (In_LA_L _ (In_lib_arena _ _ Hb2)) E) as ->. Lia.lia.
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_L b Hb) (In_LA_L _ (In_lib_arena _ _ Hb2)) NE). Lia.lia.
    Qed.

    (** the payload of a scratch-tail block rides through *)
    Lemma pl_scr : forall b a, In b (scr_tail LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (In_scr_tail _ _ Hb) as HbA.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_L b HbA)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LA_L b HbA)| exact Ha]|].
      intros [X|X]; [Lia.lia|]. revert X. apply (xl_not_in b); [exact (In_LA_L b HbA)| | | exact Ha].
      - intros HbL. exact (lbl_not_tail st LB LA LBL m b HP HbL Hb).
      - intros HbR. exact (lib_arena_not_tail st LB LA LBL m b HP HbR Hb).
    Qed.

    Lemma arena_chain_L : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply (rw_cells_agree' m m'); [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pl_hdr (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma img_cells_L : forall A cs, rw_cells psegs m A cs -> AddrU.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrU.img_hi ->
      (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
      (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
      rw_cells psegs m' A cs.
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

    Lemma allocinj_cells_L : forall (d d' : DS), allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'.
    Proof.
      intros d d' (Q1 & Q2 & Q3 & rest & LR & Q4) ES EN EC. unfold allocinj_cells. rewrite ES, EN, EC. unfold PAEF_BLOCK, PAEF_EXT in *.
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

    Lemma bytes_at_LB : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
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

    (** the stack at / above sp outside V's window rides through (presP's first clause) *)
    Lemma pl_stack : forall a, sp <= a -> ~ (sp + P_V_OFF <= a < sp + P_V_OFF + 648) -> a < 2^64 ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a H1 H2 H3. pose proof ATOP_lo as AL. apply PR; [Lia.lia| left; exact H1|]. intros [X|X]; [Lia.lia|]. pose proof (xl_heap a X). pose proof ATOP_hi. 
      assert (sp < ATOP) by Lia.lia. clear -H CE LOSP H0 AL H4. Lia.lia.
    Qed.
  End TransportsL.

  (** closing [MemInvPc] after a stream-updating segment: the new representation from the caller *)
  Lemma minvc_close_supd : forall F (d d' : DS) st m m' XL (c c' : vmc) LA LBL errv',
    (* the opened invariant at m (but the representation) *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    (* the segment *)
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m' -> libdom LA LBL XL ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    PCONSTS_any F m' ->   (* Orig r1: the constant band at m-prime, LAST *)
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros F d d' st m m' XL c c' LA LBL errv' V REL WF CH SCR HP ALLOCINJ PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR XLH MI' ST' HP' ERR' AUX' LR' V' REL' WF' EAR EA ET EP EC ES EN BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    exists LA, LBL, errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split; [eapply (scratch_ok_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact SCR| exact ET]|].
    split; [exact HP'|].
    split; [exact LR'|].
    split; [eapply (allocinj_cells_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact ALLOCINJ| exact ES| exact EN| exact EC]|].
    split; [eapply (stdout_file_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_LB (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_LB (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (prelro_cells0_L (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVP F)] from the segment's client preservation *)
  Lemma presP_supd : forall F st LA LBL XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m' ->
    libdom LA LBL XL -> presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL XL m m' HP AOK PR XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, P_V_OFF, PLIB_W_LO, PLIB_W_HI, PRELRO_LO in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stack (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); unfold P_V_OFF; Lia.lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLB (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_img (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [Lia.lia| Lia.lia|].
      intros R. apply NU. right. left. exact R.
  Qed.
End ASupd.
