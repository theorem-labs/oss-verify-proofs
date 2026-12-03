(*                             (          ,       's piece                , its offer of       ): D17b/DU/Tr2/Sp/PA_supdS.v =
   the r2 UBSan (DU) twin of            's                           (md5             ), same module and lemma names (   ),
   made by                                with the changes           made for DU PA_supd (69e79895c009): the imports
   (D17b/DU: AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_kit / RDriver_iface, DU RMalloc_ifaceP, DU Tr2/{PSpFrame,
   PSpInv, ArmStmtP}, D17b/DU/Sp/USpPres for PSpPres, DU Tr2/Sp {PA_fr_lib, PA_lib, PA_minv, PA_minvR, PA_supd}); AddrP ->
   AddrU (the image bounds); the V window equation PVO : P_V_OFF = 504 (the r2 UBSan V = SPF + 504, 648 bytes); pactx_ok
   destructed with 6 names (the DU ArmStmtP has no C1 conjunct). 11-15 UBSan                                 exists in the
   11-15 tree (only A_supd.v), so there is no UBSan-specific difference to carry; the DP r2 text is followed. *)
(*                        (          ,                , claim             ): r2 port of 11-15 D17b/DP/Sp/PA_supdS.v (w2 text,
   md5         ) to D17b/DP/Tr2/Sp/PA_supdS.v (RULING      same module and lemma names). Changes only: the imports
   (Tr2/PSpFrame, Tr2/PSpInv, Tr2/ArmStmtP, Tr2/Sp PA_fr_lib / PA_lib / PA_minv / PA_minvR /         's Tr2/Sp/PA_supd); the V
   window of pl_stackS [sp+536, sp+1184) -> [sp + P_V_OFF, sp + P_V_OFF + 648) (Tr2/PSpFrame: r2 V = SPF + 520, 648 bytes);
   the two pactx_ok destructs take the 7th name PKC of CHANGES C1. Comments below are the 11-15 text. *)
(*         (Part D,           ): the {02,13,14} PLAIN twin of        's                 (md5         ), by mmap-port's
                     (                             U -> P names, V 448 -> 496; no hand change), over PA_supd. Consumer:
   plain arm 20 (P_infpush, through A_closeXSP). NEW. *)
(* unit-d            Orig r1 (inlined design, V = SPF + 536), in           's PA_supd r1 form: (1) pl_stackS: the V
   window is [sp + 536, sp + 1184) = [P_V_OFF, P_V_OFF + 648) (the twin had the patched 496 / 1144); (2)
   minvc_close_supdS takes ONE more premise, PCONSTS_any F m-prime, LAST (ArmStmtP r1 MemInvPc has the constant band
   after vm_wf). *)
(*         (Part D,           ): A_supd's close for a stream-updating call that ALSO writes a scratch-tail payload (sc_out
   past its 16-byte chain header): deflate / deflateParams / inflate with dsl.c's output buffer (arms 4, 10, 20).
   [libdomS] widens A_supd.libdom by the scratch-tail payloads; A_supd's transports need libdom only in xl_heap /
   xl_not_in / pl_hdr, and all three hold for a scratch payload. The one transport that does NOT is scratch_ok_L (the
   payload changed): the caller gives scratch_ok at m' with the new contents, as arm 7 does with minvc_close_arm. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_minvR PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** what [XL] may cover: A_supd.libdom's whole library blocks and lib_arena payloads, and scratch-tail payloads past their
    16-byte chain header *)
Definition libdomS (LA LBL : list block) (XL : Z -> Prop) : Prop :=
  forall a, XL a -> (exists b, In b LBL /\ blk_addr b <= a < blk_addr b + blk_size b)
                    \/ (exists b, In b (lib_arena LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b)
                    \/ (exists b, In b (scr_tail LA) /\ blk_addr b + 16 <= a < blk_addr b + blk_size b).

Lemma libdomS_of_libdom : forall LA LBL XL, libdom LA LBL XL -> libdomS LA LBL XL.
Proof. intros LA LBL XL H a Ha. destruct (H a Ha) as [X|X]; [left; exact X| right; left; exact X]. Qed.

(** scratch_ok reads the D-state only through its zt *)
Lemma scratch_ok_dt : forall m (d d' : DS) LA, scratch_ok m d LA -> d_t d' = d_t d -> scratch_ok m d' LA.
Proof. intros m d d' LA S ET. unfold scratch_ok in *. rewrite ET. exact S. Qed.

Section ASupdS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** r2: the V window is stated with Tr2/PSpFrame.P_V_OFF (as         's Tr2/Sp/PA_supd); this equation lets lia see its value *)
  Let PVO : P_V_OFF = 504 := eq_refl.

  Section TransportsS.
    Variables (lo sp : Z) (XL : Z -> Prop) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis XLH : libdomS LA LBL XL.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp.
    Hypothesis PR : rpres L sp (lupX lo sp XL) m m'.

    Let ND := RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP.

    Lemma In_LBL_S : forall b, In b LBL -> In b L.  Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. right. exact Hb. Qed.
    Lemma In_LA_S : forall b, In b LA -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. left. exact Hb. Qed.
    Lemma In_LB_S : forall b, In b LB -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. left. exact Hb. Qed.

    (** an [XL] address lies in the heap *)
    Lemma xl_heapS : forall a, XL a -> a < ATOP /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a).
    Proof.
      intros a Ha. destruct (XLH a Ha) as [(b & Hb & Hr)|[(b & Hb & Hr)|(b & Hb & Hr)]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LBL_S b Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_S b (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_S b (In_scr_tail _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    Qed.

    (** image data outside the allocator statics rides through *)
    Lemma pl_imgS : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [X|X]; [Lia.lia|]. pose proof (xl_heapS a X). Lia.lia.
    Qed.

    (** an [XL] address is not inside a block of a DIFFERENT id, nor in a caller block, nor in an arena header *)
    Lemma xl_not_inS : forall b a, In b L -> ~ In b LBL -> ~ In b (lib_arena LA) -> ~ In b (scr_tail LA) ->
      blk_addr b <= a < blk_addr b + blk_size b -> ~ XL a.
    Proof.
      intros b a Hb N1 N2 N3 Hr Xa. destruct (XLH a Xa) as [(b2 & Hb2 & Hr2)|[(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)]].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N1. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LBL_S _ Hb2) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LBL_S _ Hb2) NE). Lia.lia.
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N2. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LA_S _ (In_lib_arena _ _ Hb2)) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LA_S _ (In_lib_arena _ _ Hb2)) NE). Lia.lia.
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N3. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LA_S _ (In_scr_tail _ _ Hb2)) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LA_S _ (In_scr_tail _ _ Hb2)) NE). Lia.lia.
    Qed.

    (** a caller block rides through *)
    Lemma pl_blkLBS : forall b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LB_S b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LB_S b Hb)| exact Ha]|].
      intros [X|X]; [Lia.lia|]. revert X. apply (xl_not_inS b); [exact (In_LB_S b Hb)| | | | exact Ha].
      - intros HbL. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_intror HbL)))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_lib_arena _ _ HbA))))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_scr_tail _ _ HbA))))).
    Qed.

    (** the 16-byte header of any arena block rides through *)
    Lemma pl_hdrS : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_S b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LA_S b Hb)| Lia.lia]|].
      intros [X|X]; [Lia.lia|]. destruct (XLH a X) as [(b2 & Hb2 & Hr2)|[(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)]].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. unfold L in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND. rewrite map_app in ND.
          apply (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. exact (in_map _ _ _ Hb2). }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_S b Hb) (In_LBL_S _ Hb2) NE). Lia.lia.
      - destruct (bptr_eq_dec (blk_id b) (blk_id b2)) as [E|NE].
        + pose proof (nodup_map_inj blk_id L b b2 ND (In_LA_S b Hb) (In_LA_S _ (In_lib_arena _ _ Hb2)) E) as ->. Lia.lia.
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_S b Hb) (In_LA_S _ (In_lib_arena _ _ Hb2)) NE). Lia.lia.
      - destruct (bptr_eq_dec (blk_id b) (blk_id b2)) as [E|NE].
        + pose proof (nodup_map_inj blk_id L b b2 ND (In_LA_S b Hb) (In_LA_S _ (In_scr_tail _ _ Hb2)) E) as ->. Lia.lia.
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_S b Hb) (In_LA_S _ (In_scr_tail _ _ Hb2)) NE). Lia.lia.
    Qed.

    Lemma arena_chain_LS : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pl_hdrS (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma img_cells_LS : forall A cs, rw_cells psegs m A cs -> AddrU.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrU.img_hi ->
      (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
      (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
      rw_cells psegs m' A cs.
    Proof.
      intros A cs RW H1 H2 H3 H4 H5 H6. eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact RW|]. intros a Ha.
      apply pl_imgS; unfold ralloc_static; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; Lia.lia.
    Qed.

    Lemma allocinj_cells_LS : forall (d d' : DS), allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'.
    Proof.
      intros d d' (Q1 & Q2 & Q3 & rest & LR & Q4) ES EN EC. unfold allocinj_cells. rewrite ES, EN, EC. unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply img_cells_LS; [exact Q1| | | | | |]; cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply img_cells_LS; [exact Q2| | | | | |]; cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply img_cells_LS; [exact Q3| | | | | |]; cbn [cells_size csize Nat.add]; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - exists rest. split; [exact LR|].
        eapply img_cells_LS; [exact Q4| | | | | |]; change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096;
          unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_LS : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. split.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pl_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pl_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma prelro_cells0_LS : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pl_imgS a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_LBS : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb LOb HIb BA. eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_supd.bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLBS b); [exact Hb| Lia.lia].
    Qed.

    Lemma stdout_file_LS : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pl_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact F3|]. intros a Ha. cbn in Ha.
        apply pl_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    (** the stack at / above sp outside V's window rides through (presP's first clause) *)
    Lemma pl_stackS : forall a, sp <= a -> ~ (sp + P_V_OFF <= a < sp + P_V_OFF + 648) -> a < 2^64 ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a H1 H2 H3. pose proof ATOP_lo as AL. apply PR; [Lia.lia| left; exact H1|]. intros [X|X]; [Lia.lia|]. pose proof (xl_heapS a X). pose proof ATOP_hi.
      assert (sp < ATOP) by Lia.lia. clear -H CE LOSP H0 AL H4. Lia.lia.
    Qed.
  End TransportsS.

  (** THE CLOSE: minvc_close_supd with libdomS, and the scratch layer at m' from the caller *)
  Lemma minvc_close_supdS : forall F (d d' : DS) st m m' XL (c c' : vmc) LA LBL errv',
    (* the opened invariant at m (but the representation and the scratch layer) *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    (* the segment *)
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m' -> libdomS LA LBL XL ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) ->
    RHEAP st (ac_lb F ++ LA ++ LBL) m' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL -> scratch_ok m' d LA ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    PCONSTS_any F m' ->   (* Orig r1: the constant band at m-prime, LAST *)
    MemInvPc librep hp F d' st m' c'.
  Proof.
    intros F d d' st m m' XL c c' LA LBL errv' V REL WF CH HP ALLOCINJ PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR XLH MI' ST' HP' ERR' AUX' LR' SCR' V' REL' WF' EAR EA ET EP EC ES EN BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    exists LA, LBL, errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split; [exact (scratch_ok_dt m' d d' LA SCR' ET)|].
    split; [exact HP'|].
    split; [exact LR'|].
    split; [eapply (allocinj_cells_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact ALLOCINJ| exact ES| exact EN| exact EC]|].
    split; [eapply (stdout_file_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_LBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_LBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (prelro_cells0_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVP F)] from the segment's client preservation *)
  Lemma presP_supdS : forall F st LA LBL XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m' ->
    libdomS LA LBL XL -> presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL XL m m' HP AOK PR XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, P_V_OFF, PLIB_W_LO, PLIB_W_HI, PRELRO_LO in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stackS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); unfold P_V_OFF; Lia.lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_imgS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [Lia.lia| Lia.lia|].
      intros R. apply NU. right. left. exact R.
  Qed.
End ASupdS.
