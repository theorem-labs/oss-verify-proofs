(*                      (for       ,                        ; api r2          UBSAN pin            , lps         ):
                              = the r2 UBSan (DU) twin of          's                            (md5             ), same module and
   lemma names (   ), made by                                     Changes ONLY: the image / vocabulary imports (D17b/DU: AddrU,
   DUImg, DU RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_iface / RMalloc_ifaceP, DU Tr2/{PSpFrame, ArmStmtP},
   D17b/DU/Sp/USpPres for PSpPres, DU Tr2/Sp {PA_fr_lib, PA_lib, PA_minv, PA_supd}); the zalloc-hook cell set ZdStmtDP.hook_XP ->
   HookU.hook_X (the UBSan cells: PAEF_BLOCK + 8 .. + 12 and AddrU.d_fa_n .. + dz_fa_n, 11-15 D17b/DU/Zi/HookU.hook_X); AddrP. ->
   AddrU.; the two destructs of pactx_ok take 6 names (the DU ArmStmtP has no            C1 conjunct). The 11-15 UBSan source of
   the plain text (       's DU/Sp/A_closeX.v, U -> P renames) used exactly these UBSan names; every statement and proof is
   otherwise          's (the 11-15 one over the r2 vocabulary). *)
(*           for        (claim              )            (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/A_closeXP.v = the
   11-15 D17b/DP/Sp/A_closeXP.v (w2 text) RETARGETED to the r2 vocabulary (RULING      same module and lemma names) by
                                   the imports D17b.DP.Sp.PSpFrame -> D17b.DP.Tr2.PSpFrame, D17b.DslSpec.ArmStmtP ->
   D17b.DP.Tr2.ArmStmtP, D17b.DP.Zd.ZdStmtDP ->       's D17b.DP.Tr2.Sp.ZdStmtDP (        ), PA_fr_lib / PA_lib / PA_minv ->
         's D17b.DP.Tr2.Sp twins, PA_supd ->         's D17b.DP.Tr2.Sp.PA_supd (lupX over the r2 V window), PA_sites dropped
   (no name of it is used); the two destructs of pactx_ok take the 7th conjunct (           C1, ArmStmtP 4b15e327); the five
   lupX stack-case bullets unfold P_V_OFF before lia (the r2 lupX names the V window by P_V_OFF; 11-15: literals).
   Every statement is the 11-15 one over the r2 vocabulary; every proof is the 11-15 one. *)
(*         (Part D,           ): DU/Sp/A_closeX.v on the plain image (U -> P renames; hook_X = HookU.hook_X). A_close.minvc_close_hook for a call that ALLOCATES through the zalloc hook: its client
   preservation also lets the hook's two image cells change (HookU.hook_X =          's tick and dsl.c's fa_n; every
   allocating ZiStmt2DP / ZdStmt2DU statement has them in its X). A_supd's transports, re-proved over
   [lupXH lo sp XL] = [lupX lo sp XL] or hook_X: the cells MemInvPc keeps (arena headers, scratch pointers and buffers, the
   input block, stdout's FILE and buffer, the GOT / relro cells, the stack) all lie apart from hook_X. Also [presP_supdX]
   (hook_X is inside plib_w, so presP allows it). *)
(* unit-d            (G2 ORIG_S, the close family): Orig/ edition r1 of the mover's twin (        ), two edits by hand:
     - [minvc_close_hookX] takes [PCONSTS_any F m'] as ONE more premise, LAST (the Orig/ MemInvPc has the constant band
       as its 4th conjunct; appended last so no positional use of the old premises moves);
     - [pl_stackX]: the V window by name, [sp + P_V_OFF, sp + P_V_OFF + 648) (the twin kept the patched frame's 496 /
       1144; the Orig/ PSpFrame has V at SPF + 536); its one caller [presP_supdX] unfolds P_V_OFF after the apply.
   r2 (over           's PA_supd r1 814cb50e, whose lupX states V as the literals [sp + 536, sp + 1184)): [pl_stackX]
   unfolds P_V_OFF (a Definition) in its window hypothesis before its lia. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the footprint of an allocating library call: [lupX]'s, plus the zalloc hook's two image cells *)
Definition lupXH (lo sp : Z) (XL : Z -> Prop) (a : Z) : Prop := lupX lo sp XL a \/ HookU.hook_X a.

(** the hook's cells are image statics of the writable segment *)
Lemma hook_X_img : forall a, HookU.hook_X a -> AddrU.seg2_lo <= a /\ AddrU.img_lo <= a < AddrU.img_hi.
Proof. intros a [H|H]; unfold PAEF_BLOCK in H; lia. Qed.

Section CloseHookX.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Section TransportsLX.
    Variables (lo sp : Z) (XL : Z -> Prop) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis XLH : libdom LA LBL XL.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp.
    Hypothesis PR : rpres L sp (lupXH lo sp XL) m m'.

    Let ND := RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP.

    Lemma In_LBL_LX : forall b, In b LBL -> In b L.  Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. right. exact Hb. Qed.
    Lemma In_LA_LX : forall b, In b LA -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. left. exact Hb. Qed.
    Lemma In_LB_LX : forall b, In b LB -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. left. exact Hb. Qed.

    (** a heap block's address is not a hook cell *)
    Lemma blk_not_hook : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b -> ~ HookU.hook_X a.
    Proof.
      intros b a Hb Ha HX. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      pose proof (hook_X_img a HX). lia.
    Qed.

    Lemma pl_imgX : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a -> ~ HookU.hook_X a ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS NH. pose proof ATOP_lo as AL. apply PR; [lia| right; left; split; [lia| exact NS]|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; lia| pose proof (xl_heap XL st LB LA LBL m HP XLH a X); lia| exact (NH X)].
    Qed.

    Lemma pl_blkLBX : forall b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LB_LX b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [lia| right; right; exists b; split; [exact (In_LB_LX b Hb)| exact Ha]|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; lia| | exact (blk_not_hook b a (In_LB_LX b Hb) Ha X)].
      revert X. apply (xl_not_in XL st LB LA LBL m HP XLH b); [exact (In_LB_LX b Hb)| | | exact Ha].
      - intros HbL. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_intror HbL)))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_lib_arena _ _ HbA))))).
    Qed.

    Lemma pl_hdrX : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_LX b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [lia| right; right; exists b; split; [exact (In_LA_LX b Hb)| lia]|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; lia| | exact (blk_not_hook b a (In_LA_LX b Hb) ltac:(lia) X)].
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
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (In_scr_tail _ _ Hb) as HbA.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_LX b HbA)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [lia| right; right; exists b; split; [exact (In_LA_LX b HbA)| exact Ha]|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; lia| | exact (blk_not_hook b a (In_LA_LX b HbA) Ha X)].
      revert X. apply (xl_not_in XL st LB LA LBL m HP XLH b); [exact (In_LA_LX b HbA)| | | exact Ha].
      - intros HbL. exact (lbl_not_tail st LB LA LBL m b HP HbL Hb).
      - intros HbR. exact (lib_arena_not_tail st LB LA LBL m b HP HbR Hb).
    Qed.

    Lemma arena_chain_LX : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply (rw_cells_agree' m m'); [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pl_hdrX (b', A, sz)); [apply SUB; left; reflexivity| cbn; lia| cbn; lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma img_cells_LX : forall A cs, rw_cells psegs m A cs -> AddrU.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrU.img_hi ->
      (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
      (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
      (A + Z.of_nat (cells_size cs) <= AddrU.d_fa_n \/ AddrU.d_fa_n + AddrU.dz_fa_n <= A) ->
      (A + Z.of_nat (cells_size cs) <= PAEF_BLOCK + 8 \/ PAEF_BLOCK + 12 <= A) ->
      rw_cells psegs m' A cs.
    Proof.
      intros A cs RW H1 H2 H3 H4 H5 H6 H7 H8. eapply (rw_cells_agree' m m'); [exact RW|]. intros a Ha.
      apply pl_imgX; unfold ralloc_static, HookU.hook_X; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; lia.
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
        apply pl_imgX; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - eapply (rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pl_imgX; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
    Qed.

    Lemma urelro_cells0_LX : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pl_imgX a ltac:(lia) ltac:(lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia)
                  ltac:(unfold HookU.hook_X, PAEF_BLOCK; lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_LBX : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb LOb HIb BA. eapply (bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLBX b); [exact Hb| lia].
    Qed.

    Lemma stdout_file_LX : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply (rw_cells_agree' m m'); [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pl_imgX; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - eapply (rw_cells_agree' m m'); [exact F3|]. intros a Ha. cbn in Ha.
        apply pl_imgX; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
    Qed.

    Lemma pl_stackX : forall a, sp <= a -> ~ (sp + P_V_OFF <= a < sp + P_V_OFF + 648) -> a < 2^64 ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a H1 H2 H3. unfold P_V_OFF in H2. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. apply PR; [lia| left; exact H1|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; lia| pose proof (xl_heap XL st LB LA LBL m HP XLH a X); lia| pose proof (hook_X_img a X); lia].
    Qed.
  End TransportsLX.

  (** THE CLOSE, allocating form: A_close.minvc_close_hook with the call's preservation over [lupXH] *)
  Lemma minvc_close_hookX : forall F (d d' : DS) st st' m m' XL (c c' : vmc) LA LBL LBL' errv',
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupXH (ac_lo F) (ac_sp F) XL) m m' -> libdom LA LBL XL ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL') m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL' ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    PCONSTS_any F m' ->   (* Orig/ r1: the constant band at m', LAST *)
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' XL c c' LA LBL LBL' errv' V REL WF CH SCR HP PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR XLH MI' ST' HSO HP' ALLOCINJ' ERR' AUX' LR' V' REL' WF' EAR EA ET EP EC BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    exists LA, LBL', errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_LX(ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split; [eapply (scratch_ok_LX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact SCR| exact ET]|].
    split; [exact HP'|].
    split; [exact LR'|].
    split; [exact ALLOCINJ'|].
    split; [rewrite HSO; eapply (stdout_file_LX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_LBX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; lia| unfold zlength in *; rewrite to_bytes_length; lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_LBX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (ustdout_ptr_cells_LX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (urelro_cells0_LX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVP F)] from an allocating call's preservation: hook_X is inside plib_w *)
  Lemma presP_supdX : forall F st LA LBL XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupXH (ac_lo F) (ac_sp F) XL) m m' ->
    libdom LA LBL XL -> presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL XL m m' HP AOK PR XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stackX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); try unfold P_V_OFF; lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLBX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_imgX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [lia| lia| |].
      + intros R. apply NU. right. left. exact R.
      + intros HX. apply NU. left. unfold HookU.hook_X, PAEF_BLOCK in HX. lia.
  Qed.
End CloseHookX.
