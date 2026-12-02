(*                             v2 (      's     round): the 8 window / size names now come from             's DU P_infO_lib
   (W17 there includes the op-spill word [SPF+144,+152)); armXW gains that band; presP_armXW 6 cases; pscratch_W2u takes the
   op-spill cell handed in. v1 = 2cc0f0a0. *)
(*                             for        (          , claim                 ;                       ): D17b/DU/Tr2/Sp/PA_minvRS.v
   =          's D17b/DP/Tr2/Sp/PA_minvRS.v (md5             ) carried to the r2 UBSAN vocabulary D17b/DU/Tr2/{PSpFrame,
   ArmStmtP}, D17b/DU/Sp/USpPres, the UBSan image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_kit /
   RDriver_iface) and the DU Tr2/Sp twins PA_fr_lib (          89be56ab), PA_lib, PA_minv (          bc270849), PA_minvR.
   Imports and AddrP -> AddrU by                       (each rule's count checked); the frame-generic part (armXS, AMinvS:
   TransportsS, minvc_close_libS; rpres_frameS; cs8192O, cs16384O, cs32768U, rw_cells_presP_keepO, zlen, luU, inlst,
   hn_band_of_parts, hn_band_of_partsU, loc_band_of_partsU, W17_W2u, winVP_W2u) is the DP text. Changed statements, the
   r2 UBSan frame (DU/Tr2/ArmStmtP.pscratch: FIVE scratch bands scr CB 48 @SPF, CB 32 @SPF+64, CB 8 @SPF+144, line CB 240
   @SPF+P_S_OFF = 264, locals CB 56 @SPF+P_LOCALS_OFF = 1152; NO hn word and NO prime gap: the FNV prime is in band B
   [SPF+152, SPF+264), outside every arm window), one line each (DP -> DU):
     W17: winVP \/ [SPF+P_HN_OFF, SPF+P_PRIME_OFF) \/ [SPF+P_S_OFF, SPF+P_V_OFF)  ->  winVP \/ [SPF+P_S_OFF, SPF+P_V_OFF).
     pscratch_W17: scr CB 80 and locals at m, hn and line at m'  ->  scr CB 48, CB 32 @+64, CB 8 @+144 and locals at m (all
       miss W17), line CB 240 @+P_S_OFF at m'.
     armXW: armX \/ hn \/ line \/ locals  ->  armX \/ [SPF+P_S_OFF, SPF+P_V_OFF) \/ [SPF+P_LOCALS_OFF, SPF+P_SAVES_OFF).
     pscratch_W2u: scr CB 80 at m; hn, line, locals at m'  ->  scr CB 48, CB 32 @+64, CB 8 @+144 at m (all miss W2u);
       line CB 240 @+P_S_OFF and locals CB 56 @+P_LOCALS_OFF at m'.
   W2u, W17_arm, W2u_arm, presP_armXW: same statements (proofs over the DU bands). *)
(*           for                   (api r2         , lps         ; piece              ,                     ):
   D17b/DP/Tr2/Sp/PA_minvRS.v = the 11-15 D17b/DP/Sp/PA_minvRS.v (md5                                 ) RETARGETED to the r2
   vocabulary D17b/DP/Tr2/{PSpFrame, ArmStmtP} and the Tr2/Sp twins PA_fr_lib, PA_lib, PA_minv, PA_minvR (      ).
   Every lemma keeps its 11-15 name and role. Unchanged text: armXS, Section AMinvS (TransportsS, minvc_close_libS),
   rpres_frameS, zlen, luU, inlst, cs32768U, W17_W2u, winVP_W2u. Not imported (      's rule): P_infO_lib (L5) and PA_hnO;
   the 8 lemmas taken from them are proved here under the same names:
     cs8192O, cs16384O (P_infO_lib l.105-108, unchanged); rw_cells_presP_keepO (PA_hnO l.67-77, unchanged);
     W17, winVP_W17, W17_arm, hn_band_of_parts, pscratch_W17 (P_infO_lib l.145-168, l.287-298, r2 shape below).
   The r2 frame has FOUR scratch bands (Tr2/ArmStmtP.pscratch: scr CB 80 @SPF, hn CB 8 @SPF+P_HN_OFF = 264, line CB 240
   @SPF+P_S_OFF = 280, locals CB 56 @SPF+P_LOCALS_OFF = 1168), with the FNV prime (PCONSTS band B) @SPF+P_PRIME_OFF = 272
   between hn and line; the 11-15 frame had three (scr 96 @SPF, hn+S CB 248 @SPF+288, locals 56 @SPF+1184). So the
   window statements change shape, one line each (11-15 -> r2), every number through the Tr2/PSpFrame names:
     W17: winVP \/ [SPF+288, SPF+536)  ->  winVP \/ [SPF+P_HN_OFF, SPF+P_PRIME_OFF) \/ [SPF+P_S_OFF, SPF+P_V_OFF).
     hn_band_of_parts: [CB 8 @+288; C4; C4 @+296; CB 232 @+304] -> CB 248 @+288  ->  [C4; C4 @+P_S_OFF; CB 232 @+P_S_OFF+8] -> CB 240 @+P_S_OFF.
     pscratch_W17: scr CB 96, locals @+1184 at m, presP W17, hl CB 248 @+288 at m'  ->  scr CB 80, locals @+P_LOCALS_OFF at m,
       presP W17, hn CB 8 @+P_HN_OFF and line CB 240 @+P_S_OFF at m'.
     W2u: W17 \/ [SPF+P_LOCALS_OFF, SPF+P_SAVES_OFF) (text unchanged; W17 is r2's).
     W2u_arm: same statement (proof over the r2 winArmP).
     armXW: armX \/ [SPF+288, SPF+536) \/ [SPF+1184, SPF+1240)  ->  armX \/ [SPF+P_HN_OFF, SPF+P_PRIME_OFF) \/ [SPF+P_S_OFF, SPF+P_V_OFF)
       \/ [SPF+P_LOCALS_OFF, SPF+P_SAVES_OFF).
     presP_armXW: same statement (r2 armXW, r2 W2u).
     pscratch_W2u: scr CB 96 at m, presP W2u, hl CB 248 @+288 and loc CB 56 @+1184 at m'  ->  scr CB 80 at m, presP W2u,
       hn CB 8 @+P_HN_OFF, line CB 240 @+P_S_OFF and locals CB 56 @+P_LOCALS_OFF at m'.
     hn_band_of_partsU: [CB 8 @+288; C8 w @+296; CB 232 @+304] -> CB 248 @+288  ->  [C8 w @+P_S_OFF; CB 232 @+P_S_OFF+8] -> CB 240 @+P_S_OFF
       (the r2 dlen word of arms 1 and 2 opens the line band; the hn word is its own band).
     loc_band_of_partsU: [C8 w @+1184; CB 48 @+1192]  ->  [C8 w @+P_LOCALS_OFF; CB 48 @+P_LOCALS_OFF+8] -> CB 56 @+P_LOCALS_OFF. *)
(* Orig/DP/Sp/PA_minvRS.v (11-15): SHARED KIT TEXT (one owner =        ): the O-style repack of MemInvPc after a LIBRARY
   CALL THAT ALLOCATES (compress / compress2 / uncompress / uncompress2) from an arm that also wrote target_run's scratch bands,
   over the exclusion set armXS = armX or the whole frame [SPF, SPF + P_SAVES_OFF) and a client preservation from ANY base sp
   (the arms use SPF + P_SAVES_OFF); r1: plus the window lemmas and tactics of arms 1 and 2. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_minvR P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require acct_tailK_r2.   (* P_OP_SPILL (= 144), named in W17 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the exclusion set: PA_minvR's armX or the whole of target_run's frame below its saves *)
Definition armXS (lo sp : Z) (S : list (Z * Z)) (a : Z) : Prop := armX lo sp S a \/ (sp <= a < sp + P_SAVES_OFF).

Section AMinvS.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_arena d' = d_arena d -> librep m d' ps LA LBL.

  Section TransportsS.
    Variables (lo hi sp : Z) (S : list (Z * Z)) (st : PState) (LB LA LBL : list block) (m m' : word -> option byte).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis SI : scr_ivs LA S.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOHI : lo <= hi.
    Hypothesis PR : rpres L sp (armXS lo hi S) m m'.

    Let SF := scr_facts_of st LB LA LBL S m HP SI.

    Lemma pr_imgS : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS NP. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      unfold P_SAVES_OFF. intros [[X|[X|X]]|X]; [Lia.lia| | exact (NP X)| Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
    Qed.

    Lemma pr_blkS : forall b a, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb NT Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact Hb| exact Ha]|].
      unfold P_SAVES_OFF. intros [[X|[X|X]]|X]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia| Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv Hb NT). all: Lia.lia.
    Qed.

    Lemma pr_hdrS : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      assert (HbL : In b L) by (unfold L; apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact HbL| Lia.lia]|].
      unfold P_SAVES_OFF. intros [[X|[X|X]]|X]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia| Lia.lia].
      destruct X as (iv & Hiv & R). destruct (sf_hdr _ _ _ SF iv b Hiv Hb); Lia.lia.
    Qed.

    Lemma rw_cells_agreeS : forall A cs,
      rw_cells psegs m A cs ->
      (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
      rw_cells psegs m' A cs.
    Proof.
      intros A cs [[Hwf HB] HW] AG. split; [split; [exact Hwf|]|].
      - destruct HB as (B0 & B1 & BB). split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (BB i Hi). unfold mrd.
        rewrite cells_bytes_length in Hi by assumption. destruct (AG (A + Z.of_nat i) ltac:(Lia.lia)) as [E _]. rewrite E. reflexivity.
      - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi. destruct (AG (A + i) ltac:(Lia.lia)) as [_ W]. apply W, WW, Hi.
    Qed.

    Lemma bytes_at_agreeS : forall A bs,
      bytes_at psegs m A bs -> (forall a, A <= a < A + Z.of_nat (length bs) -> m' (wa a) = m (wa a)) -> bytes_at psegs m' A bs.
    Proof.
      intros A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
      rewrite (AG (A + Z.of_nat i) ltac:(Lia.lia)). reflexivity.
    Qed.

    Lemma arena_chain_RS : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_agreeS; [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pr_hdrS (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma librep_RS : forall d ps, librep m d ps LA LBL -> arena_blocks_of d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. pose proof ATOP_lo as AL. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha.
      destruct Ha as [Ha|[Ha|Ha]].
      - destruct Ha as (b & Hb & Hr). apply (pr_blkS b); [unfold L; apply in_or_app; right; apply in_or_app; right; exact Hb| exact (lbl_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - destruct Ha as (b & Hb & Hr). apply (pr_blkS b); [unfold L; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb| exact (lib_arena_not_tail st LB LA LBL m b HP Hb)| exact Hr].
      - unfold PDSL_STATICS in Ha. apply pr_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma statics_ptrs_RS : forall cs, rw_cells psegs m (PDSL_STATICS + 8) cs -> Z.of_nat (cells_size cs) <= 80 -> rw_cells psegs m' (PDSL_STATICS + 8) cs.
    Proof.
      intros cs RW SZ. eapply rw_cells_agreeS; [exact RW|]. intros a Ha. unfold PDSL_STATICS in Ha.
      apply pr_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma stdout_ptr_cells_RS : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. split.
      - eapply rw_cells_agreeS; [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pr_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - eapply rw_cells_agreeS; [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pr_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.

    Lemma prelro_cells0_RS : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pr_imgS a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia) ltac:(unfold PAEF_BLOCK; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_blk_RS : forall b A bs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb NT LOb HIb BA. eapply bytes_at_agreeS; [exact BA|]. intros a Ha. apply (pr_blkS b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma rw_cells_blk_RS : forall b A cs, In b L -> ~ In b (scr_tail LA) -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
      rw_cells psegs m A cs -> rw_cells psegs m' A cs.
    Proof.
      intros b A cs Hb NT LOb HIb RW. eapply rw_cells_agreeS; [exact RW|]. intros a Ha. apply (pr_blkS b); [exact Hb| exact NT| Lia.lia].
    Qed.

    Lemma stdout_file_RS : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_agreeS; [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pr_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
      - eapply rw_cells_agreeS; [exact F3|]. intros a Ha. cbn in Ha.
        apply pr_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PAEF_BLOCK; Lia.lia.
    Qed.
  End TransportsS.

  (** PA_minvR.minvc_close_lib with the client preservation from any base [sp] over armXS (the arms: sp = SPF + P_SAVES_OFF) *)
  Lemma minvc_close_libS : forall F (d d' : DS) st st' m m' S (c c' : vmc) LA LBL errv' (sp : Z),
    (* the opened invariant at m *)
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> librep m d (pws c) LA LBL ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    (* the segment *)
    rpres (ac_lb F ++ LA ++ LBL) sp (armXS (ac_lo F) (ac_sp F) S) m m' -> scr_ivs LA S ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL) m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    scratch_ok m' d' LA ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    PCONSTS_any F m' ->
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' S c c' LA LBL errv' sp V REL WF CH HP LR PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR SI MI' ST' HSO HP' ALLOCINJ' ERR' AUX' SCR' V' REL' WF' EAR EHV EA EH ET EB EP EC BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof (lb_not_tail st (ac_lb F) LA LBL m (ac_buf F) HP INB) as BNT.
    assert (INBL : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    exists LA, LBL, errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_RS (ac_lo F) (ac_sp F) sp S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact CH| intros b Hb; exact Hb]. }
    split; [exact SCR'|].
    split; [exact HP'|].
    split. { unfold pws. rewrite EHV. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             eapply (librep_RS (ac_lo F) (ac_sp F) sp S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); [exact LR| eapply arena_chain_blocks_of; exact CH]. }
    split; [exact ALLOCINJ'|].
    split; [rewrite HSO; eapply (stdout_file_RS (ac_lo F) (ac_sp F) sp S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_blk_RS (ac_lo F) (ac_sp F) sp S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_blk_RS (ac_lo F) (ac_sp F) sp S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR (ac_buf F));
               [exact INBL| exact BNT| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_RS (ac_lo F) (ac_sp F) sp S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UP|].
    split; [eapply (prelro_cells0_RS (ac_lo F) (ac_sp F) sp S st (ac_lb F) LA LBL m m' HP SI CE ltac:(Lia.lia) PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.
End AMinvS.

(** a munch inside target_run's frame [lo, SPF + P_SAVES_OFF) is an armXS preservation from SPF + P_SAVES_OFF *)
Lemma rpres_frameS {rc : runConstT} : forall st LB lo SP S W m m',
  RHEAP st LB m -> munch W m m' -> wmono psegs m m' ->
  Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= SP + P_SAVES_OFF) W -> ATOP <= lo -> AddrU.img_hi <= lo ->
  rpres LB (SP + P_SAVES_OFF) (armXS lo SP S) m m'.
Proof.
  intros st LB lo SP S W m m' HP MU WM FW CE CI.
  eapply rpres_of_munch; [exact HP| exact MU| exact WM| | exact CE| exact CI].
  eapply Forall_impl; [| exact FW]. intros [l h] [X1 X2]. right. cbn in *. lia.
Qed.

(* v2 (         ,              ,    ): cs8192O, cs16384O, rw_cells_presP_keepO, W17, winVP_W17, W17_arm, hn_band_of_parts,
   pscratch_W17 are             's                           (      's DU twin), imported above; no local copies. *)

(* ===================================================================== *)
(** ** The window of arms 1 and 2 (11-15 r1 section, r2 shapes)          *)
(* ===================================================================== *)

Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(** a %lu note argument's static form (P_a2_tailL's `lu`, restated) *)
Ltac luU H := split; [clear - H; lia| rewrite unsigned_lit by (clear - H; lia); reflexivity].

(** membership in a literal list by position (tauto searches the whole context: 20 s here) *)
Ltac inlst := cbn [In]; repeat first [left; reflexivity | right].

(** sc_dict's payload size (as cs8192O / cs16384O) *)
Lemma cs32768U : forall (j : list byte), Z.of_nat (cells_size [CB 32768 j]) = 32768.
Proof. intros j. vm_compute. reflexivity. Qed.

(** the window arms 1 and 2 carry: V, the hn and line bands (the dlen word) and the locals band (the slen word) *)
Definition W2u (F : actxP) (a : Z) : Prop := W17 F a \/ (ac_sp F + P_LOCALS_OFF <= a < ac_sp F + P_SAVES_OFF).
Lemma W17_W2u : forall F a, W17 F a -> W2u F a.
Proof. intros F a H. left. exact H. Qed.
Lemma winVP_W2u : forall F a, winVP F a -> W2u F a.
Proof. intros F a H. left. exact (winVP_W17 F a H). Qed.
Lemma W2u_arm : forall F a, W2u F a -> winArmP F a.
Proof.
  intros F a [H|H]; [exact (W17_arm F a H)|].
  unfold winArmP, P_LOCALS_OFF, P_SAVES_OFF, P_S_OFF, P_BANDC_OFF, P_BAND_OFF, P_BANDB_OFF in *. lia.
Qed.

(** PA_minvR.presP_armR with the arm's own bands (hn, line, locals) in the exclusion set: an arm that writes them and calls a
    library keeps everything [presP F (W2u F)] protects *)
Definition armXW (F : actxP) (S : list (Z * Z)) (a : Z) : Prop :=
  armX (ac_lo F) (ac_sp F) S a \/ (ac_sp F + 144 <= a < ac_sp F + 152) \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_V_OFF)
  \/ (ac_sp F + P_LOCALS_OFF <= a < ac_sp F + P_SAVES_OFF).   (* DU: the op-spill word [SPF+144, +152) in place of DP's hn word *)

Lemma presP_armXW {rc : runConstT} : forall F st LA LBL m m' S,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (armXW F S) m m' ->
  scr_ivs LA S -> presP F (W2u F) m m'.
Proof.
  intros F st LA LBL m m' S HP AOK PR SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
  pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
  unfold pclient, W2u, W17, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI, P_LOCALS_OFF, P_SAVES_OFF,
    P_S_OFF, acct_tailK_r2.P_OP_SPILL in HC.
  (* DU v2: armXW has three bands beside armX (op-spill, line, locals): 6 cases, as DP *)
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply PR; [exact Ha| left; Lia.lia|]. unfold armXW, armX, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros [[X|[X|X]]|[X|[X|X]]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia| Lia.lia| Lia.lia| Lia.lia].
    destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|].
    unfold armXW, armX, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros [[X|[X|X]]|[X|[X|X]]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia| Lia.lia| Lia.lia| Lia.lia].
    destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
  - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
    unfold armXW, armX, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros [[X|[X|X]]|[X|[X|X]]]; [Lia.lia| | apply NU; left; unfold PAEF_BLOCK in X; Lia.lia| Lia.lia| Lia.lia| Lia.lia].
    destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
Qed.

(** the five pscratch bands at the end (DU v2): the two scratch bands below band A ride across a [presP F (W2u F)] (no W2u
    address is in them); the op-spill cell, the line band and the locals band are handed in whole *)
Lemma pscratch_W2u {rc : runConstT} : forall F m m' scr sc2,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 48 scr] -> rw_cells psegs m (ac_sp F + 64) [CB 32 sc2] ->
  presP F (W2u F) m m' ->
  (exists s3, rw_cells psegs m' (ac_sp F + 144) [CB 8 s3]) ->
  (exists hl, rw_cells psegs m' (ac_sp F + P_S_OFF) [CB 240 hl]) ->
  (exists loc, rw_cells psegs m' (ac_sp F + P_LOCALS_OFF) [CB 56 loc]) ->
  pscratch F m'.
Proof.
  intros F m m' scr sc2 AOK S0 S0b PR S0c S1 S2. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [| split; [exact S0c| split; [exact S1| exact S2]]]].
  - exists scr. eapply (rw_cells_presP_keepO F (W2u F) m m'); [exact S0| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W2u, W17, winVP, P_V_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, acct_tailK_r2.P_OP_SPILL in X. cbn in Ha. lia.
  - exists sc2. eapply (rw_cells_presP_keepO F (W2u F) m m'); [exact S0b| exact PR| lia| cbn; lia|].
    intros a Ha X. unfold W2u, W17, winVP, P_V_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF, acct_tailK_r2.P_OP_SPILL in X. cbn in Ha. lia.
Qed.

(** the line band from the 8-byte dlen word at its start and the rest (r2: the dlen word of arms 1 and 2 at SPF + P_S_OFF) *)
Lemma hn_band_of_partsU : forall F m (w : word) (h2 : list byte),
  rw_cells psegs m (ac_sp F + P_S_OFF) [C8 w] -> rw_cells psegs m (ac_sp F + P_S_OFF + 8) [CB 232 h2] ->
  exists hl, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl].
Proof.
  intros F m w h2 W R.
  assert (X : rw_cells psegs m (ac_sp F + P_S_OFF) ([] ++ [C8 w; CB 232 h2] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + P_S_OFF + Z.of_nat 8) with (ac_sp F + P_S_OFF + 8) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.

(** the locals band from the slen word and the rest *)
Lemma loc_band_of_partsU : forall F m (w : word) (l1 : list byte),
  rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [C8 w] -> rw_cells psegs m (ac_sp F + P_LOCALS_OFF + 8) [CB 48 l1] ->
  exists loc, rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc].
Proof.
  intros F m w l1 W R.
  assert (X : rw_cells psegs m (ac_sp F + P_LOCALS_OFF) ([] ++ [C8 w; CB 48 l1] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact W|]. cbn [cells_size csize Nat.add].
    replace (ac_sp F + P_LOCALS_OFF + Z.of_nat 8) with (ac_sp F + P_LOCALS_OFF + 8) by lia. exact R. }
  pose proof (rw_cells_merge psegs m _ [] _ [] X) as Y. cbn [app cells_size csize Nat.add] in Y.
  eexists. exact Y.
Qed.
