(*                        (for       , piece of                               ; api r2          UBSAN pin            , lps         ):
                               = the r2 UBSan (DU) twin of my                             (        , in      ), same module and
   lemma names (   ), made by                      with exactly the rules of          's DU A_closeXP twin: the image / vocabulary
   imports (D17b/DU: AddrU, DUImg, DU RMallocRep / RMallocTree / RMalloc_iface / StdioFiles / RDriver_kit / RDriver_iface /
   RMalloc_ifaceP, DU Tr2/{PSpFrame, ArmStmtP}, D17b/DU/Sp/USpPres for PSpPres, DU Tr2/Sp {PA_fr_lib, PA_lib, PA_minv, PA_supd,
   PA_supdS, A_closeXP}); ZdStmtDP.hook_XP -> HookU.hook_X; AddrP. -> AddrU.; pactx_ok destructs with 6 names. Every statement
   and proof is otherwise the plain text's. *)
(*             for        (claim               )            (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/A_closeXSP.v = the
   11-15 D17b/DP/Sp/A_closeXSP.v (w2 /       text, md5         ) RETARGETED to the r2 vocabulary (RULING      same module
   and lemma names) by                                   , with the edits of          's Tr2/Sp/A_closeXP (        ): the imports
   D17b.DP.Sp.PSpFrame -> D17b.DU.Tr2.PSpFrame, D17b.DslSpec.ArmStmtP -> D17b.DU.Tr2.ArmStmtP, D17b.DP.Zd.ZdStmtDP ->       's
   D17b.DU.Tr2.Sp.ZdStmtDP, PA_fr_lib / PA_lib / PA_minv / PA_supd / PA_supdS / A_closeXP -> their D17b.DU.Tr2.Sp twins, PA_sites
   dropped; the two destructs of pactx_ok take the 7th conjunct (           C1); the four lupX stack-case bullets unfold
   P_V_OFF before lia (the r2 lupX names the V window by P_V_OFF; 11-15: literals), as in A_closeXP's port.
   Every statement is the 11-15 one over the r2 vocabulary; every proof is the 11-15 one. *)
(*         (Part D,           ): the {02,13,14} PLAIN twin of                   (md5         ), by mmap-port's
                     (                             U -> P names, HookU.hook_X -> HookU.hook_X, A_closeX -> A_closeXP,
   A_supdS -> PA_supdS; no hand change). Consumer: plain arm 20 (P_infpush). NEW. *)
(*         (Part D,           ): A_closeXP.minvc_close_hookX (         an ALLOCATING call, the zalloc hook's cells included)
   for a call that ALSO writes dsl.c's output buffer (A_supdS's libdomS: scratch-tail payloads past their 16-byte chain
   header,        ). The caller gives the scratch layer at m' (sc_out's new contents), as PA_supdS.minvc_close_supdS does.
   Consumer: arm 20 (inflate: it may grant the window and writes sc_out). The transports are A_closeX's, re-proved over
   libdomS (the only change: an XL address may also be a scratch-tail payload, which is still a heap block). *)
(* unit-d            (G2 ORIG_S, the close family): Orig/ edition r1 of the mover's twin (        ), the same two edits as
   A_closeXP r1: [minvc_close_hookXS] takes [PCONSTS_any F m'] LAST; [pl_stackXS] names the V window by P_V_OFF (the twin
   kept the patched frame's 496 / 1144), and [presP_supdXS] unfolds P_V_OFF after its apply.
   r2 (over           's PA_supd r1          and my PA_supdS Orig r1): [pl_stackXS] unfolds P_V_OFF (a Definition) in its
   window hypothesis before its lia. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supd. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_supdS. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import A_closeXP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section CloseHookXS.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Section TransportsXS.
    Variables (lo sp : Z) (XL : Z -> Prop) (st : PState) (LB LA LBL : list block) (m m' : mem).
    Let L := LB ++ LA ++ LBL.
    Hypothesis HP : RHEAP st L m.
    Hypothesis XLH : libdomS LA LBL XL.
    Hypothesis CE : ATOP <= lo.
    Hypothesis LOSP : lo <= sp.
    Hypothesis PR : rpres L sp (lupXH lo sp XL) m m'.

    Let ND := RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP.

    Lemma In_LBL_XS : forall b, In b LBL -> In b L.  Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. right. exact Hb. Qed.
    Lemma In_LA_XS : forall b, In b LA -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. right. apply in_or_app. left. exact Hb. Qed.
    Lemma In_LB_XS : forall b, In b LB -> In b L.    Proof. intros b Hb. unfold L. apply in_or_app. left. exact Hb. Qed.

    Lemma xl_heapXS : forall a, XL a -> a < ATOP /\ (a < AddrU.img_lo \/ AddrU.img_hi <= a).
    Proof.
      intros a Ha. destruct (XLH a Ha) as [(b & Hb & Hr)|[(b & Hb & Hr)|(b & Hb & Hr)]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LBL_XS b Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_XS b (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_XS b (In_scr_tail _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    Qed.

    Lemma blk_not_hookXS : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b -> ~ HookU.hook_X a.
    Proof.
      intros b a Hb Ha HX. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      pose proof (hook_X_img a HX). Lia.lia.
    Qed.

    Lemma xl_not_inXS : forall b a, In b L -> ~ In b LBL -> ~ In b (lib_arena LA) -> ~ In b (scr_tail LA) ->
      blk_addr b <= a < blk_addr b + blk_size b -> ~ XL a.
    Proof.
      intros b a Hb N1 N2 N3 Hr Xa. destruct (XLH a Xa) as [(b2 & Hb2 & Hr2)|[(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)]].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N1. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LBL_XS _ Hb2) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LBL_XS _ Hb2) NE). Lia.lia.
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N2. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LA_XS _ (In_lib_arena _ _ Hb2)) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LA_XS _ (In_lib_arena _ _ Hb2)) NE). Lia.lia.
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. apply N3. rewrite (nodup_map_inj blk_id L b b2 ND Hb (In_LA_XS _ (In_scr_tail _ _ Hb2)) E). exact Hb2. }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb (In_LA_XS _ (In_scr_tail _ _ Hb2)) NE). Lia.lia.
    Qed.

    Lemma pl_imgXS : forall a, AddrU.img_lo <= a < AddrU.img_hi -> AddrU.seg2_lo <= a -> ~ ralloc_static a -> ~ HookU.hook_X a ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a Ha H35 NS NH. pose proof ATOP_lo as AL. apply PR; [Lia.lia| right; left; split; [Lia.lia| exact NS]|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; Lia.lia| pose proof (xl_heapXS a X); Lia.lia| exact (NH X)].
    Qed.

    Lemma pl_blkLBXS : forall b a, In b LB -> blk_addr b <= a < blk_addr b + blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LB_XS b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LB_XS b Hb)| exact Ha]|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; Lia.lia| | exact (blk_not_hookXS b a (In_LB_XS b Hb) Ha X)].
      revert X. apply (xl_not_inXS b); [exact (In_LB_XS b Hb)| | | | exact Ha].
      - intros HbL. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_intror HbL)))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_lib_arena _ _ HbA))))).
      - intros HbA. unfold L in ND. rewrite map_app in ND. exact (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb) (in_map _ _ _ (in_or_app _ _ _ (or_introl (In_scr_tail _ _ HbA))))).
    Qed.

    Lemma pl_hdrXS : forall b a, In b LA -> blk_addr b <= a < blk_addr b + 16 -> 16 <= blk_size b ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros b a Hb Ha SZ. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_XS b Hb)) as (R1 & R2 & R3 & R4 & R5).
      apply PR; [Lia.lia| right; right; exists b; split; [exact (In_LA_XS b Hb)| Lia.lia]|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; Lia.lia| | exact (blk_not_hookXS b a (In_LA_XS b Hb) ltac:(Lia.lia) X)].
      destruct (XLH a X) as [(b2 & Hb2 & Hr2)|[(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)]].
      - assert (NE : blk_id b <> blk_id b2).
        { intros E. unfold L in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND. rewrite map_app in ND.
          apply (nodup_app_both _ _ (blk_id b) ND (in_map _ _ _ Hb)). rewrite E. exact (in_map _ _ _ Hb2). }
        pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_XS b Hb) (In_LBL_XS _ Hb2) NE). Lia.lia.
      - destruct (bptr_eq_dec (blk_id b) (blk_id b2)) as [E|NE].
        + pose proof (nodup_map_inj blk_id L b b2 ND (In_LA_XS b Hb) (In_LA_XS _ (In_lib_arena _ _ Hb2)) E) as ->. Lia.lia.
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_XS b Hb) (In_LA_XS _ (In_lib_arena _ _ Hb2)) NE). Lia.lia.
      - destruct (bptr_eq_dec (blk_id b) (blk_id b2)) as [E|NE].
        + pose proof (nodup_map_inj blk_id L b b2 ND (In_LA_XS b Hb) (In_LA_XS _ (In_scr_tail _ _ Hb2)) E) as ->. Lia.lia.
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (In_LA_XS b Hb) (In_LA_XS _ (In_scr_tail _ _ Hb2)) NE). Lia.lia.
    Qed.

    Lemma arena_chain_LXS : forall head ar LA', arena_chain psegs m head ar LA' -> (forall b, In b LA' -> In b LA) -> arena_chain psegs m' head ar LA'.
    Proof.
      intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA'] CH SUB; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply (rw_cells_agree' m m'); [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pl_hdrXS (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma stdout_ptr_cells_LXS : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. split.
      - eapply (rw_cells_agree' m m'); [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pl_imgXS; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pl_imgXS; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma prelro_cells0_LXS : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pl_imgXS a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia)
                  ltac:(unfold HookU.hook_X, PAEF_BLOCK; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_LBXS : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb LOb HIb BA. eapply (bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLBXS b); [exact Hb| Lia.lia].
    Qed.

    Lemma stdout_file_LXS : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply (rw_cells_agree' m m'); [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pl_imgXS; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact F3|]. intros a Ha. cbn in Ha.
        apply pl_imgXS; unfold ralloc_static, HookU.hook_X, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma pl_stackXS : forall a, sp <= a -> ~ (sp + P_V_OFF <= a < sp + P_V_OFF + 648) -> a < 2^64 ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
    Proof.
      intros a H1 H2 H3. unfold P_V_OFF in H2. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. apply PR; [Lia.lia| left; exact H1|].
      intros [[X|X]|X]; [unfold P_V_OFF in X; Lia.lia| pose proof (xl_heapXS a X); Lia.lia| pose proof (hook_X_img a X); Lia.lia].
    Qed.
  End TransportsXS.

  (** THE CLOSE: A_closeXP.minvc_close_hookX over libdomS, with the scratch layer at m' from the caller *)
  Lemma minvc_close_hookXS : forall F (d d' : DS) st st' m m' XL (c c' : vmc) LA LBL LBL' errv',
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    stdout_ptr_cells m -> prelro_cells0 m -> stdout_file m (ps_so st) ->
    pactx_ok F ->
    rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupXH (ac_lo F) (ac_sp F) XL) m m' -> libdomS LA LBL XL ->
    mem_inv psegs m' -> stk psegs m' (ac_lo F) (ac_sp F) -> ps_so st' = ps_so st ->
    RHEAP st' (ac_lb F ++ LA ++ LBL') m' -> allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> rw_cells psegs m' RERRNO [C4 errv'] -> rauxv_ok m' (ac_ab F) ->
    librep m' d' (pws c') LA LBL' -> scratch_ok m' d' LA ->
    VAT psegs m' (ac_sp F + P_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c ->
    d_arena d' = d_arena d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    PCONSTS_any F m' ->   (* Orig/ r1: the constant band at m', LAST *)
    MemInvPc librep hp F d' st' m' c'.
  Proof.
    intros F d d' st st' m m' XL c c' LA LBL LBL' errv' V REL WF CH HP PAY CFG IB1 IB2 IB3 UP UR SO
           AOK PR XLH MI' ST' HSO HP' ALLOCINJ' ERR' AUX' LR' SCR' V' REL' WF' EAR EA EP EC BAND'.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    exists LA, LBL', errv'.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact BAND'|].
    split. { rewrite EAR, EA. eapply (arena_chain_LXS(ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    split; [exact SCR'|].
    split; [exact HP'|].
    split; [exact LR'|].
    split; [exact ALLOCINJ'|].
    split; [rewrite HSO; eapply (stdout_file_LXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact SO|].
    split. { rewrite EP. eapply (bytes_at_LBXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| unfold zlength in *; Lia.lia| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact PAY]. }
    split. { rewrite EC. eapply (bytes_at_LBXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR (ac_buf F));
               [exact INB| exact IB1| unfold zlength in *; rewrite to_bytes_length; Lia.lia| exact CFG]. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR'|].
    split; [eapply (stdout_ptr_cells_LXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UP|].
    split; [eapply (prelro_cells0_LXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); exact UR|].
    split; [exact MI'|]. split; [exact ST'|]. exact AUX'.
  Qed.

  (** [presP F (winVP F)] from such a call's preservation (A_closeXP.presP_supdX over libdomS) *)
  Lemma presP_supdXS : forall F st LA LBL XL m m',
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupXH (ac_lo F) (ac_sp F) XL) m m' ->
    libdomS LA LBL XL -> presP F (winVP F) m m'.
  Proof.
    intros F st LA LBL XL m m' HP AOK PR XLH a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stackXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); try unfold P_V_OFF; Lia.lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLBXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_imgXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [Lia.lia| Lia.lia| |].
      + intros R. apply NU. right. left. exact R.
      + intros HX. apply NU. left. unfold HookU.hook_X, PAEF_BLOCK in HX. Lia.lia.
  Qed.
End CloseHookXS.

