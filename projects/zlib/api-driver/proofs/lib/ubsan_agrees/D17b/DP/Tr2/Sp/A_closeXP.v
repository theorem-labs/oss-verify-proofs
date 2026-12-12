(*           for        (claim              )            (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/A_closeXP.v = the
   11-15 D17b/DP/Sp/A_closeXP.v (w2 text) RETARGETED to the r2 vocabulary (RULING      same module and lemma names) by
                                   the imports D17b.DP.Sp.PSpFrame -> D17b.DP.Tr2.PSpFrame, D17b.DslSpec.ArmStmtP ->
   D17b.DP.Tr2.ArmStmtP, D17b.DP.Zd.ZdStmtDP ->       's D17b.DP.Tr2.Sp.ZdStmtDP (        ), PA_fr_lib / PA_lib / PA_minv ->
         's D17b.DP.Tr2.Sp twins, PA_supd ->         's D17b.DP.Tr2.Sp.PA_supd (lupX over the r2 V window), PA_sites dropped
   (no name of it is used); the two destructs of pactx_ok take the 7th conjunct (           C1, ArmStmtP 4b15e327); the five
   lupX stack-case bullets unfold P_V_OFF before lia (the r2 lupX names the V window by P_V_OFF; 11-15: literals).
   Every statement is the 11-15 one over the r2 vocabulary; every proof is the 11-15 one. *)
(*         (Part D,           ): DU/Sp/A_closeX.v on the plain image (U -> P renames; hook_X = ZdStmtDP.hook_XP). A_close.minvc_close_hook for a call that ALLOCATES through the zalloc hook: its client
   preservation also lets the hook's two image cells change (ZdStmtDP.hook_XP =          's tick and dsl.c's fa_n; every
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_A_closeXP () := KReplay.lz_vm "##UaI99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Stdio9stdout_st00C:!sqVD17b2DP:!st$Files;!sy&fileI47Corelib4Init5Logic2ex00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3!ts29Datatypes4list00!u;83and00C!wDV3Lib4Step8rw_cells!w?_5DPImg5psegs!vO>Z!v&I1!xrj:file!uS%!v|=bool!v|/!u'6!w#X!{E0o_activeC56Stdlib6ZArith6BinInt1Z3add!vW@1!tR\6Prelim7zlength!uBb6so_buf!slb8so_first!vxflbf_nl!~B:q00!w:<4landC!~`@;bv_unsigne!we-!}W82I!}<Z5Cells4cell00K!skf5!tx<3nat!}9/!sE71!u^B1C!sF+5Lists7ListDef6!x?$nC!se;6!z>h8to_bytes!xE<2leK!~LA!ux3!#8_+1K!#6d;1C<!#4C\3Tr22Sp7PA_supd?!#6r&!sM%'!uB>t!sB<6of_natC!yH`:!tU%size!#9<_>!uH+bound!#5><powC>!vgd9A_closeXP:CloseHookX<TransportsLX7pl_imgX!uLW6Common7RunDraw:atop_rang!vB\8RunConst4ATOPC4!v<&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!{[:q01!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#5<?!#8d<>pow_pos_nonneg!#9N74True!sj>:pow!sf9!tU,:comparison!sp>7!sL%eI!ui5:ZM!ut,!s\$!zO$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Bt<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#=@<!v>%!t8J5!t8E3!t8<6option02!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#=>A1!sxA=!sx0C!{><4find!xuF3!sJF7!sJF6!#Eb8or!#O'95False00!#6`73not!#L}^=RMalloc_iface=r!s3%static!#@`e8ZdStmtDP7hook_XP".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the footprint of an allocating library call: [lupX]'s, plus the zalloc hook's two image cells *)
Definition lupXH (lo sp : Z) (XL : Z -> Prop) (a : Z) : Prop := lupX lo sp XL a \/ ZdStmtDP.hook_XP a.

(** the hook's cells are image statics of the writable segment *)
Lemma hook_X_img : forall a, ZdStmtDP.hook_XP a -> AddrP.seg2_lo <= a /\ AddrP.img_lo <= a < AddrP.img_hi.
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
    Lemma blk_not_hook : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b -> ~ ZdStmtDP.hook_XP a.
    Proof.
      intros b a Hb Ha HX. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
      pose proof (hook_X_img a HX). lia.
    Qed.

    Lemma pl_imgX : forall a, AddrP.img_lo <= a < AddrP.img_hi -> AddrP.seg2_lo <= a -> ~ ralloc_static a -> ~ ZdStmtDP.hook_XP a ->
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

    Lemma img_cells_LX : forall A cs, rw_cells psegs m A cs -> AddrP.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrP.img_hi ->
      (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
      (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
      (A + Z.of_nat (cells_size cs) <= AddrP.d_fa_n \/ AddrP.d_fa_n + AddrP.dz_fa_n <= A) ->
      (A + Z.of_nat (cells_size cs) <= PAEF_BLOCK + 8 \/ PAEF_BLOCK + 12 <= A) ->
      rw_cells psegs m' A cs.
    Proof.
      intros A cs RW H1 H2 H3 H4 H5 H6 H7 H8. eapply (rw_cells_agree' m m'); [exact RW|]. intros a Ha.
      apply pl_imgX; unfold ralloc_static, ZdStmtDP.hook_XP; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; lia.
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
        apply pl_imgX; unfold ralloc_static, ZdStmtDP.hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
      - eapply (rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pl_imgX; unfold ralloc_static, ZdStmtDP.hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia.
    Qed.

    Lemma urelro_cells0_LX : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pl_imgX a ltac:(lia) ltac:(lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia)
                  ltac:(unfold ZdStmtDP.hook_XP, PAEF_BLOCK; lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_LBX : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb LOb HIb BA. eapply (bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLBX b); [exact Hb| lia].
    Qed.

    Lemma stdout_file_LX : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_closeXP ()) [] "#%pmp%1p%2p%3p%4p'2g0000g001;S10p,1mf0O2g002NS11g002hS12g003KS13g003iS14Q!s%1g004NS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;Q1;Q11Q!s/'g0053S1<Q12Q13Q17!sW%=O1S1>Q1>!sR$>Q1>g005SS1?g005nS1@g0074S1Ap,1mg008<S1B!t]/8ZS1CQ!s%3!u$+!s5/CQ!u/'DO1S1EO1S1FO1!s$=S1Gg009?S1Hf3g00:QS1Ig00;1S1Jg00;OS1Kf5O1g00<XS1LQ!tj-!tG'C!s51!s/2CQ1D!t;'MO1S1N!t]?O!t/14Q19!sC,PO1S1QO2S1Rg00=5S1Sn010!s#$20100Q1IQ1JQ!u%%Q1LQ1Og00=SS1TQ!uF$>[S1Uf5O1O2S1VO2Q!sh00!sh4O!sG:g00?aS1W!sL%B!ue1!v754!x#1!s+%5!uM'X!s,%YO!v6>Z!t41!t'>!sm@[!uC3OQ1Q!t%$5O1f2!uS+@iS1\!uS+XO1S1]!s1$C!s%~!zz'^!u6=_!s;7`!s;7a!u`01f1O;O4Q!}+$B2S1b!u^%BLS1cg00BjS1dQ1:f3O2!{I4!~c$e!t%,f!yN$O3S1gQ1?Q1@Q!}s%!z+%CTS1hg00D4S1ig00E9S1jg00F>S1kQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00F]!#Kr4!s$~!s$~!s$~!s$~!s$uS1l!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S!#nW'G<S1nQ1iO1O3S1oO4S1pQ1?Q1b!#m>$G\S1qQ1=g00H;S1rQ1JQ!#i6&f0O3g00H[S1s!s;'1O3!#ci$IcS1tQ1VQ1QO2!su$IQ!#l7'J?S1uO3!s=$<Q1JO1Q1Uf6O1Q1n!s5$O3pB1000O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3Q10p,2m'f2O2f0!#pK1Q!#p10!#e,1GQ1Hf3!#ka+7O1Q1RQ!#ll<7!#ll&Q1T!vR&7!#lb$v!#lb?7!#lb>Q1W!sG%ZQ!#jfHQ1\!sW%]Q!#h];Q!#gj%!xe,Q!x`$Q!x[+7!x['Q!xV%7!xV+Q1tQ1v!xQ2!t?$!xL58!xL?!x@'!x8'!x0'!whR4!vg,8!whC8!wh58!wh%w!wh@8!whC8!whS8!whDb!sP$cQ!#m8$4O2Q!#lq'!x&B8!x&28!x&1w!x&28!x&99!x&U!|{+6!|{/!x0D6!w/,:!x0C:!x05:!x0%x!x0@:!x0C:!x0S:!x0R6!x0N:!x02:!x01x!x02:!x09;!x0O!wqI7!vp,;!wqC;!wq5;!wq%y!wq@;!wqC;!wqH!#7`'\!sW%!wqN7!wqN;!wq2;!wq1y!wq2;!wq9<!wqM!|s+:!|s%!wwA9!vv,=!wwC=!ww5=!ww%z!ww@=!wwC=!wwH5!ww,=!wwR9!wwN=!ww2=!ww1z!ww2=!ww9>!wwG!w`@:!v_,>!w`C>!w`5>!w`%{!w`@>!w`C>!w`H!#7G'\!sW%!w`62!w`::!w`N>!w`2>!w`1{!w`2>!w`9?!w`E!|Q+>!|Q+!wf5<!ve,@!wfC@!wf5@!wf%|!wf@@!wfC@!wfH8!wf,@!wf:4!wf:<!wfN@!wf2@!wf1|!wf2@!wf9A!wf?!wO7=!vN,A!wOCA!wO5A!wO%}!wO@A!wOCA!wOH!#6l'\!sW%!wO65!wO:=!wO4!$1W,Q1hQ1iQ1jQ1mf1O2Q!#N~'!sr,!wu4!uo$f1!wu+A!wu1}!wu2A!wu9B!wu=!|U+B!|U%!w~2?!v},C!w~CC!w~5CO1!t3%!w{<C!w{CC!w{H;!w{,C!w{:7!w{:@!w{L4!w{JD!w{$4!w{+D!w{1T!sM/!x/2D!x/9E!x/?!uH4A!uHL5!uHJE!uH$5!uH+E!uH9E!uH6E!uH9F!uH;!zO+F!zO%!uQ1C!uQL8!uQJH!uQ$8!uQ+H!uQ9H!uQ6H!uQ9I!uQ=!t~>9!t~JI!t~$9!t~+I!t~9I!t~6I!t~9J!t~9!wO+J!~x3!u/1;!u/JL!u/$<!u/+L!u/9L!u/6L!u/9M!u/;!tP:M!tP$=!tP+M!tP9M!tP6M!tP9N!tP7!vW+N!{$+!tY4O!tY$?!tY+O!tY9P!tY6P!tY9Q!tY9!sv1Q!sv6Q!sv9R!sv5!uO+R!uO%!t#-S!t#6T!t#9U!t#5g00J_S1~Q!$R93!#HI&!#HR42m'!#`m4YO!#:BA!sG$!#:B0YO1O2S!#Ia$!#:E;!s^$!#:E>!sG$!#VyN!sW$!#`mE!ud-OQ1oO4S21!{H<!uB$!#Cd,Y!ym020!wh2Y!wh9ZO!#[|S!s-&3fQQ!x50!x+ET!w',X!x+CX!x+5X!x+%!#?K@X!x+CX!x+SXO!#R;PTO!#:V1!x3>X!x32X!x31!|u3X!x39Y!x3UfM!x'$!wzES!vy,W!wz9S23!sJ2!w}1W!w}%4!w}6S25!sa2!x$5S2!#R,'W!sJ%!x'5S27!x-2O!x-,W!x-9S28!x1<S!x1NW!x12W!x114!x12W!x19X!x1MfI!x%-!wx6R!vq,V!|tCV!wu5V!wu%9!|t@V!|tCV!|tHN!wl,V!|t:JO;S2:!wl8R!wlNV!wl2V!wl19!wl2V!wl9W!wlEfEg00K9S2;!w`5Q!v_,U!w`CU!w`5U!w`%<!w`@U!w`CU!w`HM!w`,U!w`:IO;S2=!w`8Q!w`/S2!zf4!#E+0EO!#E+,S2?O4S2@!x8<!u|$fE!x8+U!x8%S2A!x;'<!x;$S2B!x>,U!x>9V!x>5S2CO2S2DO2S2EO2S2FO2g00KTS2Gp,1m!x>+2=fA!ta$!#BU$Gf0O2S2Hg00LoS2If0!x,$Gg00MKS2Jg00MkS2KQ2!#m3$!yI$g00O4!#T40SQ23Q25Q26Q!#5'528fKO;S2LfCO5!tI'SQ1GO2S2M!s4$L!tk$JQ2KQ2!#HF$2g00P@!$bO&!$d,$2N!s6$9O1S2OO2S2P!t^&P]S2Qf2g00RJS2Rp,2rcO1!t9'!$jT1!s%\!$er:4Q!$eS6!s$Sg00SXS2S!u3&O2!y,$!s5'!u<m`!tYE!s$22O2S2Tg00T^S2UQ1?Q!w|21lO1S2VO2S2WQ2PO2S2XO2!sO31!$p,4!$iE,S2YO1S2ZO2S2[!sk$O2S2\g00UES2]Q2MQ2X!sv1Jf0i241xpB0124Q2ZO1S2^O2S2_!sg$g00UnS2`!sb$Mg00VTS2ap-0Q2MO2Q1b!s1%Q2MO3eO3g00VnS2!~s%J!t6$Jf0!t'&!s4$!$j7$WSS2cQ1tf1f0O2O1i251y!sM$5!tX'WQ2_g00X1S2d!su'!s%/L!t%0!s19L!sS&2a!tE%XW!tP+Y:Q1L!tM&4O2i261m!s]$6i271n!s1$7S2e!vD$G!sh%!|}$Q2VQ2^g00Y^S2fg00ZCS2g!tg,2!s%$!t_92g!so&2Jf0O!#Br&4S2hQ1lQ2Z!sD'ZO2O<OBS2iQ2P!s%$!s>%P!#:I%J!s=%O3eO<O6f1O4S2jQ2\Q!yq%!#4E$4O2S2kQ2If4Q2WO2S2l!yg&!s;'[!y7%mQ2]!s;$l!sA,_O2Q2`!s6$kQ!x_&k!x_,kQ2k!x_$Q!xZ+2I!u`0I!s='cQ2I!xU'!xP/S2nf4f4!uQ%f4O2!xa%Q2i!uJ$3O4S2oQ2mg00ZbQ2NQ!#4]$p!t%$SQ2NO2S2q!#5^%2OO2!s?'PO2!#7x&r!s/'s!sN'!s\$tg00[JS2ug00[f!t&%f1O3pB0000i282Ha!ts$8S2vQ2tQ2u!sf'!t'+pB1!sF$wf1Q2ag00\Jg00]0!t4'O2Q2qeO1S2xQ2!#:a$ng00]QS2yO1Q1<Q2yO1g00^=Q1Jf1O2S2zg00^[S2{Q1J!sB$_9S2|g00_]S2}!s;'`HS2~g00`gS30Q30g00aGS31g00agS32Q!sQ&Q2~Q!sG$Q!sB$bKS33!sB;oS34!{~%cZS35!{R'S36g00d=S37g00d!}>%5O2S38O4g00eGS39O7S3:Q!t&9Q!s}$Q38g00egS3;g00fNS3<!s<$6Q!t9%!{V$3O4Q!ss%=O7S3>g00g1S3?Q30O1Q!uM9!tDB!u>%!#8C7P!#7F0S3@O2Q37Q38!tU&!uGCQ3;!t/@!s%5CQ1MO1!s$=S3AO2!tL&O7S3BO8g00gS!tU+31O2S3Cg00h5f0f2!|I$Ig00hgS3D!#FD&g00iGf0f2O2Q3DO3dg00j3!tw$Sf1O3O4S3Ei294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!}v%!x&$1?Q2HQ2If0Q2[O2S3FO2S3G!#4+%3@f1!}G$f1Q!uL$2S3H!|F-<f0f9f4O2i2=7__arith!t8$=i2>6__sat8!s6$>i2?!s6%7!s6$?!s<'@3Ha0!s3$@i2A2B!s2%Ai2B5ATOPR!s5$B!t],!}F$If2!t]&eQ!#@p+2TQ!#6;%oQ2mQ2pQ2sQ2vQ2wQ!}r$p-0!}u%Q!}p/Q2zQ!}_&Q2|!yA9!zr::g00jRS3I!sE7f3O6S3JO7Q!{a+!{J[!zA84Q1E!zD?O1S3K!{r2S3LO8Q3CQ3E!yG%!y;%!y2%!y&%i2C4__p!y8%C!vQ'?Q2H!#u]$tQ3Kf!z~$M!xv/!s+$Cf0Q2If9!y`$!y-$3!x{%!x[%!xg/!x`%!xZ%!xQ'!t%$!xBU!s%+!xKZ>!wg'g00k6S3N!#6Z9kZS3O!y6P!x^R!%0~'!#Gp'!s;+!%4z%S3!#5E%S3Q!xZ3R!#5N3!z:$!u$}!tw/C!u-4!sJ+eO!zU4S!s95TO2S3U!u72!|f94O6S3V!uR~!w?/4Q!w05WO2S3X!tzH5O6S3YO7!tc<!s]96O6S3Z!#:XG<!ycO!s%+!%=C@3[O2!sz-7O1S3\O2S3]!#=s,^O7!s$&6!#3ZB!#3R$i2D4__p!#GQ$Di2E4__p3!s4$Ei2F4__p4!s4$F!~333Gg00l>S3_!#8V&Rf1O2!#;`$!s:+T!s:$3!s:0W!s:$4O2Q1?f5!#:f$1LQ3[Q3\!#:l$`!#[C&g00lXS3a!#5+'!#521!s+$D!s+$E!s+$F!#pd$3[f9!#:2$9!t%$W!t%$S3b!s;/T!vg$6O1S3cO2S3d!sC-!#8B5!|f-3P!wi9e!s^,2!%<y%S3fO2S3g!#6z%6!#6zLg00m5S3hg00mNS3if2O1O1!#7-W!#<PpJQ3=!#<0-!#7B7!~gp!|^>!~p+!#4n5jO2S3kQ3]O3!~w2V!~\>!#6mWC!ta6!s2&8O1!s$?S3lO2S3m!tp2Y!}|O!}t%!}l%!xc1?f1Q3F!}5/1LQ3j!{u&n!}T+!}Q&l!}Q'O2Q!}+I!#?D&1LQ3lQ!|W%o!|t/j!vM$EO1S3pO2S3q!#@?$1Gf9!{z&5!{zMQ!{u$nfS3r!{u&O5i2G1B!sE$G!#Pe$i2H1!#Pp$HO6Q2;Q2>Q2Ff=!s1$@Q2EQ!#bR/OQ2?f9!vL%!th$Of0O2S3sQ!#bM'O!#a0%!#e5-F!#e5-!x9$!$,x$2Qf1!}Z2!#V5'Of2O2S3t!#GS$!t$+1mO1S3uO2S3vO2S3w!wW%!sN+R!#5l$xQ2]Q3tQ3wQ!si1!#X]-QO1S3yO2S3z!#Vc$3t!sT$ap-0Q3t!#Vc'!s=$!#VcB2nf2!#Lx%J!#8#$vQ3zQ!#[y^2e!u$$O!#[:&OO2Q3uQ3yQ2fQ!#[0KhQ1mQ1Q!sk'Q!#Zp$!#ZM'3{Q3xQ!#5Ko!~tFOO2S3|!#IR1}!#>oM|!sp'Q!#T`,!#6h-B!~mC!sd$?Q!zz+!yP$Q!#P+34f1O2!}+-@!|l'H!#9U1!vg$!#97s}Q3JO7S3~!uP,L!#5?I!#Li'3sf1O2S40Q!#Lb<4!uw$S41!ug$3!ug7M!ug:!#L1e~!#;hqV!#EQR3e!#D`'3f!yh2!tIQY!tINU!tA'cO2S4!tD_!#H:NXQ!#G-,!#IQS7O6Q!#GbT!#<d/B012Fi2I4__p!#eZ$I!y]640!#<w$f3!#Z]%gO!#GV'f4!s:&d!s:-!#GE%3b!s:$1?f6Q!#GD+Q!#G?N!s+$I!#GE'4!#V6%W!s0+T!s0+R!s0$!|E&7!|E7hQ3if1O!#Ef4!|N1!|H~!|H{k!z}'p!|@2!|%fmQ!{v0!#Cfe!yf4q!y>'!yc'o!yAP!y5&l!xy+n!xy/5!xy:r!xy&O!{_%8!s+$!#BZ&AQ2Df5!s1$BQ2Cf1f0O4!s$3i2J2F6!s^$Ji2K2F!sp%K!#oA$n20!$%Z&12!s/&i2L1H!sK$Li2M2F!#Q\$M!sW=!sR'N2F!#R>$N!sR'11!sR;O2F!#Rx$O!s~+!sR<P2F!#`-$P!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2Q2so!s2$Qo").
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stackX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); try unfold P_V_OFF; lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLBX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_imgX (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [lia| lia| |].
      + intros R. apply NU. right. left. exact R.
      + intros HX. apply NU. left. unfold ZdStmtDP.hook_XP, PAEF_BLOCK in HX. lia.
  Qed.
End CloseHookX.
