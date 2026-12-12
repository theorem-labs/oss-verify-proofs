(*             for        (claim               )            (api r2          PLAIN, lps         ): D17b/DP/Tr2/Sp/A_closeXSP.v = the
   11-15 D17b/DP/Sp/A_closeXSP.v (w2 /       text, md5         ) RETARGETED to the r2 vocabulary (RULING      same module
   and lemma names) by                                   , with the edits of          's Tr2/Sp/A_closeXP (        ): the imports
   D17b.DP.Sp.PSpFrame -> D17b.DP.Tr2.PSpFrame, D17b.DslSpec.ArmStmtP -> D17b.DP.Tr2.ArmStmtP, D17b.DP.Zd.ZdStmtDP ->       's
   D17b.DP.Tr2.Sp.ZdStmtDP, PA_fr_lib / PA_lib / PA_minv / PA_supd / PA_supdS / A_closeXP -> their D17b.DP.Tr2.Sp twins, PA_sites
   dropped; the two destructs of pactx_ok take the 7th conjunct (           C1); the four lupX stack-case bullets unfold
   P_V_OFF before lia (the r2 lupX names the V window by P_V_OFF; 11-15: literals), as in A_closeXP's port.
   Every statement is the 11-15 one over the r2 vocabulary; every proof is the 11-15 one. *)
(*         (Part D,           ): the {02,13,14} PLAIN twin of                   (md5         ), by mmap-port's
                     (                             U -> P names, HookU.hook_X -> ZdStmtDP.hook_XP, A_closeX -> A_closeXP,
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_lib. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_minv. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_supd. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_supdS. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import A_closeXP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_A_closeXSP () := KReplay.lz_vm "##T$I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Stdio9stdout_st00C:!sqVD17b2DP:!st$Files;!sy&fileI47Corelib4Init5Logic2ex00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3!ts29Datatypes4list00!u;83and00C!wDV3Lib4Step8rw_cells!w?_5DPImg5psegs!vO>Z!v&I1!xrj:file!uS%!v|=bool!v|/!u'6!w#X!{E0o_activeC56Stdlib6ZArith6BinInt1Z3add!vW@1!tR\6Prelim7zlength!uBb6so_buf!slb8so_first!vxflbf_nl!~B:q00!w:<4landC!~`@;bv_unsigne!we-!}W82I!}<Z5Cells4cell00K!skf5!tx<3nat!}9/!sE71!u^B1C!sF+5Lists7ListDef6!x?$nC!se;6!z>h8to_bytes!xE<2leK!~LA!ux3!#8_+1K!#6d;1C<!#4C\3Tr22Sp7PA_supd?!#6r&!sM%'!uB>t!sB<6of_natC!yH`:!tU%size!#9<_>!uH+bound!#5><powC>!vgd:A_closeXSP;CloseHookXS<TransportsXS8pl_imgXSC4!t[&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!yz:q01!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#3[?!#7'<>pow_pos_nonneg!#7m74True!sj>:pow!sf9!tU,:comparison!sp>7!sL%eI!ui5:ZM!ut,!s\$!zy$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#A;<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#;_<!v>%!t8J5!t8E3!t8<6option02!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#;]A1!sxA=!sx0C!{><4find!xuF3!sJF7!sJF6!#D%8or!#MJ95False00!#6`73not!#KD^=RMalloc_iface=r!s3%static!#?#e8ZdStmtDP7hook_XP".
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

    Lemma xl_heapXS : forall a, XL a -> a < ATOP /\ (a < AddrP.img_lo \/ AddrP.img_hi <= a).
    Proof.
      intros a Ha. destruct (XLH a Ha) as [(b & Hb & Hr)|[(b & Hb & Hr)|(b & Hb & Hr)]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LBL_XS b Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_XS b (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_XS b (In_scr_tail _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    Qed.

    Lemma blk_not_hookXS : forall b a, In b L -> blk_addr b <= a < blk_addr b + blk_size b -> ~ ZdStmtDP.hook_XP a.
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

    Lemma pl_imgXS : forall a, AddrP.img_lo <= a < AddrP.img_hi -> AddrP.seg2_lo <= a -> ~ ralloc_static a -> ~ ZdStmtDP.hook_XP a ->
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
        apply pl_imgXS; unfold ralloc_static, ZdStmtDP.hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
        apply pl_imgXS; unfold ralloc_static, ZdStmtDP.hook_XP, PAEF_BLOCK, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
    Qed.

    Lemma prelro_cells0_LXS : prelro_cells0 m -> prelro_cells0 m'.
    Proof.
      intros UR a Ha. unfold PRELRO_LO, PRELRO_HI in *.
      destruct (pl_imgXS a ltac:(Lia.lia) ltac:(Lia.lia) ltac:(unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia)
                  ltac:(unfold ZdStmtDP.hook_XP, PAEF_BLOCK; Lia.lia)) as [E _].
      unfold wa in E. unfold wz in UR |- *. rewrite E. apply UR. exact Ha.
    Qed.

    Lemma bytes_at_LBXS : forall b A bs, In b LB -> blk_addr b <= A -> A + Z.of_nat (length bs) <= blk_addr b + blk_size b ->
      bytes_at psegs m A bs -> bytes_at psegs m' A bs.
    Proof.
      intros b A bs Hb LOb HIb BA. eapply (bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLBXS b); [exact Hb| Lia.lia].
    Qed.

    Lemma stdout_file_LXS : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      ltac2:(KReplay.run1z (kr_t_A_closeXSP ()) [] "#%k'p%1p%2p%3p'2g0000g001;S10p,1mf0O2g002NS11g002hS12g003KS13g003iS14Q!s%1g004NS15O1O1S16O1S17O1S18!s7%9O1S1:O1S1;Q1;Q11Q!s/'g0053S1<Q12Q13Q17!sW%=O1S1>Q1>!sR$>Q1>g005SS1?g005nS1@g0074S1Ap,1mg008<S1B!t]/8ZS1CQ!s%3!u$+!s5/CQ!u/'DO1S1EO1S1FO1!s$=S1Gg009?S1Hf3g00:QS1Ig00;1S1Jg00;OS1Kf5O1g00<XS1LQ!tj-!tG'C!s51!s/2CQ1D!t;'MO1S1N!t]?O!t/14Q19!sC,PO1S1QO2S1Rg00=5S1Sn010!s#$20100Q1IQ1JQ!u%%Q1LQ1Og00=SS1TQ!uF$>[S1Uf5O1O2S1VO2Q!sh00!sh4O!sG:g00?aS1W!sL%B!ue1!v754!x#1!s+%5!uM'X!s,%YO!v6>Z!t41!t'>!sm@[!uC3OQ1Q!t%$5O1f2!uS+@iS1\!uS+XO1S1]!s1$C!s%~!zz'^!u8=!s$ES1_!uZ01f1O;O4Q!|~$B2S1`!uX%BLS1ag00BjS1bQ1:f3O2!{C4!~]$c!t%,d!yH$O3S1eQ1?Q1@Q!}m%!y~%CTS1fg00D4S1gg00E9S1hg00F>S1iQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00F]O1!s$~!s$~!s$~!s$~!s$~!s$&S1j!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1k!#nQ%G<S1lQ1gO1O3S1mO4S1nQ1?Q1`!#m8$G\S1oQ1=g00H;S1pQ1JQ!#i0&f0O3g00H[S1q!s;'1O3!#ci$IcS1rQ1VQ1QO2!su$IQ!#l1'J?S1sO3!s=$<Q1JO1Q1Uf6O1Q1l!s5$O3pB1000O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3Q10p,2m'f2O2f0!#pE1Q!#p'0!#e,1GQ1Hf3!#k[+7O1Q1RQ!#lf<7!#lf&Q1T!vR&7!#l\$t!#l\?7!#l\>Q1W!sG%ZQ!#j`HQ1\!sW%]Q!#h];Q!#gj%!xe,Q!x`$Q!x[+7!x['Q!xV%7!xV+Q1rQ1t!xQ2!t?$!xL58!xL?!x@'!x8'!x0'!whR4!vg,8!whC8!wh58!wh%u!wh@8!whC8!whS8!whD`!sP$aQ!#m8$4O2Q!#lq'!x&B8!x&28!x&1u!x&28!x&99!x&U!|{+6!|{/!x0D6!w/,:!x0C:!x05:!x0%v!x0@:!x0C:!x0S:!x0R6!x0N:!x02:!x01v!x02:!x09;!x0O!wqI7!vp,;!wqC;!wq5;!wq%w!wq@;!wqC;!wqH!#7`'\!sW%!wqN7!wqN;!wq2;!wq1w!wq2;!wq9<!wqM!|s+:!|s%!wwA9!vv,=!wwC=!ww5=!ww%x!ww@=!wwC=!wwH5!ww,=!wwR9!wwN=!ww2=!ww1x!ww2=!ww9>!wwG!w`@:!v_,>!w`C>!w`5>!w`%y!w`@>!w`C>!w`H!#7G'\!sW%!w`62!w`::!w`N>!w`2>!w`1y!w`2>!w`9?!w`E!|Q+>!|Q+!wf5<!ve,@!wfC@!wf5@!wf%z!wf@@!wfC@!wfH8!wf,@!wf:4!wf:<!wfN@!wf2@!wf1z!wf2@!wf9A!wf?!wO7=!vN,A!wOCA!wO5A!wO%{!wO@A!wOCA!wOH!#6l'\!sW%!wO65!wO:=!wO4!$1W,Q1fQ1gQ1hQ1kf1O2Q!#N~'!sr,!wu4!uo$f1!wu+A!wu1{!wu2A!wu9B!wu=!|U+B!|U%!w~2?!v},C!w~CC!w~5CO1!t3%!w{<C!w{CC!w{H;!w{,C!w{:7!w{:@!w{L4!w{JD!w{$4!w{+D!w{1T!sM/!x/2D!x/9E!x/?!uH4A!uHL5!uHJE!uH$5!uH+E!uH9E!uH6E!uH9F!uH;!zO+F!zO%!uQ1C!uQL8!uQJH!uQ$8!uQ+H!uQ9H!uQ6H!uQ9I!uQ=!t~>9!t~JI!t~$9!t~+I!t~9I!t~6I!t~9J!t~9!wO+J!~x3!u/1;!u/JL!u/$<!u/+L!u/9L!u/6L!u/9M!u/;!tP:M!tP$=!tP+M!tP9M!tP6M!tP9N!tP7!vW+N!{$+!tY4O!tY$?!tY+O!tY9P!tY6P!tY9Q!tY9!sv1Q!sv6Q!sv9R!sv5!uO+R!uO%!t#-S!t#6T!t#9U!t#5g00J_S1|Q!$R33!#HI&!#HR42m'!#`m4YO!#:BA!sG$!#:B0YO1O2S1}O!#:E>!s^$!#:E>!sG$!#VyN!sW$!#`mE!ud-OQ!#fg$~!{H<!uB$!#Cd,Y!ym1}!wh2Y!wh9ZO!#[|S!s-&3fQQ!x50!x+ET!w',X!x+CX!x+5X!x+$!#Ng$!x+<X!x+CX!x+SXO!#R;PTO!#:V2!x3=X!x32X!x3020!x32X!x39Y!x3UfM!x'$!wzES!vy,W!wz9S21!sJ2!w}1W!w}%!#DJ6S23!sa2!x$5S2!#gX'W!sJ%!x'5S25!x-2O!x-,W!x-9S26!x1<S!x1NW!x12W!x11!#6$2W!x19X!x1MfI!x%-!wx6R!vq,V!|tCV!wu5V!wu%7!|t@V!|tCV!|tHN!wl,V!|t:JO;S28!wl8R!wlNV!wl2V!wl17!wl2V!wl9W!wlEfEg00K9S29!w`5Q!v_,U!w`CU!w`5U!w`%:!w`@U!w`CU!w`HM!w`,U!w`:IO;S2!|N9Q!w`/S2<!zf3!#E+0EO!#E+,S2=O4S2>!x8<!u|$fE!x8+U!x8%S2?!x;':!x;$S2@!x>,U!x>9V!x>5S2AO2S2BO2S2CO2S2DO2g00KTS2Ep,1m!x>+2;fA!ta$!#<^$Gf0O2S2Fg00LoS2Gf0!x,$Gg00MKS2Hg00MkS2IQ2!#r=$!yI$g00O4!#T40SQ21Q23Q24Q!#5'526fKO;S2JfCO5!tI'SQ1GO2S2K!s4$L!tk$HQ2IQ2J!t9%g00P@!$bO&!$d#$2!$j|$9O1S2MO2S2N!t^&P]S2Of2g00RMS2PQ1?Q!t#21jO1S2!w$$RQ2NO2S2SO2!sO31!$l&4!$eB,S2TO1S2UO2S2V!sk$O2S2Wg00S4S2XQ2KQ2S!sv1Jf0i241x!|u$4Q2UO1S2YO2S2Z!sg$g00S]S2[!sb$Kg00TCS2\p-0Q2K!~9$!s1%Q2KO3eO3g00T]S2]!x1$J!t6$Jf0!t'&!s4$!$f:$UBS2^Q1rf1f0O2O1i251y!sM$5!tX'RQ2Zg00U`S2_!su'!s%/L!t%0!s19L!sS&2\!tE%VF!tP+ViQ1L!tM&4O2i261m!s]$6i271n!s1$7S2`!vD$G!sh%!y$$Q2QQ2Yg00WMS2ag00X2S2b!tg,2H!x=$!t_82b!so&2Hf0O!#>u&4S2cQ1jQ2U!sD'UO2O<OBS2dQ2N!s%$!s>%N!#6L%J!s=%O3eO<O6f0O4S2eQ2WQ!yq%!|H%3O2S2fQ2Gf3Q2RO2S2g!yg&!s;'V!y7%hQ2X!s;$g!sA,ZO2Q2[!s6$fQ!x_&f!x_,fQ2f!x_$Q!xZ+2G!u`0G!s='^Q2G!xU'!xP/S2if3f3!uQ%f3O2!xa%Q2d!uJ$2O4S2jQ2hg00XQQ2LQ!|`%k!t%$SQ2LO2S2l!}a&2MO2!s?'NO2!#3{&m!s/'n!sN'!s\$og00Y9S2pg00YU!t&%f1O3pB0000i282Ha!ts$8S2qQ2oQ2p!sf'!t'+pB1!sF$rf1Q2\g00Z9g00Z_!t4'O2Q2leO1S2sQ2m!v'$lg00[@S2tO1Q1<Q2tO1g00[lQ1Jf1O2S2ug00\JS2vQ1J!sB$\hS2wg00]LS2x!s;'^7S2yg00^VS2zQ2zg00_6S2{g00_VS2|Q!sQ&Q2yQ!sG$Q!sB$`:S2}!sB;^S2~!{~%aIS30!{R'S31g00alS32g00bS!s>$5O2S33O4g00c6S34O7S35Q!t&9Q!s}$Q33g00cVS36g00d=S37!s<$1Q!t9%!{V$3O4Q!ss%8O7S39g00d`S3:Q2zO1Q!uM9!tDB!u>%!$z+1!s%%P!#64+O1O1S3;O2Q32Q3!tU'!uGCQ36!t/@!s%5CQ1M!tD1!tR3<O2!tL&O7S3=O8g00eB!tU,{O2S3>g00edf0f2!|I$Ig00fVS3?!#BG&g00g6f0f2O2Q3?O3dg00g!#4N$Sf1O3O4S3@i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!}v%<!sr$?Q2FQ2Gf0Q2VO2S3AO2S3B!#4+%3;f1!}G$f1Q!uL$2S3C!|F-<f0f8f4O2i2=7__arith!t8$=i2>6__sat8!s6$>i2?!s6%7!s6$?!s<'@3Ha0!s3$@i2A2B!s2%A!tN,!}7$Gf2!tN&eQ!#5w%jQ2hQ2kQ2nQ2qQ2rQ!}V$p-!x9%lQ!}T/Q2uQ!}C&Q2w!x}9!zV935g00hAS3D!sE7f3O6S3EO7Q!{E+!{-[!y}84Q1E!z$?O1S3F!{V2S3GO8Q3>Q3@!y'%!xw%!xn%!xf%i2B4__p!xt%B!vQ'?Q2F!#qD$rQ3!s0$S3H!xZ/!s+$Bf0Q2Gf8!yD$!xj$3!x_%!x?%!xK/!xD%!x>'!s{$!x/H!s%+!x8Y39!wT'g00heS3I!#6'9iIS3J!x{O!xKS!%+L'C!s2'!s;+!%0H%S3K!s/'L!xG3M!#4w2!z#%!u$}!tw/C!u-4!sJ+cO!zB4!%2f3S3OO2S3P!u72!|S94O6S3Q!uR~!w?/4Q!w05RO2S3S!tzH5O6S3TO7!#36;!s]96O6S3U!#:%G7!ycO!s%+!%8i@3VO2!sz-7O1S3WO2S3X!#=D,YO7!s$&6!#3GB!#3?$i2C4__p!#Fz$Ci2D4__p3!s4$Di2E4__p4!s4$E!~333Bg00imS3Z!#86&Mf1O2!#;1$!s:+O!s:$3!s:0R!s:$4O2Q1?f5!#:7$1LQ3VQ3W!#:=$[!#Vo&g00jGS3\!#4q'!#4w1!s+$C!s+$D!s+$E!#l8$3Vf8!#9j$8!t%$R!t%$S3]!s;/!%:{$6O1S3^O2S3_!sC-!#8/5!|f-!~P'!wi3`!s^,2T!s;'aO2S3b!#6g%6!#6gFg00jdS3cg00k=S3df2O1O1!#6sJ!#<&pEQ38!#;b,!#7/8!~Tp!|K>!~]+!#4[5eO2S3fQ3XO3!~d2Q!~I=!#6ZXC!ta6!s2&8O1!s$?S3gO2S3h!tp2T!}iO!}a%!}Y%!xc1?f1Q3A!|z/1LQ3e!{b&i!}A+!}>&g!}>'O2Q!|qI!#>v&1LQ3gQ!|D%j!|a/e!vM$EO1S3kO2S3l!#?q$1Gf8!{g&5!{gGQ!{b$lUS3m!{b&O5i2F1B!sE$F!#Ou$i2G1!#P$$GO6Q29Q2<Q2Df=!s1$>Q2CQ!#]e/OQ2=f9!vF%!tb$Of0O2S3nQ!#]`'O!#\C%!#`H-F!#`H-!x3$!$%3$2Of1!#U8,O!#BJ$o!#4|'!ss%1kO1S3pO2S3qO2S3r!wD%!sN+R!#5F$sQ2XQ3oQ3rQ!si1!#W`-QO1S3tO2S3u!#Uf$3o!sT$\p-0Q3o!#Uf'!s=$!#UfB2if1f1!#UF%1O2Q3qQ3uQ!#Z|^2`!u$$O!#Z=&OO2Q3pQ3tQ2aQ!#Z3KcQ1kQ1Q!sk'Q!#Ys$!#YP'3vQ3sQ!#58n!~aGOO2S3w!#Hq1x!#>IMw!sp'Q!#Sc,!#6U-=!~ZC!sd$?Q!zm+!yP$Q!#O/33f1O2!|q-@Q3CeQ!vT$!#8isxQ3EO7S3y!u=,G!#4qI!#Ku'3n!|G%zQ!#Kn<3!ud$S3{!uT$3!uT1H!uT,!#K=ey!#;/p3Q!#D]R3`!#Cl'3a!yB2!tIQT!tINP!tA'^O2S3|!tD^!#GFNSQ!#F:,!#H]S7O6Q!#FnT!#<'/B012Ei2H4__p!#d7$H!y]63z!#<>$f3!#Y:%bO!#Fb'f4!s:&_!s:-!#FQ%3]!s:$1?f6Q!#FP+Q!#FKN!s+$H!#FQ'3!#U/%R!s0+O!s0+M!#H3$!|2%7!|21cQ3df1O1O1!|;3!|5~!|5{f!zj'k!|,1!{nghQ!{c0!#Bre!yS4l!y''!yP'j!y-P!xz&g!xf+i!xf/5!xf4m!xf&O!{F%8!s+$!#Af&?Q2Bf5!s1$@Q2Af1f0O4!s$3i2I2F6!s^$Ii2J2F!sp%J!#m]$n20!#{y&12!s/&i2K1H!sK$Ki2L2F!#PO$L!sW=!sR'M2F!#Q1$M!sR'11!sR;N2F!#Qk$N!s~+!sR<O2F!#^f$O!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2P2so!s2$Po").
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stackXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); try unfold P_V_OFF; Lia.lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLBXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_imgXS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [Lia.lia| Lia.lia| |].
      + intros R. apply NU. right. left. exact R.
      + intros HX. apply NU. left. unfold ZdStmtDP.hook_XP, PAEF_BLOCK in HX. Lia.lia.
  Qed.
End CloseHookXS.

