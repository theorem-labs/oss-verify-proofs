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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_A_closeXSP () := KReplay.lz_vm "##S|I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Stdio9stdout_st00C:!sqVD17b2DU:!st$Files;!sy&fileI47Corelib4Init5Logic2ex00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3!ts29Datatypes4list00!u;83and00C!wDV3Lib4Step8rw_cells!w?_5DUImg5psegs!vO>Z!v&I1!xrj:file!uS%!v|=bool!v|/!u'6!w#X!{E0o_activeC56Stdlib6ZArith6BinInt1Z3add!vW@1!tR\6Prelim7zlength!uBb6so_buf!slb8so_first!vxflbf_nl!~B:q00!w:<4landC!~`@;bv_unsigne!we-!}W82I!}<Z5Cells4cell00K!skf5!tx<3nat!}9/!sE71!u^B1C!sF+5Lists7ListDef6!x?$nC!se;6!z>h8to_bytes!xE<2leK!~LA!ux3!#8_+1K!#6d;1C<!#4C\3Tr22Sp7PA_supd?!#6r&!sM%'!uB>t!sB<6of_natC!yH`:!tU%size!#9<_>!uH+bound!#5><powC>!vgd:A_closeXSP;CloseHookXS<TransportsXS8pl_imgXSC4!t[&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!yz:q01!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#3[?!#7'<>pow_pos_nonneg!#7m74True!sj>:pow!sf9!tU,:comparison!sp>7!sL%eI!ui5:ZM!ut,!s\$!zy$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#A;<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#;_<!v>%!t8J5!t8E3!t8<6option02!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#;]A1!sxA=!sx0C!{><4find!xuF3!sJF7!sJF6!#D%8or!#MJ95False00!#6`73not!#KD^=RMalloc_iface=r!s3%static!#?#e5HookU6hook_X".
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
      ltac2:(KReplay.run1z (kr_t_A_closeXSP ()) [] "#%kDp%1p%2p%3p'2g0000g001;S10p,1mf0O2g002NS11g002hS12g003KS13g003iS14Q!s%1g004NS15O1O1S16O1S17O1!s4%8O1S19O1S1:Q1:Q11Q!s/'g0053S1;Q12Q13Q!sY%S1<O1S1=Q1=!sR$=Q1=g005SS1>g005nS1?g0074S1@p,1mg008<S1A!t`58ZS1BQ1B!s:'B!s+'B!s51!u+&CO1S1DO1S1E!u1%!s$9S1Fg009?S1Gf3g00:QS1Hg00;1S1Ig00;OS1Jf5O1g00<XS1KQ!tj3!t_/B!s>1!s%%D!t6%L!tUAM!t#48!sC,NO1S1OO2S1Pg00=5S1Qn010!s#$20100Q1HQ1IQ!ty%Q1KQ1Mg00=SS1RQ!u>$>[S1Sf5O1O2S1TO2Q!sh00!sh4M!sG:g00?aS1U!sL%!v%;!s22!v+/4!wh+VO1S1W!v2=!sL%X!t41B!sq1B!s84!swDY!uM3MQ1O!t3$5O1f2!u]+@iS1Z!u]/V!sf%[!s6$B!s%~!v?'\!uAA!s$AS1]!u_01f1O;O4Q!},$B2S1^!u]%BLS1_g00BjS1`Q19f3O2!w94!~a$a!t%,b!yW$O3S1cQ1>Q1?Q!}t%!z5%CTS1dg00D4S1eg00E9S1fg00F>S1gQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00F]O1!s$~!s$~!s$~!s$~!s$~!s$&S1h!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1i!#nU%G<S1jQ1eO1O3S1kO4S1lQ1>Q1^!#m?$G\S1mQ1<g00H;S1nQ1IQ!#i?&f0O3g00H[S1o!s;'1O3!#ci$IcS1pQ1TQ1OO2!su$HQ!#l8'J?S1qO3!s=$;Q1IO1Q1Sf6O1Q1j!s5$O3pB1000O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3Q10p,2m'f2O2f0!#pL1Q!#p20!#e,1FQ1Gf3!#kj+7O1Q1PQ!#lu<7!#lu&Q1R!vR&7!#lk$r!#lk?7!#lk>Q1U!sG%XQ!#jeHQ1Z!sW%[Q!#h];Q!#gj%!xe,Q!x`$Q!x[+7!x['Q!xV%7!xV+Q1pQ1r!xQ2!t?$!xL58!xL?!x@'!x8'!x0'!whR4!vg,8!whC8!wh58!wh%s!wh@8!whC8!whS8!whD^!sP$_Q!#m8$4O2Q!#lq'!x&B8!x&28!x&1s!x&28!x&99!x&U!|{+6!|{/!x0D6!w/,:!x0C:!x05:!x0%t!x0@:!x0C:!x0S:!x0R6!x0N:!x02:!x01t!x02:!x09;!x0O!wqI7!vp,;!wqC;!wq5;!wq%u!wq@;!wqC;!wqH!#7`'Z!sW%!wqN7!wqN;!wq2;!wq1u!wq2;!wq9<!wqM!|s+:!|s%!wwA9!vv,=!wwC=!ww5=!ww%v!ww@=!wwC=!wwH5!ww,=!wwR9!wwN=!ww2=!ww1v!ww2=!ww9>!wwG!w`@:!v_,>!w`C>!w`5>!w`%w!w`@>!w`C>!w`H!#7G'Z!sW%!w`62!w`::!w`N>!w`2>!w`1w!w`2>!w`9?!w`E!|Q+>!|Q+!wf5<!ve,@!wfC@!wf5@!wf%x!wf@@!wfC@!wfH8!wf,@!wf:4!wf:<!wfN@!wf2@!wf1x!wf2@!wf9A!wf?!wO7=!vN,A!wOCA!wO5A!wO%y!wO@A!wOCA!wOH!#6l'Z!sW%!wO65!wO:=!wO4!$1W,Q1dQ1eQ1fQ1if1O2Q!#N~'!sr,!wu4!uo$f1!wu+A!wu1y!wu2A!wu9B!wu=!|U+B!|U%!w~2?!v},C!w~CC!w~5CO1!t3%!w{<C!w{CC!w{H;!w{,C!w{:7!w{:@!w{L4!w{JD!w{$4!w{+D!w{1R!sM/!x/2D!x/9E!x/?!uH4A!uHL5!uHJE!uH$5!uH+E!uH9E!uH6E!uH9F!uH;!zO+F!zO%!uQ1C!uQL8!uQJH!uQ$8!uQ+H!uQ9H!uQ6H!uQ9I!uQ=!t~>9!t~JI!t~$9!t~+I!t~9I!t~6I!t~9J!t~9!wO+J!~x3!u/1;!u/JL!u/$<!u/+L!u/9L!u/6L!u/9M!u/;!tP:M!tP$=!tP+M!tP9M!tP6M!tP9N!tP7!vW+N!{$+!tY4O!tY$?!tY+O!tY9P!tY6P!tY9Q!tY9!sv1Q!sv6Q!sv9R!sv5!uO+R!uO%!t#-S!t#6T!t#9U!t#5g00J_S1zQ!$R:3!#HI&!#HR42m'!#`m4YO!#:BA!sG$!#:B0YO1O2S1{O!#:E>!s^$!#:E>!sG$!#VyN!sW$!#`mE!ud-MQ!#fg$|!{H<!uB$!#Cd,Y!ym1{!wh2Y!wh9ZO!#[|S!s-&3fQQ!x50!x+ET!w',X!x+CX!x+5X!x+%}!x+@X!x+CX!x+SXO!#R;PTO!#:V2!x3=X!x32X!x31}!x32X!x39Y!x3UfM!x'$!wzES!vy,W!wz9S1~!sJ2!w}1W!w}$!#Sf$!w\2S21!sa2!x$5S2!wR+U!sJ%!x'5S23!x-2O!x-,W!x-9S24!x1<S!x1NW!x12W!x1020!x12W!x19X!x1MfI!x%-!wx6R!vq,V!|tCV!wu5V!wu%5!|t@V!|tCV!|tHN!wl,V!|t:JO;S26!wl8R!wlNV!wl2V!wl15!wl2V!wl9W!wlEfEg00K9S27!w`5Q!v_,U!w`CU!w`5U!w`%8!w`@U!w`CU!w`HM!w`,U!w`:IO;S29!w`8Q!w`/S2:!zf3!#E+0EO!#E+,S2;O4S2<!x8<!u|$fE!x8+U!x8%S2=!x;'8!x;$S2>!x>,U!x>9V!x>5S2?O2S2@O2S2AO2S2BO2g00KTS2Cp,1m!x>+29fA!ta$!#7Q$Ff0O2S2Dg00LoS2Ef0!x,$Fg00MKS2!s-$kS2GQ26!u#$!yI$g00O4!#T40SQ1~Q21Q22Q!#5'524fKO;S2HfCO5!tI'QQ1FO2S2I!s4$K!tk$FQ2GQ2!#LO$2g00P@!$bO&!$d#$2J!s6$8O1S2KO2S2L!t^&P]S2Mf2g00RMS2NQ1>Q!t#21hO1S2!w$$PQ2LO2S2!x^$!sO11!$ce14Q1\O1S2R!ta$!tQ$SO1S2TO2S2U!sn$O2S2Vg00S4S2WQ2IQ2Q!sy1If0i241x!|x$4Q2TO1S2XO2S2Y!sg$g00S]S2Z!sb$Ig00TCS2[p-0Q2I!~<$!s1%Q2IO3eO3g00T]S2\!x4$!t6%If0!t'&!s4$!$f=$UBS2]Q1pf1f0O2O1i251y!sM$5!tX'PQ2Yg00U`S2^!su'!s%/K!t%0!s19K!sS&2[!tE%VF!tP+ViQ1K!tM&4O2i261m!s]$6i271n!s1$7S2_!vD$F!sh%!y'$Q2OQ2Xg00WMS2`g00X2S2a!tg,2!x@%!t_82a!so&2Ff0O!#>x&4S2bQ1hQ2T!sD'TO2O<OBS2cQ2L!s%$!s>%L!#6O%I!s=%O3eO<O6f0O4S2dQ2VQ!yt%!|K%3O2S2eQ2Ef3Q2PO2S2f!yj&!s;'U!y7%gQ2W!s;$f!sA,YO2Q2Z!s6$eQ!x_&e!x_,eQ2e!x_$Q!xZ+2E!u`0E!s=']Q2E!xU'!xP/S2hf3f3!uQ%f3O2!xa%Q2c!uJ$2O4S2iQ2gg00XQQ2JQ!|c%j!t%$QQ2JO2S2k!}d&2KO2!s?'LO2!#3~&l!s/'m!sN'!s\$ng00Y9S2og00YU!t&%f1O3pB0000i282Ha!ts$8S2pQ2nQ2o!sf'!t'+pB1!sF$qf1Q2[g00Z9g00Z_!t4'O2Q2keO1S2rQ2l!v'$jg00[@S2sO1Q1;Q2sO1g00[lQ1If1O2S2tg00\JS2uQ1I!sB$\hS2vg00]LS2w!s;'^7S2xg00^VS2yQ2yg00_6S2zg00_VS2{Q!sQ&Q2xQ!sG$Q!sB$`:S2|!sB;^S2}!{~%aIS2~!{R'S30g00alS31g00bS!s>$5O2S32O4g00c6S33O7S34Q!t&9Q!s}$Q32g00cVS35g00d=S36!s<$0Q!t9%!{V$3O4Q!ss%7O7S38g00d`S39Q2yO1Q!uM9!tDA!u>&!$}'2!s%$N!#62&!#68%3:O2Q31Q32!tU&!uGCQ35!t/@!s%=!#7V+!s$;S3;O!tV'O7S3<O8g00eB!t_,zO2S3=g00edf0f2!|S$Hg00fVS3>!#BT&g00g6f0f2O2Q3>O3dg00gb!u%$Qf1O3O4S3?i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!~$%<!sr$>Q2DQ2Ef0Q2UO2S3@O2S3A!#46%3:f1!}Q$f1Q!uL$2S3B!|P-<f0f8f4O2i2=7__arith!t8$=i2>6__sat8!s6$>i2?!s6%7!s6$?!s<'@3Ha0!s3$@i2A2B!s2%!tN-!}A$Ef2!tN&eQ!#6%%iQ2gQ2jQ2mQ2pQ2qQ!}`$p-0!}c%Q!}^/Q2tQ!}M&Q2v!y/9!z`934g00hAS3C!sE7f3O6S3DO7Q!{O+!{8[!s%8EO1S3!%+x=S3F!{^2S3GO8Q3=Q3!w$%9!xu%!xl%!xd%i2B4__p!xr%B!vO'>Q2D!#qO$pQ3Ff1O2S3H!xX/!s+$Bf0Q2Ef8!yB$!xh$3!x]%!x=%!xI/!xB%!x<'!s{$!x,H!s%+!x6Y38!wR'g00heS3I!#639iIS3J!xyO!xIVB!s+7!s/%!%0g,S3KO1S3!%0y3S3M!#5+2!z&%!u,}!%/r:B!u61a!ty5N!s95OO2S3P!u72!|V94O6S3Q!uR~!u@4!w57RO2S3S!u#H5O6S3TO7!#3>;!s]96O6S3U!#:;F!#<R$!ymK!s/$!#30@VO2!su-7O1S3WO2S3X!#=Q,YO7!s$&6!#3LB!#3D$i2C4__p!#G/$Ci2D4__p3!s4$Di2E4__p4!s4$E!~833Ag00imS3Z!#89&Mf1O2!#;4$!s:+O!s:$3!s:0R!s:$4O2Q1>f5!#::$1KQ3VQ3W!#:@$[!#W#&g00jGS3\!#4v'!#4|1!s+$C!s+$D!s+$E!#lH$3Vf8!#9m$8!t%$R!t%$S3]!s;/!#Q<$6O1S3^O2S3_!sC-!#OR5!z:'3K!wd7`!sY,2S!s;'aO2S3b!#6g%6!#6gFg00jdS3cg00k=S3df2O1O1!#6sJ!#<$pDQ37!#;`,!#7/8!~Oo!|A?!s%'!#4V6eO2S3fQ3XO3!~Z2Q!~?=!#6UX!%>>1!#6X17!tj3!tz5gO2S3h!tu2T!}iO!}a%!}Y%!xh1>f1Q3@!|z/1KQ3e!{b&i!}A+!}>&g!}>'O2Q!|qI!#>{&1KQ3gQ!|D%j!|a/e!vR'C!ud%kO2S3l!#?{$1Ff8!{q&5!{qGQ!{l$lUS3m!{l&O5i2F1B!sE$F!#P/$i2G1!#P:$GO6Q27Q2:Q2Bf=!s1$<Q2AQ!#]z/MQ2;f9!vK%!tb$Mf0O2S3nQ!#]u'M!#\X%!#`]-F!#`]-!x8$!$%H$2Mf1!#UJ,M!#BT$o!#5%'!ss%1iO1S3pO2S3qO2S3r!wI%!sN+P!#5K$sQ2WQ3oQ3rQ!si1!#Wr-OO1S3tO2S3u!#Ux$3o!sT$[p-0Q3o!#Ux'!s=$!#UxB2hf1f1!#UX%1O2Q3qQ3uQ!#[6^2_!u$$M!#ZO&MO2Q3pQ3tQ2`Q!#ZEKbQ1iQ1O!sk'O!#Z,$!#Yb'3vQ3sQ!#5Bn!~kGMO2S3w!#H{1x!#>IL3w!sp'O!#Su,!#6_-<!~_C!sd$>Q!zm+!yP$Q!#O733f1O2!|q-@Q3BeQ!vT$!#8ssxQ3DO7S3y!u=,G!#4vI!#L#'3n!|G%zQ!#Kx<3!ud$S3{!uT$3!uT1H!uT,!#KGey!#;9p3Q!#D]R3`!#Cq'3a!yB2!tIQT!z]NP!tA'^O2S3|!tD^!#GFM3SQ!#F?,!#H]S7O6Q!#FsT!#<0/B012Ei2H4__p!#dI$H!y]63z!#<C$f3!#YB%bO!#Fg'f4!s:&_!s:-!#FV%3]!s:$1>f6Q!#FU+Q!#FPN!s+$H!#FV'3!#U9%R!s0+O!s0+M!#H8$!|2%7!|21cQ3df1O1O1!|;3!|5~!|5z3f!zj'k!|,1!{nghQ!{c0!#Bwe!yS4l!y''!yP'j!y-P!xz&g!xf+i!xf/5!xf4m!xf&O!{F%8!s+$!#Af&=Q2@f5!s1$>Q2?f1f0O4!s$3i2I2F6!s^$Ii2J2F!sp%J!#mo$n20!#|6&12!s/&i2K1H!sK$Ki2L2F!#PT$L!sW=!sR'M2F!#Q6$M!sR'11!sR;N2F!#Qp$N!s~+!sR<O2F!#^p$O!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2P2so!s2$Po").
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

