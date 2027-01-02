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
     loc_band_of_partsU: [C8 w @+1184; CB 48 @+1192]  ->  [C8 w @+P_LOCALS_OFF; CB 48 @+P_LOCALS_OFF+8] -> CB 56 @+P_LOCALS_OFF.
   v3 (         ,       's word                  ): one copy of the P_infO_lib frame lemmas: this file imports       's
   D17b/DP/Tr2/Sp/P_infO_lib (md5         , the same names and statements) as the 11-15 file did, and the 8 local copies
   (cs8192O, cs16384O, rw_cells_presP_keepO, W17, winVP_W17, W17_arm, hn_band_of_parts, pscratch_W17) are gone. W2u is over
         's W17. No statement of this file changes.
   v2 (         , after           's CHANGES C1, ArmStmtP           pactx_ok gains a 7th conjunct pk_cfg (ac_k F) = ac_cfg F):
   the four pactx_ok destruct patterns get a 7th name PKC. No statement changes. v1 was md5          (on ArmStmtP         ). *)
(* Orig/DP/Sp/PA_minvRS.v (11-15): SHARED KIT TEXT (one owner =        ): the O-style repack of MemInvPc after a LIBRARY
   CALL THAT ALLOCATES (compress / compress2 / uncompress / uncompress2) from an arm that also wrote target_run's scratch bands,
   over the exclusion set armXS = armX or the whole frame [SPF, SPF + P_SAVES_OFF) and a client preservation from ANY base sp
   (the arms use SPF + P_SAVES_OFF); r1: plus the window lemmas and tactics of arms 1 and 2. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import StdioFiles. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_infO_lib PA_fr_lib PA_lib PA_minv PA_minvR.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_minvRS () := KReplay.lz_vm "##T-I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec5Stdio9stdout_st00C:!sqVD17b2DP:!st$Files;!sy&fileI47Corelib4Init5Logic2ex00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3!ts29Datatypes4list00!u;83and00C!wDV3Lib4Step8rw_cells!w?_5DPImg5psegs!vO>Z!v&I1!xrj:file!uS%!v|=bool!v|/!u'6!w#X!{E0o_activeC56Stdlib6ZArith6BinInt1Z3add!vW@1!tR\6Prelim7zlength!uBb6so_buf!slb8so_first!vxflbf_nl!~B:q00!w:<4landC!~`@;bv_unsigne!we-!}W82I!}<Z5Cells4cell00K!skf5!tx<3nat!}9/!sE71!u^B1C!sF+5Lists7ListDef6!x?$nC!se;6!z>h8to_bytes!xE<2leK!~LA!ux3!#8_+1K!#6d;1C>!#4C\3Tr22Sp9PA_minvRS6AMinvS;TransportsS?!#7/&!sb%S!uW>t!sB<6of_natC!y]`:!tU%size!#9Q_>!uH+bound!#5S<pow!v|~!v|$7pr_imgSC4!tS&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!z/:q01!sfB5mkrelC!se78iff_refl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#3h?!#78<>pow_pos_nonneg!#7z74True!sj>:pow!sf9!tU,:comparison!sp>7!sL%eI!ui5:ZM!ut,!s\$!zq$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#AH<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#;l<!v>%!t8J5!t8E3!t8<6option02!x9<8B!v;&C!zb@CZ!sT$Checker_sound!#;jA1!sxA=!sx0C!{><4find!xuF3!sJF7!sJF6!#D68or!#MW95False00!#6`73not!#KQ^=RMalloc_iface=r!s3%static!#N+d:PAEF_BLOCK".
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

    Lemma pr_imgS : forall a, AddrP.img_lo <= a < AddrP.img_hi -> AddrP.seg2_lo <= a -> ~ ralloc_static a -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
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
      ltac2:(KReplay.run1z (kr_t_PA_minvRS ()) [] "#%fnp%1p%2p%3p'2g0000g001;S10p,1mf0O2g002NS11g002hS12g003KS13g003iS14Q!s%1g004NS15O1O1S16O1S17O1!s4%8O1S19O1S1:Q1:Q11Q!s/'g0053S1;Q12Q13Q!sY%S1<O1S1=Q1=!sR$=Q1=g005SS1>g005nS1?g0074S1@p,1mg008<S1A!tZ/8ZS1BQ!s%3!t}+!s5/BQ!u+'CO1S1DO1S1E!u1%!s$9S1Fg009?S1Gf3g00:QS1Hg00;1S1Ig00;OS1Jf5O1g00<XS1KQ!tj-!tG'B!s51!s/2BQ1C!t;'LO1S1M!t]?N!t/14Q18!sC,OO1S1PO2S1Qg00=5S1Rn010!s#$20100Q1HQ1IQ!u%%Q1KQ1Ng00=SS1SQ!uF$>[S1Tf5O1O2S1UO2Q!sh00!sh4N!sG:g00?aS1V!sL%A!ue1!v754!x#1!s+%5!uM'W!s,%XO!v6>Y!t41!t'>!sm@Z!uC3NQ1P!t%$5O1f2!uS+@iS1[!uS+WO1S1\!s1$B!s%~!zz']!u8=!s$ES1^!uZ01f1O;O4Q!|~$B2S1_!uX%BLS1`g00BjS1aQ19f3O2!{C4!~Z$b!t%,c!yH$O3S1dQ1>Q1?Q!}m%!y~%CTS1eg00D4S1fg00E9S1gg00F>S1hQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00F!#LD_!s$~!s$~!s$~!s$~!s$KS1i!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1j!#nN%G<S1kQ1fO1O3S1lO4S1mQ1>Q1_!#m8$G\S1nQ1<g00H;S1oQ1IQ!#i0&f0O3g00H[S1p!s;'1O3!#ci$IcS1qQ1UQ1PO2!su$HQ!#l1'J?S1rO3!s=$;Q1IO1Q1Tf6O1Q1k!s5$O3pB1000O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3Q10p,2m'f2O2f0!#pE1Q!#p'0!#e,1FQ1Gf3!#k[+7O1Q1QQ!#lf<7!#lf&Q1S!vR&7!#l\$s!#l\?7!#l\>Q1V!sG%YQ!#j`HQ1[!sW%\Q!#h];Q!#gj%!xe,Q!x`$Q!x[+7!x['Q!xV%7!xV+Q1qQ1s!xQ2!t?$!xL58!xL?!x@'!x8'!x0'!whR4!vg,8!whC8!wh58!wh%t!wh@8!whC8!whS8!whD_!sP$`Q!#m8$4O2Q!#lq'!x&B8!x&28!x&1t!x&28!x&99!x&U!|{+6!|{/!x0D6!w/,:!x0C:!x05:!x0%u!x0@:!x0C:!x0S:!x0R6!x0N:!x02:!x01u!x02:!x09;!x0O!wqI7!vp,;!wqC;!wq5;!wq%v!wq@;!wqC;!wqH!#7`'[!sW%!wqN7!wqN;!wq2;!wq1v!wq2;!wq9<!wqM!|s+:!|s%!wwA9!vv,=!wwC=!ww5=!ww%w!ww@=!wwC=!wwH5!ww,=!wwR9!wwN=!ww2=!ww1w!ww2=!ww9>!wwG!w`@:!v_,>!w`C>!w`5>!w`%x!w`@>!w`C>!w`H!#7G'[!sW%!w`62!w`::!w`N>!w`2>!w`1x!w`2>!w`9?!w`E!|Q+>!|Q+!wf5<!ve,@!wfC@!wf5@!wf%y!wf@@!wfC@!wfH8!wf,@!wf:4!wf:<!wfN@!wf2@!wf1y!wf2@!wf9A!wf?!wO7=!vN,A!wOCA!wO5A!wO%z!wO@A!wOCA!wOH!#6l'[!sW%!wO65!wO:=!wO4!$1W,Q1eQ1fQ1gQ1jf1O2Q!#N~'!sr,!wu4!uo$f1!wu+A!wu1z!wu2A!wu9B!wu=!|U+B!|U%!w~2?!v},C!w~CC!w~5CO1!t3%!w{<C!w{CC!w{H;!w{,C!w{:7!w{:@!w{L4!w{JD!w{$4!w{+D!w{1S!sM/!x/2D!x/9E!x/?!uH4A!uHL5!uHJE!uH$5!uH+E!uH9E!uH6E!uH9F!uH;!zO+F!zO%!uQ1C!uQL8!uQJH!uQ$8!uQ+H!uQ9H!uQ6H!uQ9I!uQ=!t~>9!t~JI!t~$9!t~+I!t~9I!t~6I!t~9J!t~9!wO+J!~x3!u/1;!u/JL!u/$<!u/+L!u/9L!u/6L!u/9M!u/;!tP:M!tP$=!tP+M!tP9M!tP6M!tP9N!tP7!vW+N!{$+!tY4O!tY$?!tY+O!tY9P!tY6P!tY9Q!tY9!sv1Q!sv6Q!sv9R!sv5!uO+R!uO%!t#-S!t#6T!t#9U!t#5g00J_S1{Q!$R33!#HI&!#HR42m'!#`m4YO!#:BA!sG$!#:B0YO1O2S1|O!#:E>!s^$!#:E>!sG$!#VyN!sW$!#`mE!ud-NQ!#fg$}!{H<!uB$!#Cd,Y!ym1|!wh2Y!wh9ZO!#[|S!s-&3fQQ!x50!x+ET!w',X!x+CX!x+5X!x+%~!x+@X!x+CX!x+SXO!#R;PTO!#:V2!x3=X!x32X!x31~!x32X!x39Y!x3UfM!x'$!wzES!vy,W!wz9S20!sJ2!w}1W!w}$!#]J$!w\2S22!sa2!x$5S2!~S+V!sJ%!x'5S24!x-2O!x-,W!x-9S25!x1<S!x1NW!x12W!x1021!x12W!x19X!x1MfI!x%-!wx6R!vq,V!|tCV!wu5V!wu%6!|t@V!|tCV!|tHN!wl,V!|t:JO;S27!wl8R!wlNV!wl2V!wl16!wl2V!wl9W!wlEfEg00K9S28!w`5Q!v_,U!w`CU!w`5U!w`%9!w`@U!w`CU!w`HM!w`,U!w`:IO;S2:!w`8Q!w`/S2;!zf3!#E+0EO!#E+,S2<O4S2=!x8<!u|$fE!x8+U!x8%S2>!x;'9!x;$S2?!x>,U!x>9V!x>5S2@O2S2AO2S2BO2S2CO2g00KTS2DQ1FQ2:fA!tX$!#7H$Ff0O2S2Eg00MDS2Ff0!w|$Fg00M`S2Gg00N@S2HQ2!#w8$!y@$g00OI!#T'0SQ20Q22Q23Q!#4z525fKO;S2IfCO5!tI'RQ1FO2S2J!s4$K!tk$GQ2HQ2!#JF$2g00PU!$bF&!$cv$2!$js$8O1S2LO2S2M!t^&Q2S2Nf2g00RZS2OQ1>Q!t#21iO1S2!vw$QQ2MO2S2!}7$!sO11!$ky4!$?s,S2SO1S2TO2S2U!sk$O2S2Vg00SAS2WQ2JQ2R!sv1If0i241x!|l$4Q2TO1S2XO2S2Y!sg$g00SjS2Z!sb$Jg00TPS2[p-0Q2J!~0$!s1%Q2JO3eO3g00TjS2\!x1$I!t6$If0!t'&!s4$!$f1$UOS2]Q1qf1f0O2O1i251y!sM$5!tX'QQ2Yg00UmS2^!su'!s%/K!t%0!s19K!sS&2[!tE%VS!tP+W6Q1K!tM&4O2i261m!s]$6i271n!s1$7S2_!vD$F!sh%!y$$Q2PQ2Xg00WZS2`g00X?S2a!tg,2G!x=$!t_82a!so&2Gf0O!#>l&4S2bQ1iQ2T!sD'TO2O<OBS2cQ2M!s%$!s>%M!#6C%I!s=%O3eO<O6f0O4S2dQ2VQ!yq%!|H%3O2S2eQ2Ff3Q2QO2S2f!yg&!s;'U!y7%gQ2W!s;$f!sA,YO2Q2Z!s6$eQ!x_&e!x_,eQ2e!x_$Q!xZ+2F!u`0F!s=']Q2F!xU'!xP/S2hf3f3!uQ%f3O2!xa%Q2c!uJ$2O4S2iQ2gg00X^Q2KQ!|`%j!t%$RQ2KO2S2k!}a&2LO2!s?'MO2!#3r&l!s/'m!sN'!s\$ng00YFS2og00Yb!t&%f1O3pB0000i282Ha!ts$8S2pQ2nQ2o!sf'!t'+pB1!sF$qf1Q2[g00ZFg00Zl!t4'O2Q2keO1S2rQ2l!v'$kg00[MS2sO1Q1;Q2sO1g00\9Q1If1O2S2tg00\WS2uQ1I!sB$]5S2vg00]YS2w!s;'^DS2xg00^cS2yQ2yg00_CS2zg00_cS2{Q!sQ&Q2xQ!sG$Q!sB$`GS2|!sB;kS2}!{~%aVS2~!{R'S30g00b9S31g00b`!s>$5O2S32O4g00cCS33O7S34Q!t&9Q!s}$Q32g00ccS35g00dJS36!s<$0Q!t9%!{V$3O4Q!ss%7O7S38g00dmS39Q2yO1Q!uM9!tDA!u>&!$y{1!s%%O!#64+O1O1S3:O2Q31Q32!tU&!uGCQ35!t/@!s%5BQ1L!tD1!tR3;O!tL'O7S3<O8g00eO!tU,zO2S3=g00f1f0f2!|I$Hg00fcS3>!#B>&g00gCf0f2O2Q3>O3dg00g!#=t$Rf1O3O4S3?i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!}v%<!sr$>Q2EQ2Ff0Q2UO2S3@O2S3A!#4+%3:f1!}G$f1Q!uL$2S3B!|F-<f0f8f4O2i2=7__arith!t8$=i2>6__sat8!s6$>i2?!s6%7!s6$?!s<'@3Ha0!s3$@i2A2B!s2%!tN-!}7$Ff2!tN&eQ!#5w%iQ2gQ2jQ2mQ2pQ2qQ!}V$p-0!}Y%Q!}T/Q2tQ!}C&Q2v!x}9!zV934g00hNS3C!sE7f3O6S3DO7Q!{E+!{-[!y}84Q1D!z$?O1S3E!{V2S3FO8Q3=Q3!w&%9!xw%!xn%!xf%i2B4__p!xt%B!vQ'>Q2E!#q;$qQ3!s0$S3G!xZ/!s+$Bf0Q2Ff8!yD$!xj$3!x_%!x?%!xK/!xD%!x>'!s{$!x/H!s%+!x8Y38!wT'g00i2S3H!#6'9iVS3I!x{O!xKS!%+C'B!s2'!s;+!%0?%S3J!s/'K!xG3L!#4w2!z#%!u$}!tw/B!u-4!sJ+bO!zB4!%2]3S3NO2S3O!u72!|S94O6S3P!uR~!w?/4Q!w05QO2S3R!tzH5O6S3SO7!#36;!s]96O6S3T!#:%F!#<@$!ycK!s%+!%8`@3UO2!sz-7O1S3VO2S3W!#=D,XO7!s$&6!#3GB!#3?$i2C4__p!#Fz$Ci2D4__p3!s4$Di2E4__p4!s4$E!~333Ag00j:S3Y!#86&Lf1O2!#;1$!s:+N!s:$3!s:0Q!s:$4O2Q1>f5!#:7$1KQ3UQ3V!#:=$Z!#Vf&g00jTS3[!#4q'!#4w1!s+$C!s+$D!s+$E!#l/$3Uf8!#9j$8!t%$Q!t%$S3\!s;/!%:r$6O1S3]O2S3^!sC-!#8/5!|f-!~P'!wi3_!s^,2S!s;'`O2S3a!#6g%6!#6gFg00k1S3bg00kJS3cf2O1O1!#6sG!#<#pDQ37!#;_,!#7+8!~:X!|1?!~C+!#4A5dO2S3eQ3WO3!~J2P!{[M!{S%!vO->f1Q3@O!#s^'KQ3d!yH&f!{#,!zDB!#<C&!sd%1AQ1DO1S3gO2S3h!#=%$1Ff8!xw&4!xwGQ3b!ta+g00lbS3i!tf&j!#B3+1KQ3iQ!t7%k!|F$1eO5i2F1B!sm$F!#MU$i2G1!#M`$GO4Q28Q2;Q2Cf=!s1$=Q2BQ2DQ1NQ2<f9!v4%!tG$Nf0O2S3lQ!#[7'N!#Yr%!#]n-F!#]n-!ws$!}v$Q2Nf1!#Rg,!~m$S3m!~S+!ss%1jO1S3nO2S3oO2S3p!wQ%!sN+Q!~u%qQ2WQ3mQ3pQ!si1!#U7-PO1S3rO2S3s!#S=$3m!sT$[p-0Q3m!#S='!s=$!#S=B2hf1f1!#Ru%1O2Q3oQ3sQ!#XS^2_!u$$N!#Wl&NO2Q3nQ3rQ2`Q!#WbKbQ1jQ1P!sk'P!#WJ$!#W#'3tQ3!#[#$!~jk!#=@FNO2S3u!#FH1v!#;xL3u!sp'P!#Q:,!#4/-<!~?C!sd$>Q!zm+!yP$Q!#L^33f1O2!}8-@Q3BeQ!vT$!#6CsvQ3DO7S3w!u=,F!#4VI!#IL'3l!|G%xQ!#IE<3!ud$S3y!uT$3!uT1G!uT,!#Hlew!#8aB!#D4P3P!#B4R3_!#AC'3`!yB2!tIQS!z]NO!tA']!tA`!#DrM3RQ!#Cf,!#F1S7O6Q!#DBT!#;e%B012D!s+$Ei2H4__p!#ac$H!yZ63x!#Cf$f3!#Vf%aO!#D6'f4!s:&^!s:-!#C}%3\!s:$1>f6Q!#C|+Q!#CwN!s+$H!#C}'3!#R[%Q!s0+N!s0+L!#=^$!|/%7!|/1bQ3cf1!#BF$!|8-!|/{!{pf3e!zM'g!zM0!#A<Z3x!x//h!wOH!w=&f!vw/4!vw3!#Im%j!#\u,!#@5+!tT$8!s+$!#?}&>Q2Af5!s1$?Q2@f1f0O4!s$3i2I2F6!s^$Ii2J2F!sp%J!#iT$n20!#wg&12!s/&i2K1H!sK$Ki2L2F!#LF$L!sW=!sR'M2F!#M$$M!sR'11!sR;N2F!#Mb$N!s~+!sR<O2F!#Z]$O!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2P2so!s2$Po").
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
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
  Forall (fun iv : Z * Z => lo <= fst iv /\ snd iv <= SP + P_SAVES_OFF) W -> ATOP <= lo -> AddrP.img_hi <= lo ->
  rpres LB (SP + P_SAVES_OFF) (armXS lo SP S) m m'.
Proof.
  intros st LB lo SP S W m m' HP MU WM FW CE CI.
  eapply rpres_of_munch; [exact HP| exact MU| exact WM| | exact CE| exact CI].
  eapply Forall_impl; [| exact FW]. intros [l h] [X1 X2]. right. cbn in *. lia.
Qed.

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
  unfold winArmP, P_LOCALS_OFF, P_SAVES_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_BAND_OFF in *. lia.
Qed.

(** PA_minvR.presP_armR with the arm's own bands (hn, line, locals) in the exclusion set: an arm that writes them and calls a
    library keeps everything [presP F (W2u F)] protects *)
Definition armXW (F : actxP) (S : list (Z * Z)) (a : Z) : Prop :=
  armX (ac_lo F) (ac_sp F) S a \/ (ac_sp F + P_HN_OFF <= a < ac_sp F + P_PRIME_OFF) \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_V_OFF)
  \/ (ac_sp F + P_LOCALS_OFF <= a < ac_sp F + P_SAVES_OFF).

Lemma presP_armXW {rc : runConstT} : forall F st LA LBL m m' S,
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (armXW F S) m m' ->
  scr_ivs LA S -> presP F (W2u F) m m'.
Proof.
  intros F st LA LBL m m' S HP AOK PR SI a Ha HC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
  pose proof (scr_facts_of st (ac_lb F) LA LBL S m HP SI) as SF.
  unfold pclient, W2u, W17, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF, PLIB_W_LO, PLIB_W_HI, P_LOCALS_OFF, P_SAVES_OFF,
    P_HN_OFF, P_PRIME_OFF, P_S_OFF in HC.
  destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply PR; [exact Ha| left; Lia.lia|]. unfold armXW, armX, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros [[X|[X|X]]|[X|[X|X]]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia| Lia.lia| Lia.lia| Lia.lia].
    destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
  - destruct HC as (b & Hb & Hr). assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (Q1 & _ & _ & Q4 & Q5).
    apply PR; [exact Ha| right; right; exists b; split; [exact HbL| exact Hr]|].
    unfold armXW, armX, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros [[X|[X|X]]|[X|[X|X]]]; [Lia.lia| | unfold PAEF_BLOCK in X; Lia.lia| Lia.lia| Lia.lia| Lia.lia].
    destruct X as (iv & Hiv & R). destruct (sf_blk _ _ _ SF iv b Hiv HbL (lb_not_tail st (ac_lb F) LA LBL m b HP Hb)); Lia.lia.
  - apply PR; [exact Ha| right; left; split; [Lia.lia| intros R; apply NU; right; left; exact R]|].
    unfold armXW, armX, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_V_OFF, P_LOCALS_OFF, P_SAVES_OFF.
    intros [[X|[X|X]]|[X|[X|X]]]; [Lia.lia| | apply NU; left; unfold PAEF_BLOCK in X; Lia.lia| Lia.lia| Lia.lia| Lia.lia].
    destruct X as (iv & Hiv & R). destruct (sf_img _ _ _ SF iv Hiv) as (X1 & X2 & X3 & X4). Lia.lia.
Qed.

(** the four pscratch bands at the end: the outgoing-args band rides across a [presP F (W2u F)] (no W2u address is in it);
    the hn, line and locals bands are handed in whole *)
Lemma pscratch_W2u {rc : runConstT} : forall F m m' scr,
  pactx_ok F -> rw_cells psegs m (ac_sp F) [CB 80 scr] -> presP F (W2u F) m m' ->
  (exists hn, rw_cells psegs m' (ac_sp F + P_HN_OFF) [CB 8 hn]) ->
  (exists hl, rw_cells psegs m' (ac_sp F + P_S_OFF) [CB 240 hl]) ->
  (exists loc, rw_cells psegs m' (ac_sp F + P_LOCALS_OFF) [CB 56 loc]) ->
  pscratch F m'.
Proof.
  intros F m m' scr AOK S0 PR SH S1 S2. pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME in *.
  unfold pscratch. split; [| split; [exact SH| split; [exact S1| exact S2]]].
  exists scr. eapply (rw_cells_presP_keepO F (W2u F) m m'); [exact S0| exact PR| lia| cbn; lia|].
  intros a Ha X. unfold W2u, W17, winVP, P_V_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_LOCALS_OFF, P_SAVES_OFF in X. cbn in Ha. lia.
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
