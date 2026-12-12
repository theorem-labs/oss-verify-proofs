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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_minvR PA_supd.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_supdS () := KReplay.lz_vm "##U;I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!uCY!v7'5VmRep>!uP$inj_cellsC:!swU4D17b2DP5DPImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXTI47Corelib4Init5Logic3and!vjY3Lib4Step8rw!v_%K!t/19Datatypes4list02I!t4Z5Cells4cell00K!skf4C45stdpp9bitvector;definitions7Z_to_bv!uF,7Numbers7BinNums1N02!sD=8positive!sKI3!t6>Z!si/!vt81C56Stdlib6ZArith6BinInt1Z3add!vLg2C!#41d9d_sched3!ssj!}p$_n!uUg1!t`W4!t]$Prelim7zlength!}aW6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfg!#3N72ex00I!ziA0I!},@2bv!si4!t''q!t'>3nat00C!sE;6!wd&!sF13Nat3subK!s|@2!sEA1!z>g5!u0<3app!sC,5Lists7ListDef3mapI!#3>>!v/3!vh%8eq_ind_rK!sD73and01!#4bF1C>!#:6\3Tr22Sp8PA_supdS6ASupdS;TransportsS<img!#9K$_LSC4!#58%9micromega;ZifyClasses7rew_iff!#5_;6of_nat!#6#<max!#7&?!#6b=sub!tmB5mkrel!wT87iff_sym!t,34Znat5Nat2Z7inj_iffK!{~;1!tMB6mkapp2!t1+5!t0$8PeanoNa!{n+!tQ>;inj_sub_max!sM>9is_nonneg!vL<2le!sB<8max_spec!~`9or00!s~>tI!u|5:ZM!v/,!sW$!zf$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6O<uni!t\?4ki!~%%!tXK!sQ77EnvRing5PExpr!stF3Op2!#@]-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!vgE3C!#9,_:!#5n$size!zLF6!#J`^:R!#Od$Rep5RLIBC!ssj4RCTX!srj6RERRNO!stj:RSSP_GUARD!sxj8RGOT_SSP!#7i9x01".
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
  Let PVO : P_V_OFF = 520 := eq_refl.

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
    Lemma xl_heapS : forall a, XL a -> a < ATOP /\ (a < AddrP.img_lo \/ AddrP.img_hi <= a).
    Proof.
      intros a Ha. destruct (XLH a Ha) as [(b & Hb & Hr)|[(b & Hb & Hr)|(b & Hb & Hr)]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LBL_S b Hb)) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_S b (In_lib_arena _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (In_LA_S b (In_scr_tail _ _ Hb))) as (R1 & R2 & R3 & R4 & R5). Lia.lia.
    Qed.

    (** image data outside the allocator statics rides through *)
    Lemma pl_imgS : forall a, AddrP.img_lo <= a < AddrP.img_hi -> AddrP.seg2_lo <= a -> ~ ralloc_static a ->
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
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact CELLS|]. cbn [cells_size csize Nat.add]. intros a Ha.
        apply (pl_hdrS (b', A, sz)); [apply SUB; left; reflexivity| cbn; Lia.lia| cbn; Lia.lia].
      - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma img_cells_LS : forall A cs, rw_cells psegs m A cs -> AddrP.seg2_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrP.img_hi ->
      (A + Z.of_nat (cells_size cs) <= RLIBC \/ RCTX + 928 <= A) -> (A + Z.of_nat (cells_size cs) <= RERRNO \/ RERRNO + 4 <= A) ->
      (A + Z.of_nat (cells_size cs) <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) -> (A + Z.of_nat (cells_size cs) <= RGOT_SSP \/ RGOT_SSP + 8 <= A) ->
      rw_cells psegs m' A cs.
    Proof.
      intros A cs RW H1 H2 H3 H4 H5 H6. eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact RW|]. intros a Ha.
      apply pl_imgS; unfold ralloc_static; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *; Lia.lia.
    Qed.

    Lemma allocinj_cells_LS : forall (d d' : DS), allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_cfg d' = d_cfg d ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_PA_supdS ()) [] "#'Mep%1p%2p%3p'2g0000g001<S10g002ES11g003FS12O3S13Q13g004IS14Q11Q12g005ZS15g006bS16g007oS17p,1mf1O7g009:S18g009US19Q15p,1mQ!sP$:[S1:g00;;S1;g00<@g00=ES1<g00=kS1=g00>IS1>Q!s%$g00>nS1?O1O1S1@O1S1AO1S1Bg00?SS1CQ!sB$2O1g00@1S1DQ1;O1O3S1EO4S1FQ18Q!tR+g00@QS1GQ16Q1CQ!sv%HO2S1IQ1:Q!t`$@nS1JQ1<Q1=Q!tT'Q!tC%K!tT%LO1S1Mg00B3S1NQ10!v6%f2O4S1OO2O1!ss%Q!sn&Mg00C@S1P!sQ0!sN%!t}'O3O4!ty0Q!tt,KO1S1QO2S1R!tt+DMS1S!t++ERS1Tg00FZS1Ug00GgS1Vg00I9S1W!tD11O2!tH24g00JBS1Xg00J\S1Yg00K<Q1BO1S1ZO1S1[Q1[Q!x?$K_S1\g00L9S1]g00LXS1^Q1Zf0O2S1_g00M8S1`g00MOS1aQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00MnS1bO1!s$1S1c!s93!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1dQ1^Q1UQ1VQ!%aH-3O4O1S1eO2O2O3!%b\-7!%bI'NMS1fQ1dg00ORS1gQ1Zg00OoS1hg00PKS1iQ1ZQ1!%ai&jQ1eO4f0O3O2!%bE-O2i204restpB0120!tB$2Q1\Q1iQ1OQ!%dy-3O4O3!sA'P!s>0!s604!sN+YQ1iO1!uS04O4!s605O4S1kO3Q!%i@&Q15Q16Q17p,2m'f5O7pB1000!s+/f0Q!%gk1Q!%gS&!%f^'!u105!%fY&!sI2P!sI6!%f|=!%fi%Q!%fd&Q1T!x-'k!%fC6Q1XQ!%f#&!v/$]Q1_Q1`Q!xi;6!xi%l!xi<Q!xd$Q!x_$Q1hQ!xU&jQ1l!xM9!xE1!vPM6O4S1m!vSC6!vS^l!vNf7!vN%n!vNVn!vNC!{P'm!v607!{k:7!{k28O4S1o!{n=8!{n29O4S1p!{n=9!{n;!x>J8!{h:o!{[_p!{[h:!x3%q!x3Vq!x3E!uBHq!u=f;!u=%r!u=Vr!u=A!z,'N!vR0!s60;!zU:;!zU2<!#7B><O4S1s!s90=!sV%!zR9=!zRE!yS>s!ySh>!w<%t!w<Vt!w<C!tYR?!tY%u!tYVu!tY?!xm6>!xm2?!xm:?!xm2@!xm?@!#4A1AO4S1v!xm=A!xm;!vPAvO1S1w!vCVw!vC9!t;-^Q1Zf1O2!wl?B!wl%x!tOVxO4f1!tO3!wd6B!wd2C!wd:C!wd2D!wd?DO4S1y!s90EO4S1z!wg=E!wg;!vL-3!vL6y!}P&!v<QVQ1zO1O4f4!vAFE!vA2F!vA:F!vA2G!vA?G!{#2HO4S1{O3g00PiS1|!tS3IO4S1}!s<$!#8t'2m'!va$!vz$~!s?3!#<Q2f0O2O1S20!#A[>IO4S21!#5@0S22!#<Y1!t-$!#6,=W!sw23O1S24!#6@2S25!#6CUJ!{z$26O2S27O2O3S2!tf1!xkC26!}R5S29!#<z0S2:O2O2i211z!s<$1Q!wZ%21!wJ'!w7D!x-0J!#@b$S2;!sL&20!#@X1!t@%!t;-!yL&23!yW,!tE?!t$+!xG8J!#F|A!xAAf0!#;GZf1!}W3!wkH!s_&!#JECO2i221l!s9$2g00QGS2<!t80CQ!&7q,QbS2=Q2!&6W&!s2%2!&6f-!s;'1@O1S2>!#Rg32?!s95@!}9$!vk3GQ2@Q1HO2S2A!w`4}!vj$2!z}$BO4S2C!se9QO2S2DQ25O4S2E!w70!{]2C!u84!uY7!s2+!uQ5!uN5FQ!{}/S2GO2S2!uG$IO2g00RGS2J!tu$EfDg00T3!#7U/8O2S2K!x~024O2S2LO2S2MO3S2N!#6E$g00TZS2OQ2KO1S2Pg00U:S2Qg00UWS2Rg00V5S2S!u\0!s%,L!u/3TQ2OQ2LO1S2U!z;%S2Vg00VR!tl$i!tu%O1Q2O!tO%O1!s?$]g00W7!#8%%2Of1!sI$!{c$!uQ&f1f0O3g00WT!s1$2O3i231y!vA$3i241x!s1$4Q2KQ!u?$X7S2W!sv$PO2Q2M!tM$iQ2QQ2RQ2S!sl&2i251m!sa$5i261n!s1$6S2XQ2TQ2U!w6$XQ!tt%!u;'i!vY%Y7!ue$!s%%Xg00YWQ1d!s^$!tG%TO2Q2LQ2U!s7'UO2OBO<f4O4S2YQ!v:$Z>S2ZQ27O1S2[g00ZcS2\!tr$O!s<$O2S2]Q2Z!xK&:O2S2^O1S2_Q!sN,^!sN%`g00[?!uW%!tV$O!#7r8L!&>N%!s[$aO2S2bg00[aS2c!&>,$\;!sk$a!#Jv'!vU&!sR$dQ2a!~|%8!tQ$aQ2R!sO,dQ2RO3!#7r$e!w5+!t\?M!t\,O2S2f!w#$Dg00\WS2gO1Q1YQ2gO1g00]CS2h!yN$g00]aS2i!s3'^?S2jg00^cS2k!s;'_NS2lg00_mS2mQ2mg00`MS2ng00`mS2o!x6%aXS2p!tC$!{L8!s%4!#4f-2=!&E^$1S2qO1S2rO1!s$?S2sO2S2tg00b;S2uQ!tG%2@O2S2vO4g00bbS2wO7g00cBQ!uA&Q2nO2S2xg00cdf0f2Q2Wg00dVS2yg00e6S2z!wH%!s6%Vf0f2O2Q2zO3dg00fB!t4$Rf1O3O4S2{i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!xU$s!tu&|f0i2:7__arith!sG$:i2;2z1!s2$;i2<2H!s2%<i2=5cstr0!s5$=i2>4cstr!s4$>i2?3LR!sA%?Q2|e!s&%YQ2VQ2[Q2]Q2_Q2`Q2bQ2eQ!y-'Q!y%/Q!x|&Q!xw&Q2j!vR,lQ!xc$Q2nQ!xY'faS2}!v&$vQ!xb,!&Jg$3S2~Q!wY+!xzP!#8;%q!xS&30!xr@31O2S32O4Q2wO7Q2xQ2{!wO%!wC%!w:,!#:'%!tq'S33Q31O2f!vR%:!w6%!w0%!w#%!vw%!vp'!sg'2OQ1aQ!$m#%2S34!sl$e!sG/g00gDS35Q1E!sL'6!sL'!wW_g00hMS37!w\9!ws>Q!wS;!w80=Q!}I2!wA,S38!s/'9!wG3:O2S3;!wG+!tU@!yE%!y&:!#=m+=Q!t>'!t;3<O2!sf?!sl,?!sf9=!zZ$3>!v,$v!u'&!yN?cQ2\Q33Q3:O2!xR&3<Q3=O2S3?!}{$!yYM!sr%4g00i1S3@!sw'g00j>!sy&A!~v%3B!yC$!sW%6Q!sR$!s:&!~0`!yRl!yI/2=Q!#E#53CO2S3D!y-N3D!t4'HO2S3EO3S3F!woUC!wo,C!sq&G!wo\kJS3H!sw,H!sw&I!wm&J!wm1HO2Q!s:&!wm~!wmN!~+0!}p4KO2S3L!whOL!t/-AO1S3MO2S3NO3S3O!wpUK!vw,KQ!sq%P!wp\lXS3Q!sw,Q!sw&R!wp&S!wp1QO2Q!s:&!wp~!wpW!#O57!s>&!#AGB3TO2S3U!x@OUQ!x,%V!x,UT!w4,T!w4&W!x,\mjS3X!sw,X!sw&Y!x,&Z!x,1XO2Q!s:$O9Q2<Q2CQ2IQ2JQ2AQ2Bf@!#A-}Q2t!vH$!#A/&!#4U$[!#?fE2sQ2AO2S3\!v<J3\e!s&$!uC~!xs&[!xs&]Q2uQ!#B'KA!wj&^!#A~UAQ2OQ1cO1S3_O2S3`!#A|0!sE$35Q2B!{@$2S3a!#Awf!}eX!v4&!#@pH!#?@$!x~+!|VE^!#?@'3?!y6$!|KS`Q!#?0&3A!yw&b!|;-a!#>{%b!v[~!v[E!#>EH!#>+$!v[Q!#>+%3G!v[[!#=t%3I!v[&c!v[1HO2Q!s:&!v[~!v[@!#=8H!#<o$!v[Q!#<o%3P!v[[!#<_%3R!v[&d!v[1QO2Q!s:&!v[~!v[@!#;SH!#;E$!v[Q!#;E%3W!v[[!#;5%3Y!v[&e!v[1XO2Q!s:$!#;&%EQ2HQ2JQ2DQ25f<!#;&~!#;&1!#@9%Q!#MR$f!#;2IDO2S3g!#;2Jge!s&$!#;2~!#;2$f!#;2%h!#;2OD!#;2%i!#;2UDQ!#;&$j!#;&0D!#;&&5!#;&&k!#;&~!#;&@h!#;&Tf!|;Li!#;&/D!|;Uj!#;&/!yo$l!|;-k!#;&%l!v[~!v[E!#;&O!v[P!#;&,!v[Y!#;&,!v[$m!v[1HO2Q!s:&!v[~!v[@!#;&O!v[P!#;&,!v[Y!#;&,!v[$n!v[1QO2Q!s:&!v[~!v[@!#;&O!v[P!#;&,!v[Y!#;&,!v[$o!v[1XO2Q!s:$O9g00o:Q1[Q2Gf8Q2<Q2N!#xi-2F!$%HB4O4f8!$%H13pO4f4Q2JQ2FQ3pf3!#;|~!#;|%!#nC$FO2S3q!#;qI!sS$r!#;qJr!#;m~!#;m&q!u?'T!#>4$s!#;uOF!s^$S3tQ!#kf$u!uRKu!|U~!|U=s!#;DTq!|ULt!#;D/F!|UUt!#;D/!sg$!vD~!vDC!#;,O!vDP!#;,,!vDY!#;,,!vD~!vDH!#:nO!vDP!#:n,!vDY!#:n,!vD~!vDH!#:WO!vDP!#:W,!vDY!#:W,!vD%O9O4!s$'!$9z:2BO!$:a&eQ1{f0O6!$9v/HO4f1O6!$;Z/HO4f2O6!$DA:HO7ei2@2ECpB012@i2A2EN!s2$Ai2B2ES!s2$Bi2C2Q4!s2$Ci2D2LR!s2$D!$0i$n21110!s#$12!s/&i2E1H!sK$E!$52$!sQ'0!sQ-124000!sL%i2F2Q3!s2$F!sR7!s/%!sR'G2Q!$62$G!tQ=!sR'H2Q1!s2$H!s~EI2d'!s2$Ii2J1d!s1$Jo").
Qed.

    Lemma stdout_ptr_cells_LS : stdout_ptr_cells m -> stdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. split.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact U1|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PGOT_STDOUT in Ha.
        apply pl_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact U2|]. cbn [cells_size csize Nat.add]. intros a Ha. unfold PSTDOUT_CONST in Ha.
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
      intros b A bs Hb LOb HIb BA. eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp.PA_supd.bytes_at_agree' m m'); [exact BA|]. intros a Ha. apply (pl_blkLBS b); [exact Hb| Lia.lia].
    Qed.

    Lemma stdout_file_LS : forall so, stdout_file m so -> stdout_file m' so.
    Proof.
      intros so (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact F1|]. intros a Ha. pose proof (rw_cells_bound _ _ _ _ F1) as B. unfold file_cells in Ha, B. cbn in Ha, B.
        apply pl_imgS; unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; Lia.lia.
      - eapply (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp.PA_supd.rw_cells_agree' m m'); [exact F3|]. intros a Ha. cbn in Ha.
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P in *.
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
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    assert (LOSP : ac_lo F <= ac_sp F) by Lia.lia.
    unfold pclient, winVP, plib_w, GLOBALS_TOP, P_V_OFF, PLIB_W_LO, PLIB_W_HI, PRELRO_LO in HC.
    destruct HC as [[H1 H2]|[HC|[HC NU]]].
    - apply (pl_stackS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); unfold P_V_OFF; Lia.lia.
    - destruct HC as (b & Hb & Hr). apply (pl_blkLBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR b a Hb Hr).
    - apply (pl_imgS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m' HP XLH CE LOSP PR); [Lia.lia| Lia.lia|].
      intros R. apply NU. right. left. exact R.
  Qed.
End ASupdS.
