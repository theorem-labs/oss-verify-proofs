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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_supd () := KReplay.lz_vm "##U8I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!uCY!v7'5VmRep>!uP$inj_cellsC:!swU4D17b2DU5DUImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXTI47Corelib4Init5Logic3and!vjY3Lib4Step8rw!v_%K!t/19Datatypes4list02I!t4Z5Cells4cell00K!skf4C45stdpp9bitvector;definitions7Z_to_bv!uF,7Numbers7BinNums1N02!sD=8positive!sKI3!t6>Z!si/!vt81C56Stdlib6ZArith6BinInt1Z3add!vLg2C!#41d9d_sched3!ssj!}p$_n!uUg1!t`W4!t]$Prelim7zlength!}aW6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfg!#3N72ex00I!ziA0I!},@2bv!si4!t''q!t'>3nat00C!sE;6!wd&!sF13Nat3subK!s|@2!sEA1!z>g5!u0<3app!sC,5Lists7ListDef3mapI!#3>>!v/3!vh%8eq_ind_rK!sD73and01!#4bF1C>!#:6\3Tr22Sp7PA_supd5ASupd;TransportsL;img!#9I$_LC4!#55%9micromega;ZifyClasses7rew_iff!#5\;6of_nat!#5|<max!#7#?!#6_=sub!tmB5mkrel!wQ87iff_sym!t,34Znat5Nat2Z7inj_iffK!{{;1!tMB6mkapp2!t1+5!t0$8PeanoNa!{k+!tQ>;inj_sub_max!sM>9is_nonneg!vL<2le!sB<8max_spec!~]9or00!s~>tI!u|5:ZM!v/,!sW$!zc$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6L<uni!t\?4ki!}~%!tXK!sQ77EnvRing5PExpr!stF3Op2!#@Z-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!vgE3C!#9&_:!#5m$size!zLF6!#J]^:R!#Oa$Rep5RLIBC!ssj4RCTX!srj6RERRNO!stj:RSSP_GUARD!sxj8RGOT_SSP!#7i9x01".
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
      ltac2:(KReplay.run1z (kr_t_PA_supd ()) [] "#'M[p%1p%2p%3p'2g0000g001<S10g002ES11g003FS12O3S13Q13g004IS14Q11Q12g005ZS15g006bS16g007oS17p,1mf1O7g009:S18g009US19Q15p,1mQ!sP$:[S1:g00;;S1;g00<@g00=ES1<g00=kS1=g00>IS1>Q!s%$g00>nS1?O1O1S1@O1S1AO1S1Bg00?SS1CQ!sB$2O1g00@1S1DQ1;O1O3S1EO4S1FQ18Q!tR+g00@QS1GQ16Q1CQ!sv%HO2S1IQ1:Q!t`$@nS1JQ1<Q1=Q!tT'Q!tC%K!tT%LO1S1Mg00B3S1NQ10!v6%f2O4S1OO2O1!ss%Q!sn&Mg00C@S1P!sQ0!sN%!t}'O3O4!ty0Q!tt,KO1S1QO2S1R!tt+DMS1S!t++ERS1Tg00FZS1Ug00GgS1Vg00I9S1W!tD11O2!tH24g00JBS1Xg00J\S1Yg00K<Q1BO1S1ZO1S1[Q1[Q!x?$K_S1\g00L9S1]g00LXS1^Q1Zf0O2S1_g00M8S1`g00MOS1aQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00MnS1bO1!s$1S1c!s93!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1dQ1^Q1UQ1VQ!%aH-3O4O1S1eO2O2O3!%b\-7!%bI'NMS1fQ1dg00ORS1gQ1Zg00OoS1hg00PKS1iQ1ZQ1!%ai&jQ1eO4f0O3O2!%bE-O2i204restpB0120!tB$2Q1\Q1iQ1OQ!%dy-3O4O3!sA'P!s>0!s604!sN+YQ1iO1!uS04O4!s605O4S1kO3Q!%i@&Q15Q16Q17p,2m'f5O7pB1000!s+/f0Q!%gk1Q!%gS&!%f^'!u105!%fY&!sI2P!sI6!%f|=!%fi%Q!%fd&Q1T!x-'k!%fC6Q1XQ!%f#&!v/$]Q1_Q1`Q!xi;6!xi%l!xi<Q!xd$Q!x_$Q1hQ!xU&jQ1l!xM9!xE1!vPM6O4S1m!vSC6!vS^l!vNf7!vN%n!vNVn!vNC!{P'm!v607!{k:7!{k28O4S1o!{n=8!{n29O4S1p!{n=9!{n;!x>J8!{h:o!{[_p!{[h:!x3%q!x3Vq!x3E!uBHq!u=f;!u=%r!u=Vr!u=A!z,'N!vR0!s60;!zU:;!zU2<!#7B><O4S1s!s90=!sV%!zR9=!zRE!yS>s!ySh>!w<%t!w<Vt!w<C!tYR?!tY%u!tYVu!tY?!xm6>!xm2?!xm:?!xm2@!xm?@!#4A1AO4S1v!xm=A!xm;!vPAvO1S1w!vCVw!vC9!t;-^Q1Zf1O2!wl?B!wl%x!tOVxO4f1!tO3!wd6B!wd2C!wd:C!wd2D!wd?DO4S1y!s90EO4S1z!wg=E!wg;!vL-3!vL6y!}P&!v<QVQ1zO1O4f4!vAFE!vA2F!vA:F!vA2G!vA?G!{#2HO4S1{O3g00PiS1|!tS3IO4S1}!s<$!#8t'2m'!va$!vz$~!s?3!#<Q2f0O2O1S20!#A[>IO4S21!#5@0S22!#<Y1!t-$!#6,=W!sw23O1S24!#6@2S25!#6CUJ!{z$26O2S27O2O3S2!tf1!xkC26!}R5S29!#<z0S2:O2O2i211z!s<$1Q!wZ%21!wJ'!w7D!x-0J!#@b$S2;!sL&20!#@X1!t@%!t;-!yL&23!yW,!tE?!t$+!xG8J!#F|A!xAAf0!#;GZf1!}W3!wkH!s_&!#JECO2i221l!s9$2g00QGS2<!t80C!&6C,!s%6g00QbS2=Q2=Q1>Q!s/%2=Q1@O1O1S2>!#Rg12?!#Rz32@!}9$!vk3GQ2@Q1HO2S2A!w`4}!vj$2!z}$BO4S2C!se9QO2S2DQ25O4S2E!w70!{]2!u^B!uP->Q!uL3!uI5FQ!{x/S2GO2S2!uB$IO2g00RGS2J!tp$EfDg00T!#7P08O2S2K!xy024O2S2LO2S2MO3S2N!#6@$g00TWS2OQ2KO1S2Pg00U7S2Qg00UTS2Rg00V2S2S!uW:L!u/3TQ2OQ2LO1S2U!z6%S2Vg00VO!tl$i!tu%O1Q2O!tO%O1!s?$]g00W!#8L&2Of1!sI$!{^$!#7j$]f1f0O3g00WQ!s1$2O3i231y!vA$3i241x!s1$4Q2KQ!u?$X4S2W!sv$PO2Q2M!tM$iQ2QQ2RQ2S!sl&2i251m!sa$5i261n!s1$6S2XQ2TQ2U!w6$XN!tt%!u;'i!vY%Y4!ue$!s%%Xg00YTQ1d!s^$!tG%TO2Q2LQ2U!s7'UO2OBO<f4O4S2YQ!v:$Z;S2ZQ27O1S2[g00Z`S2\!tr$O!s<$O2S2]Q2Z!xK&:O2S2^O1S2_Q!sN,^!sN%`g00[<!uW%!tV$O!#7m8L!&>I%!s[$aO2S2bg00[^S2c!&>$$\8!sk$a!#Jq'!vU&!sR$dQ2a!~w%8!tQ$aQ2R!sO,dQ2RO3!#7m$e!w5+!t\?M!t\,O2S2f!w#$Dg00\TS2gO1Q1YQ2gO1g00]@S2h!yN$g00]^S2i!s3'^<S2jg00^`S2k!s;'_KS2lg00_jS2mQ2mg00`JS2ng00`jS2o!x6%aUS2p!tC$!}}C!s%/!#4a'!&Eu$O1S2q!s,%rO!~8:O1S2sO2S2tg00b8S2uQ!tG%2@O2S2vO4g00b_S2wO7g00c?Q!uA&Q2nO2S2xg00caf0f2Q2Wg00dSS2yg00e3S2z!wH%!s6%Sf0f2O2Q2zO3dg00f?!t4$Rf1O3O4S2{i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!xU$s!tu&|f0i2:7__arith!sG$:i2;2z1!s2$;i2<2H!s2%<i2=5cstr0!s5$=i2>4cstr!s4$>i2?3LR!sA%?Q2|e!s&%YQ2VQ2[Q2]Q2_Q2`Q2bQ2eQ!y-'Q!y%/Q!x|&Q!xw&Q2j!vR,lQ!xc$Q2nQ!xY'f^S2}!v&$vQ!xb,!&Jb$3S2~Q!wY+!xzP!y$+!x}/30!xv=!sI'1O2S32O4Q2wO7Q2xQ2{!wY%!wM%!wD,!#:0%!t{'S33Q31O2f!v\%:!w@%!w:%!w1%!w%%!vz'!sg'2OQ1aQ!$m+%2S34!sl$e!sG/g00gAS35Q1E!sL'6!sL'!wa_g00hJS37!wf9!w}>Q!w]>!};,>!#?&/!#<a+q!w938O1S39!wQ5:O2S3;!wQ+!t_@!yY%!t_42=!xx038!t43O1S3<O2!yy<2=Q!yL3S3=!zZ$3>!u{$v!to&!yD?cQ2\Q33Q3:O2!xH&3<Q3=O2S3?!}{$!yOM!sr%4g00hnS3@!sw'g00j;!sy&A!~v%3B!y9$!sW%6Q!sR$!s:&!~0`!yHl2=!w/0!#Dz53CO2S3D!xrN3D!t4'HO2S3EO3S3F!woUC!wo,C!sq&G!wo\kGS3H!sw,H!sw&I!wm&J!wm1HO2Q!s:&!wm~!wmN!#6J/>Q!}a7KO2S3L!wmOL!t4-AO1S3MO2S3NO3S3O!wuUK!v|,KQ!sq%P!wu\lUS3Q!sw,Q!sw&R!wu&S!wu1QO2Q!s:&!wu~!wuW!s+2!x2&!#AB>3TO2S3U!x6OUQ!w{%V!w{UT!w&,T!w&&W!w{\mgS3X!sw,X!sw&Y!w{&Z!w{1XO2Q!s:$O9Q2<Q2CQ2IQ2JQ2AQ2Bf@!#A%}Q2t!vH$!#A&&!#4P$[!#?WE2sQ2AO2S3\!v<J3\e!s&$!uC~!xs&[!xs&]Q2uQ!#AtKA!wj&^!#AoUAQ2OQ1cO1S3_O2S3`!#Am0!sE$35Q2B!{@$2S3a!#Ahf!}[X!v4&!#@WH!#?;$!x~+!|VE^!#?;'3?!y6$!|KS`Q!#?'&3A!yw&b!|;-a!#>v%b!v[~!v[E!#>@H!#>#$!v[Q!#>#%3G!v[[!#=o%3I!v[&c!v[1HO2Q!s:&!v[~!v[@!#=-H!#<e$!v[Q!#<e%3P!v[[!#<U%3R!v[&d!v[1QO2Q!s:&!v[~!v[@!#;SH!#;E$!v[Q!#;E%3W!v[[!#;5%3Y!v[&e!v[1XO2Q!s:$!#;&%EQ2HQ2JQ2DQ25f<!#;&~!#;&1!#@/%Q!#MM$f!#;2IDO2S3g!#;2Jge!s&$!#;2~!#;2$f!#;2%h!#;2OD!#;2%i!#;2UDQ!#;&$j!#;&0D!#;&&5!#;&&k!#;&~!#;&@h!#;&Tf!|;Li!#;&/D!|;Uj!#;&/!yo$l!|;-k!#;&%l!v[~!v[E!#;&O!v[P!#;&,!v[Y!#;&,!v[$m!v[1HO2Q!s:&!v[~!v[@!#;&O!v[P!#;&,!v[Y!#;&,!v[$n!v[1QO2Q!s:&!v[~!v[@!#;&O!v[P!#;&,!v[Y!#;&,!v[$o!v[1XO2Q!s:$O9g00o7Q1[Q2Gf8Q2<Q2N!#x_-2F!$%>B4O4f8!$%>13pO4f4Q2JQ2FQ3pf3!#;|~!#;|%!#n>$FO2S3q!#;qI!sS$r!#;qJr!#;m~!#;m&q!u?'T!#>4$s!#;uOF!s^$S3tQ!#kW$u!uRKu!|U~!|U=s!#;DTq!|ULt!#;D/F!|UUt!#;D/!sg$!vD~!vDC!#;,O!vDP!#;,,!vDY!#;,,!vD~!vDH!#:nO!vDP!#:n,!vDY!#:n,!vD~!vDH!#:WO!vDP!#:W,!vDY!#:W,!vD%O9O4!s$'!$9p:2BO!$:W&eQ1{f0O6!$9l/HO4f1O6!$;P/HO4f2O6!$D7:HO7ei2@2ECpB012@i2A2EN!s2$Ai2B2ES!s2$Bi2C2Q4!s2$Ci2D2LR!s2$D!$0d$n21110!s#$12!s/&i2E1H!sK$E!$5,$!sQ'0!sQ-124000!sL%i2F2Q3!s2$F!sR7!s/%!sR'G2Q!$6,$G!tQ=!sR'H2Q1!s2$H!s~EI2d'!s2$Ii2J1d!s1$Jo").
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
