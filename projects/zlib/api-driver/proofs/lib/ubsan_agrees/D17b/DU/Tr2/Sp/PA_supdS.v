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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_PA_supdS () := KReplay.lz_vm "##j=I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec6DState6dstate00C!srV6Malloc8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj!uCY!v7'5VmRep>!uP$inj_cellsC:!swU4D17b2DU5DUImg5pseg!snf:PAEF_BLOCK!sse8!ss$EXTI47Corelib4Init5Logic3and!vjY3Lib4Step8rw!v_%K!t/19Datatypes4list02I!t4Z5Cells4cell00K!skf4C45stdpp9bitvector;definitions7Z_to_bv!uF,7Numbers7BinNums1N02!sD=8positive!sKI3!t6>Z!si/!vt81C56Stdlib6ZArith6BinInt1Z3add!vLg2C!#41d9d_sched3!ssj!}p$_n!uUg1!t`W4!t]$Prelim7zlength!}aW6Common3Dsl8DslBytes4byte!ssf!vJ%!w=$_ext!w?f5d_cfg!#3N72ex00I!ziA0I!},@2bv!si4!t''q!t'>3nat00C!sE;6!wd&!sF13Nat3subK!s|@2!sEA1!z>g5!u0<3app!sC,5Lists7ListDef3mapI!#3>>!v/3!vh%8eq_ind_rK!sD73and01!#4bF1C>!#:6\3Tr22Sp8PA_supdS6ASupdS;TransportsS<img!#9K$_LSC4!#58%9micromega;ZifyClasses7rew_iff!#5_;6of_nat!#6#<max!#7&?!#6b=sub!tmB5mkrel!wT87iff_sym!t,34Znat5Nat2Z7inj_iffK!{~;1!tMB6mkapp2!t1+5!t0$8PeanoNa!{n+!tQ>;inj_sub_max!sM>9is_nonneg!vL<2le!sB<8max_spec!~`9or00!s~>tI!u|5:ZM!v/,!sW$!zf$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#6O<uni!t\?4ki!~%%!tXK!sQ77EnvRing5PExpr!stF3Op2!#@]-!u'81!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!vgE3C!#9,_:!#5n$size!zLF6!#J`^:R!#Od$Rep5RLIBC!ssj4RCTX!srj6RERRNO!stj:RSSP_GUARD!sxj8RGOT_SSP!#7i9x01I!#EXZ5Stdio9stdout_st00!u'`!st$Files;!sy&file!syj:file!#Sp%!ufco_active!sob6so_buf!slb8so_first!uMflbf_nl!#;/;4land!#Qs@;bv_unsigned!#Dk:6!t}$n!uncto_bytes!#6[A2C<!#DZc7!#DZ%?!#Vj&!sM%'!#W__>!ss+bound!#Ck<pow!#Fn~tsS7pl_img!#FiB9and_morph!#C|Beq_iff!#Iz8iff_refl!sjB3inj!sI68ZifyInst7Inj_Z_Z!#F~Dapp!v{<>pow_po!#Dj&!#D+74True!#D-=:pow!sf9!zJ,:comparison!sp>7!sL%e!#DQ?2!#<eE8!sJF5!#>iD2!#BRH5!}9<6option!u&H3!sJF7!wg85False!#Q&93not!#9:^=!#<:%_iface=r!s3%static".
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
      ltac2:(KReplay.run1z (kr_t_PA_supdS ()) [] "#'M[p%1p%2p%3p'2g0000g001<S10g002ES11g003FS12O3S13Q13g004IS14Q11Q12g005ZS15g006bS16g007oS17p,1mf1O7g009:S18g009US19Q15p,1mQ!sP$:[S1:g00;;S1;g00<@g00=ES1<g00=kS1=g00>IS1>Q!s%$g00>nS1?O1O1S1@O1S1AO1S1Bg00?SS1CQ!sB$2O1g00@1S1DQ1;O1O3S1EO4S1FQ18Q!tR+g00@QS1GQ16Q1CQ!sv%HO2S1IQ1:Q!t`$@nS1JQ1<Q1=Q!tT'Q!tC%K!tT%LO1S1Mg00B3S1NQ10!v6%f2O4S1OO2O1!ss%Q!sn&Mg00C@S1P!sQ0!sN%!t}'O3O4!ty0Q!tt,KO1S1QO2S1R!tt+DMS1S!t++ERS1Tg00FZS1Ug00GgS1Vg00I9S1W!tD11O2!tH24g00JBS1Xg00J\S1Yg00K<Q1BO1S1ZO1S1[Q1[Q!x?$K_S1\g00L9S1]g00LXS1^Q1Zf0O2S1_g00M8S1`g00MOS1aQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%Xg00MnS1bO1!s$1S1c!s93!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s${S1dQ1^Q1UQ1VQ!%aH-3O4O1S1eO2O2O3!%b\-7!%bI'NMS1fQ1dg00ORS1gQ1Zg00OoS1hg00PKS1iQ1ZQ1!%ai&jQ1eO4f0O3O2!%bE-O2i204restpB0120!tB$2Q1\Q1iQ1OQ!%dy-3O4O3!sA'P!s>0!s604!sN+YQ1iO1!uS04O4!s605O4S1kO3Q!%i@&Q15Q16Q17p,2m'f5O7pB1000!s+/f0Q!%gk1Q!%gS&!%f^'!u105!%fY&!sI2P!sI6!%f|=!%fi%Q!%fd&Q1T!x-'k!%fC6Q1XQ!%f#&!v/$]Q1_Q1`Q!xi;6!xi%l!xi<Q!xd$Q!x_$Q1hQ!xU&jQ1l!xM9!xE1!vPM6O4S1m!vSC6!vS^l!vNf7!vN%n!vNVn!vNC!{P'm!v607!{k:7!{k28O4S1o!{n=8!{n29O4S1p!{n=9!{n;!x>J8!{h:o!{[_p!{[h:!x3%q!x3Vq!x3E!uBHq!u=f;!u=%r!u=Vr!u=A!z,'N!vR0!s60;!zU:;!zU2<!#7B><O4S1s!s90=!sV%!zR9=!zRE!yS>s!ySh>!w<%t!w<Vt!w<C!tYR?!tY%u!tYVu!tY?!xm6>!xm2?!xm:?!xm2@!xm?@!#4A1AO4S1v!xm=A!xm;!vPAvO1S1w!vCVw!vC9!t;-^Q1Zf1O2!wl?B!wl%x!tOVxO4f1!tO3!wd6B!wd2C!wd:C!wd2D!wd?DO4S1y!s90EO4S1z!wg=E!wg;!vL-3!vL6y!}P&!v<QVQ1zO1O4f4!vAFE!vA2F!vA:F!vA2G!vA?G!{#2HO4S1{O3g00PiS1|!tS3IO4S1}!s<$!#8t'2m'!va$!vz$~!s?3!#<Q2f0O2O1S20!#A[>IO4S21!#5@0S22!#<Y1!t-$!#6,=W!sw23O1S24!#6@2S25!#6CUJ!{z$26O2S27O2O3S2!tf1!xkC26!}R5S29!#<z0S2:O2O2i211z!s<$1Q!wZ%21!wJ'!w7D!x-0J!#@b$S2;!sL&20!#@X1!t@%!t;-!yL&23!yW,!tE?!t$+!xG8J!#F|A!xAAf0!#;GZf1!}W3!wkH!s_&!#JECO2i221l!s9$2g00QGS2<!t80C!&6C,!s%6g00QbS2=Q2=Q1>Q!s/%2=Q1@O1O1S2>!#Rg12?!#Rz32@!}9$!vk3GQ2@Q1HO2S2A!w`4}!vj$2!z}$BO4S2C!se9QO2S2DQ25O4S2E!w70!{]2!u^B!uP->Q!uL3!uI5FQ!{x/S2GO2S2!uB$IO2g00RGS2J!tp$EfDg00T3!#7P/8O2S2K!xy024O2S2LO2S2MO3S2N!#6@$g00TZS2OQ2KO1S2Pg00U:S2Qg00UWS2Rg00V5S2S!uW:L!u/3TQ2OQ2LO1S2U!z6%S2Vg00VR!tl$i!tu%O1Q2O!tO%O1!s?$]g00W7!#7|%2Of1!sI$!{^$!uQ&f1f0O3g00WT!s1$2O3i231y!vA$3i241x!s1$4Q2KQ!u?$X7S2W!sv$PO2Q2M!tM$iQ2QQ2RQ2S!sl&2i251m!sa$5i261n!s1$6S2XQ2TQ2U!w6$XQ!tt%!u;'i!vY%Y7!ue$!s%%Xg00YWQ1d!s^$!tG%TO2Q2LQ2U!s7'UO2OBO<f4O4S2YQ!v:$Z>S2ZQ27O1S2[g00ZcS2\!tr$O!s<$O2S2]Q2Z!xK&:O2S2^O1S2_Q!sN,^!sN%`g00[?!uW%!tV$O!#7m8L!&>I%!s[$aO2S2bg00[aS2c!&>$$\;!sk$a!#Jq'!vU&!sR$dQ2a!~w%8!tQ$aQ2R!sO,dQ2RO3!#7m$e!w5+!t\?M!t\,O2S2f!w#$Dg00\WS2gO1Q1YQ2gO1g00]CS2h!yN$g00]aS2i!s3'^?S2jg00^cS2k!s;'_NS2lg00_mS2mQ2mg00`MS2ng00`mS2o!x6%aXS2p!tC$!}}C!s%/!#4a'!&Eu$O1S2q!s,%rO!~8:O1S2sO2S2tg00b;S2uQ!tG%2@O2S2vO4g00bbS2wO7g00cBQ!uA&Q2nO2S2xg00cdf0f2Q2Wg00dVS2yg00e6S2z!wH%!s6%Vf0f2O2Q2zO3dg00fB!t4$Rf1O3O4S2{i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!xU$s!tu&|f0i2:7__arith!sG$:i2;2z1!s2$;i2<2H!s2%<i2=5cstr0!s5$=i2>4cstr!s4$>i2?3LR!sA%?Q2|e!s&%YQ2VQ2[Q2]Q2_Q2`Q2bQ2eQ!y-'Q!y%/Q!x|&Q!xw&Q2j!vR,lQ!xc$Q2nQ!xY'faS2}!v&$vQ!xb,!&Jb$3S2~Q!wY+!xzP!y$+!x}/30!xv=!sI'1O2S32O4Q2wO7Q2xQ2{!wY%!wM%!wD,!#:0%!t{'S33Q31O2f!v\%:!w@%!w:%!w1%!w%%!vz'!sg'2OQ1aQ!$m+%2S34!sl$e!sG/g00gDS35Q1E!sL'6!sL'!wa_g00hMS37!wf9!w}>Q!w]>!};,>!#?&/!#<a+q!w938O1S39!wQ5:O2S3;!wQ+!t_@!yY%!t_42=!xx038!t43O1S3<O2!yy<2=Q!yL3S3=!zZ$3>!u{$v!to&!yD?cQ2\Q33Q3:O2!xH&3<Q3=O2S3?!}{$!yOM!sr%4g00i1S3@!sw'g00j>!sy&A!~v%3B!y9$!sW%6Q!sR$!s:&!~0`!yHl2=!w/0!#Dz53CO2S3D!xrN3D!t4'HO2S3EO3S3F!woUC!wo,C!sq&G!wo\kJS3H!sw,H!sw&I!wm&J!wm1HO2Q!s:&!wm~!wmN!#6J/>Q!}a7KO2S3L!wmOL!t4-AO1S3MO2S3NO3S3O!wuUK!v|,KQ!sq%P!wu\lXS3Q!sw,Q!sw&R!wu&S!wu1QO2Q!s:&!wu~!wuW!s+2!x2&!#AB>3TO2S3U!x6OUQ!w{%V!w{UT!w&,T!w&&W!w{\mjS3X!sw,X!sw&Y!w{&Z!w{1XO2Q!s:$O9Q2<Q2CQ2IQ2JQ2AQ2Bf@!#A%}Q2t!vH$!#A&&!#4P$[!#?WE2sQ2AO2S3\!v<J3\e!s&$!uC~!xs&[!xs&]Q2uQ!#AtKA!wj&^!#AoUAQ2OQ1cO1S3_O2S3`!#Am0!sE$35Q2B!{@$2S3a!#Ahf!}[X!v4&!#@WH!#?;$!x~+!|VE^!#?;'3?!y6$!|KS`Q!#?'&3A!yw&b!|;-a!#>v%b!v[~!v[E!#>@H!#>#$!v[Q!#>#%3G!v[[!#=o%3I!v[&c!v[1HO2Q!s:&!v[~!v[@!#=-H!#<e$!v[Q!#<e%3P!v[[!#<U%3R!v[&d!v[1QO2Q!s:&!v[~!v[@!#;SH!#;E$!v[Q!#;E%3W!v[[!#;5%3Y!v[&e!v[1XO2Q!s:$!#;&%EQ2HQ2JQ2DQ25f<!#;&~!#;&1!#@/%Q!#MM$f!#;2IDO2S3g!#;2Jge!s&$!#;2~!#;2$f!#;2%h!#;2OD!#;2%i!#;2UDQ!#;&$j!#;&0D!#;&&5!#;&&k!#;&~!#;&@h!#;&Tf!|;Li!#;&/D!|;Uj!#;&/!yo$l!|;-k!#;&%l!v[~!v[E!#;&O!v[P!#;&,!v[Y!#;&,!v[$m!v[1HO2Q!s:&!v[~!v[@!#;&O!v[P!#;&,!v[Y!#;&,!v[$n!v[1QO2Q!s:&!v[~!v[@!#;&O!v[P!#;&,!v[Y!#;&,!v[$o!v[1XO2Q!s:$O9g00o:Q1[Q2Gf8Q2<Q2N!#x_-2F!$%>B4O4f8!$%>13pO4f4Q2JQ2FQ3pf3!#;|~!#;|%!#n>$FO2S3q!#;qI!sS$r!#;qJr!#;m~!#;m&q!u?'T!#>4$s!#;uOF!s^$S3tQ!#kW$u!uRKu!|U~!|U=s!#;DTq!|ULt!#;D/F!|UUt!#;D/!sg$!vD~!vDC!#;,O!vDP!#;,,!vDY!#;,,!vD~!vDH!#:nO!vDP!#:n,!vDY!#:n,!vD~!vDH!#:WO!vDP!#:W,!vDY!#:W,!vD%O9O4!s$'!$9p:2BO!$:W&eQ1{f0O6!$9l/HO4f1O6!$;P/HO4f2O6!$D7:HO7ei2@2ECpB012@i2A2EN!s2$Ai2B2ES!s2$Bi2C2Q4!s2$Ci2D2LR!s2$D!$0d$n21110!s#$12!s/&i2E1H!sK$E!$5,$!sQ'0!sQ-124000!sL%i2F2Q3!s2$F!sR7!s/%!sR'G2Q!$6,$G!tQ=!sR'H2Q1!s2$H!s~EI2d'!s2$Ii2J1d!s1$Jo").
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
      ltac2:(KReplay.run1z (kr_t_PA_supdS ()) [] "#%\_p%1p%2p%3p'2g00oTg010_S10p,1mf0O2g00JBS11g00K<S12g00=kS13g00>IS14Q!s%1g00>nS15O1O1S16O1S17O1!s4%8O1S19O1S1:Q1:Q11Q!s/'g00J\S1;Q12Q13Q!sY%S1<O1S1=Q1=!sR$=Q1=g009:S1>g009US1?g005ZS1@p,1mg00?SS1A!t`5QbS1BQ1B!s:'B!s+'B!s515!tx'CO1S1D!s4%!s$9S1Eg0122S1Ff3g00dVS1Gg00PKS1Hg013DS1If5O1g00@QS1JQ!tg3!t\/B!s>1!s%%C!t6%K!tUAL!t#48!sC,MO1S1NO2S1Og00UWS1Pn010!s#$20100Q1GQ1HQ!ty%Q1JQ1Lg00ERS1QQ!u>$4MS1Rf5O1O2S1SO2Q!sh00!sh4L!sG:g015SS1T!sL%!v%;!s22!v+/4!we&S1UO1S1V!v2=!sL%W!t41B!sq1B!s84!swDX!uM3LQ1N!t3$5O1f2!u]+6[S1Y!u]/U!sf%Z!s6$B!s%~!v?'[!uAA!s$AS1\!u_01f1O;O4Q!}&$K_S1]!u]%7dS1^g018BS1_Q19f3O2!w94!~^$`!t%,a!yW$O3S1bQ1>Q1?Q!}q%!z5%:[S1cg00;;S1dg00NMS1eg00MOS1fQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00MnO1!s$~!s$~!s$~!s$~!s$~!s$&S1g!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~1O1S1h!#nR%@1S1iQ1dO1O3S1jO4S1kQ1>Q1]Q1=g018lS1lQ1<g00LXS1mQ1HQ!#i?&f0O3g019KS1n!s;'1O3!#ci$ZcS1oQ1SQ1NO2!su$G!#iS%g01:SS1pO3!s=$;Q1HO1Q1Rf6O1Q1i!s5$O3pB1000O2!s$'i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3Q10p,2m'f2O2f0!#pI1Q!#p/0!#e,1EQ1Ff3!#kj+7O1Q1OQ!#lu<7!#lu&Q1Q!vR&7!#lk$q!#lk?7!#lk>Q1T!sG%WQ!#jeHQ1Y!sW%ZQ!#h];Q!#gj%!xe,Q!x`$Q!x[+7!x['Q!xV%7!xV+Q1oQ1q!xQ2!t?$!xL58!xL?!x@'!x8'!x0'!whR4!vg,8!whC8!wh58!wh%r!wh@8!whC8!whS8!whD]!sP$^Q!#m8$4O2Q!#lq'!x&B8!x&28!x&1r!x&28!x&99!x&U!|{+6!|{/!x0D6!w/,:!x0C:!x05:!x0%s!x0@:!x0C:!x0S:!x0R6!x0N:!x02:!x01s!x02:!x09;!x0O!wqI7!vp,;!wqC;!wq5;!wq%t!wq@;!wqC;!wqH!#7`'Y!sW%!wqN7!wqN;!wq2;!wq1t!wq2;!wq9<!wqM!|s+:!|s%!wwA9!vv,=!wwC=!ww5=!ww%u!ww@=!wwC=!wwH5!ww,=!wwR9!wwN=!ww2=!ww1u!ww2=!ww9>!wwG!w`@:!v_,>!w`C>!w`5>!w`%v!w`@>!w`C>!w`H!#7G'Y!sW%!w`62!w`::!w`N>!w`2>!w`1v!w`2>!w`9?!w`E!|Q+>!|Q+!wf5<!ve,@!wfC@!wf5@!wf%w!wf@@!wfC@!wfH8!wf,@!wf:4!wf:<!wfN@!wf2@!wf1w!wf2@!wf9A!wf?!wO7=!vN,A!wOCA!wO5A!wO%x!wO@A!wOCA!wOH!#6l'Y!sW%!wO65!wO:=!wO4!$1W,Q1cQ1dQ1eQ1hf1O2Q!#N~'!sr,!wu4!uo$f1!wu+A!wu1x!wu2A!wu9B!wu=!|U+B!|U%!w~2?!v},C!w~CC!w~5CO1!t3%!w{<C!w{CC!w{H;!w{,C!w{:7!w{:@!w{L4!w{JD!w{$4!w{+D!w{1Q!sM/!x/2D!x/9E!x/?!uH4A!uHL5!uHJE!uH$5!uH+E!uH9E!uH6E!uH9F!uH;!zO+F!zO%!uQ1C!uQL8!uQJH!uQ$8!uQ+H!uQ9H!uQ6H!uQ9I!uQ=!t~>9!t~JI!t~$9!t~+I!t~9I!t~6I!t~9J!t~9!wO+J!~x3!u/1;!u/JL!u/$<!u/+L!u/9L!u/6L!u/9M!u/;!tP:M!tP$=!tP+M!tP9M!tP6M!tP9N!tP7!vW+N!{$+!tY4O!tY$?!tY+O!tY9P!tY6P!tY9Q!tY9!sv1Q!sv6Q!sv9R!sv5!uO+R!uO%!t#-S!t#6T!t#9U!t#5g00o:S1yQ!$R73!#HI&!#HR42m'!#`m4YO!#:BA!sG$!#:B0YO1O2S1zO!#:E>!s^$!#:E>!sG$!#VyN!sW$!#`mE!ud-LQ!#fg${!{H<!uB$!#Cd,Y!ym1z!wh2Y!wh9ZO!#[|S!s-&3fQQ!x50!x+ET!w',X!x+CX!x+5X!x+%|!x+@X!x+CX!x+SXO!#R;PTO!#:V2!x3=X!x32X!x31|!x32X!x39Y!x3UfM!x'$!wzES!vy,W!wz9S1}!sJ2!w}1W!w}%~!w}6S20!sa2!x$5S21!x',W!x'9S22!x-2O!x-,W!x-9S23!x1<S!x1NW!x12W!x11~!x12W!x19X!x1MfI!x%-!wx6R!vq,V!|tCV!wu5V!wu$24!|t@V!|tCV!|tHN!wl,V!|t:JO;S25!wl8R!wlNV!wl2V!wl024!wl2V!wl9W!wlEfEg00QGS26!w`5Q!v_,U!w`CU!w`5U!w`%7!w`@U!w`CU!w`HM!w`,U!w`:IO;S28!w`8Q!w`/S29!zf3!#E+0EO!#E+,S2:O4S2;!x8<!u|$fE!x8+U!x8%S2<!x;'7!x;$S2=!x>,U!x>9V!x>5S2>O2S2?O2S2@O2S2AO2g01;3S2Bp,1m!x>+28fA!ta$!~F%Ef0O2S2Cg00\;S2Df0!x,$Eg00TZS2Eg00gDS2FQ2!#|q$!yI$g01<N!#T40SQ1}Q20Q21Q!#5'523fKO;S2GfCO5!tI'PQ1EO2S2H!s4$J!tk$EQ2FQ2G!t9%g01=Z!$bO&!$d#$2I!s6$8O1S2JO2S2K!t^&>7S2Lf2g00T3S2MQ1>Q!t#21gO1S2!w$$OQ2KO2S2PO2!sO31!$ce14Q1[O1S2Q!ta$!tQ$RO1S2SO2S2T!sn$O2S2Ug01?^S2VQ2HQ2P!sy1Hf0i241x!|x$4Q2SO1S2WO2S2X!sg$g01@GS2Y!sb$Hg00X7S2Zp-0Q2H!~<$!s1%Q2HO3eO3g00VRS2[!x4$!t6%Hf0!t'&!s4$!$f=$@mS2\Q1of1f0O2O1i251y!sM$5!tX'OQ2Xg00XQS2]!su'!s%/J!t%0!s19J!sS&2Z!tE%AK!tP+AnQ1J!tM&4O2i261m!s]$6i271n!s1$7S2^!vD$E!sh%!y'$Q2NQ2Wg01BRS2_g00L9S2`!tg,2!x@%!t_82`!so&2Ef0O!#>x&4S2aQ1gQ2S!sD'SO2O<OBS2bQ2K!s%$!s>%K!#6O%H!s=%O3eO<O6f0O4S2cQ2UQ!yt%!|K%3O2S2dQ2Df3Q2OO2S2e!yj&!s;'T!y7%fQ2V!s;$e!sA,XO2Q2Y!s6$dQ!x_&d!x_,dQ2d!x_$Q!xZ+2D!u`0D!s='\Q2D!xU'!xP/S2gf3f3!uQ%f3O2!xa%Q2b!uJ$2O4S2hQ2fg01C7Q2IQ!|c%i!t%$PQ2IO2S2j!}d&2JO2!s?'KO2!#3~&k!s/'l!sN'!s\$mg01C_S2ng01D;!t&%f1O3pB0000i282Ha!ts$8S2oQ2mQ2n!sf'!t'+pB1!sF$pf1Q2Zg01D_g01EE!t4'O2Q2jeO1S2qQ2k!v'$ig00\WS2rO1Q1;Q2rO1g01EfQ1Hf1O2S2sg00]aS2tQ1H!sB$FDS2ug00^cS2v!s;&0_NS2wg00_mS2xQ2xg00`MS2yg01FhS2zQ!sQ&Q2wQ!sG$Q2yg00^?S2{!sB:`mS2|!{~$0aXS2}!{R'S2~g00b;S30g01GL!s>$5O2S31O4g00bbS32O7S33Q!t&9Q!s}$Q31g01GoS34g00faS35!y1$~Q!t9%!{V$3O4Q32O7O7S36g01HVS37Q2xO1Q!uJ9!tAA!u;&!$|}2!s%$M!#6/&!#65%38O2Q30Q31!tR&!uDCQ34!t/@!s%=!#7S+!s$;S39O2!v&-:O8g00cB!t_,yO2S3;g00cdf0f2!|P$Gg00e6S3<!#BQ&g00eVf0f2O2Q3<O3dg00fB!u%$Pf1O3O4S3=i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!}}%<!sr$>Q2CQ2Df0!#3T&3>!#40%38f1!}K$f1Q!uI$2S3?!|J-<f0f8f4O2i2=7__arith!t5$=i2>6__sat7!s6$>i2?!s6%6!s6$?!s<'@3Ha0!s3$@i2A2B!s2%A!tN,!};$Df2!tN&eQ!#5{%hQ2fQ2iQ2lQ2oQ2pQ!}Z$p-0!}]%Q!}X/Q2sQ!}G&Q2u!y+9!z]933g01I8S3@!sE7f3O6S3AO7Q!{L+!{5[!s%8DO1S3B!y}?C!{[2S3DO8Q3;Q3=!x~%!xr%!xi%!xa%i2B4__p!xo%B!vO'>Q2C!#qI$oQ3!s0$S3E!xX/!s+$Bf0Q2Df8!y?$!xh$3!x]%!x=%!xI/!xB%!x<'!s{$!x,H!s%+!x6Y36!wR'g01I\S3F!#6,9hMS3G!xyO!xIVB!s+7!s/%!%0a,S3HO1S3I!xL5J!#5%2!z&%!u,}!%/l:B!u61`!ty3!u15KO2S3L!u42!|S94O6S3M!uO~!u=4!w27NO2S3O!u#H5O6S3PO7!#3;;!s]96O6S3Q!#:5F!#<I%!yjJ!s/$!#3,@RO2!su-7O1S3SO2S3T!#=H'S3UO7!s$&6!#3IB!#3A$i2C4__p!#F~$Ci2D4__p3!s4$Di2E4__p4!s4$E!~533>g00[aS3V!#86&Jf1O2!#;-$!s:+K!s:$3!s:0N!s:$4O2Q1>f5!#:7$1JQ3RQ3S!#:=$W!#Vv&g01J@S3X!#4s'!#4y1!s+$C!s+$D!s+$E!#l?$3Rf8!#9j$8!t%$N!t%$S3Y!s;/K!vg$6O1S3ZO2S3[!sC-!#OI5!z:'3H!wd7\!sY,2R!s;']O2S3^!#6d%6!#6dFg01J]S3_g01K6S3`f2O1O1eO4i2F1B!sJ$F!#G8$i2G1!#GC$GO6Q26Q29Q2Af=!s1$;Q2@Q!#U'/LQ2:f9!#8u%1oQ1Lf0O2S3aQ!#T~'L!#Sa%!#Wf-F!#Wf-!uM$!#xQ$2Lf1!#LS,L!#9c$b!x;+!ss%1hO1S3cO2S3dO2S3!#Lf%!sN+O!x]%fQ2VQ3bQ3eQ!si1!#N{-NO1S3gO2S3h!#M%$3b!sT$Zp-0Q3b!#M%'!s=$!#M%B2gf1f1!#La%1O2Q3dQ3hQ!#R?^2^!u$$L!#QX&LO2Q3cQ3gQ2_Q!#QNKaQ1hQ1N!sk'N!#Q6$!#Pk'3iQ3f!s@$!#ASj!#7$FLO2S3j!#@21k!#5[L3j!sp'N!#J~/!#BP'3:!#4\B!sd$>Q!zm+!yP$Q!#FF33f1O2!|v-@Q3?eQ!vT$!#E+skQ3AO7S3l!u=,D!#6sH!#C6+3a!|G%mQ!#C/<3!ud$S3n!uT$3!uT1E!uT,!#BVe!uA-!#BQ7!#=tQ3M!#;oR3\!#;''3]!yB2!tIQP!z]NL!tA'Z!tA`!#>UM3OQ!#=N,!#?lS7O6Q!#>&T!s+$C!s+$D!s+$Ei2H4__p!#[O$H!yZ63m!#=N$f3!#PN%^O!#=v'f4!s:&[!s:-!#=e%3Y!s:$1>f6Q!#=d+Q!#=_N!s+$H!#=e'3!#LE%N!s0+K!s0+J!#?G$!|/%7!|/1_Q3`f1!#<3%!u^$8!s+$!#;{&<Q2?f5!s1$=Q2>f1f0O4!s$3i2I2F6!s^$Ii2J2F!vP%!#c=%n20!#mT&12!s/&i2K1H!sK$Ki2L2F!tI%L!sW=!sR'M2F!#B]$M!sR'11!sR;N2F!#C?$N!s~+!sR<O2F!#P<$O!s~C!s+$0!sx7124!sL11!sLH2!sLH3!sLCi2P2so!s2$Po").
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
