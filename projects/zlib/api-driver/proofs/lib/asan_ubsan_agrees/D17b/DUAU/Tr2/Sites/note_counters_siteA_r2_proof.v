(*                      (                                    , re-opened        for the PROOF;                   ): THE PROOF of
   the AU site                                           (ed.2, a14e0013, placed), module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_counters_siteA_r2_proof, at the AU instance form
   LibRepA.librepA srep_defA srep_infA trepA tfpA (deflateTune_siteA_r2_proof's form: SREP_DA / SREP_IA tie the reps to
   ZdRepA / ZiRepA).
   ROUTE: the walk Sp/A_ncntWA.ncA_run (    OK,            ; note_counters' 16-byte frame, the four shadow checks, the loads, the
   jump to dsl_note at the caller's sp, a1 = AddrAU.d___str__113), the opened invariant carried over the frame by
   Sp/A_notemsgA.minvo_close_nmA (as note_msg's site proof does), then the note site NSITE : note_siteA_r2_stmt at the
   caller's sp; its post moved from the frame's memory to the call's (A_notemsgA l.329-339's steps). The stream's four
   shadow bytes and its footprint come from the slot's rep (K_DEF: ZdRepA.srep_defA, as AU_A13_proof; K_INF:
   ZiRepA.srep_infA, as AU_A20_proof). The line's lengths and bytes: the DU twin's lemmas (                  
   note_counters_siteA_r2_proof l.58-104,            ) copied word for word (   , checked by diff); shz0_granNC is          's
   AU_A20_proof shz0_gran20A word for word but the name (checked by diff). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState ZApiMisc.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_notecntL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_refileIG A_notemsgA A_ncntWA A_zallocA A_hsiteA A_ksiteA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require note_siteA_r2 note_counters_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST: the line's notation, as the statement *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module PL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.

(* ------------------------------------------------------------------ *)
(** ** Line lengths and bytes: the DU twin's lemmas (                                               l.58-104), word for word *)
(* ------------------------------------------------------------------ *)
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia. Qed.
Lemma hexdigits_aux_length : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma hex8_length : forall v, (1 <= length (DslZlib.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall f v acc, bytes_ok acc -> bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma bytes_ok_hex8 : forall v, bytes_ok (DslZlib.hex8 v).
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

(** note_counters' line is 1 .. 239 bytes long (at most 6 + 24 + 6 + 24 + 7 + 20 + 7 + 25 + 1 = 120) *)
Lemma tin_line_len : forall a b c e,
  1 <= zlength (s"  tin=" ++ udecZ a ++ s" tout=" ++ udecZ b ++ s" adler=" ++ DslZlib.hex8 c ++ s" dtype=" ++ sdecZ e ++ nl) <= 239.
Proof.
  intros a b c e. pose proof (udecZ_length a) as L1. pose proof (udecZ_length b) as L2.
  pose proof (hex8_length c) as L3. pose proof (sdecZ_length e) as L4.
  (* in nat first: cbn under Z.of_nat leaves Pos.of_succ_nat terms *)
  assert (H : (1 <= length (s"  tin=" ++ udecZ a ++ s" tout=" ++ udecZ b ++ s" adler=" ++ DslZlib.hex8 c ++ s" dtype=" ++ sdecZ e ++ nl)
               <= 239)%nat).
  { unfold nl.
    (* the four rendered pieces as opaque lists (rewrite's keyed matching would unfold hex8's ++ body), so cbn computes only
       the literal strings' lengths *)
    set (p1 := udecZ a) in *. set (p2 := udecZ b) in *. set (p3 := DslZlib.hex8 c) in *. set (p4 := sdecZ e) in *.
    clearbody p1 p2 p3 p4. rewrite !length_app. cbn. lia. }
  unfold zlength. lia.
Qed.

(** one granule of a zero-shadow run (         's AU_A20_proof          l.350-364 shz0_gran20A, word for word but the name) *)
Lemma shz0_granNC : forall (m : word -> option byte) P len k, shz0 psegs m P len -> P mod 8 = 0 -> 0 <= P -> P + len <= 2 ^ 60 ->
  0 <= k -> 8 * k + 8 <= len -> u8ro psegs m (Z.shiftr (P + 8 * k) 3 + SHB) [Z_to_bv 8 0].
Proof.
  intros m P len k SZ P8 P0 PT K0 KL.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m P len (P + 8 * k) 8 P0
                ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S1.
  unfold shz0 in S1.
  assert (N1 : nshz (P + 8 * k) 8 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 8 * k + 8 - 1) / 8) with ((P + 8 * k) / 8) by (clear - P8 P0 K0; Z.div_mod_to_equations; lia).
    replace ((P + 8 * k) / 8 - (P + 8 * k) / 8 + 1) with 1 by lia. reflexivity. }
  rewrite N1 in S1. exact S1.
Qed.

Section NcSiteA.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA).
  (** the reps at the instance (deflateTune_siteA_r2_proof's SREP_DA, and its K_INF twin) *)
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis SREP_IA : forall m L HA pv z ist,
    srep_infA m L HA pv z ist <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z ist.
  (** A_minvA's laws (A_notemsgA's Section hypotheses, word for word at librep := LIB) *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegs m (wa (shadow_of a)) <> None -> wview psegs m' (wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the note site at the caller's sp *)
  Hypothesis NSITE : note_siteA_r2.note_siteA_r2_stmt LIB hp AI glob_shzA.

  Theorem note_counters_siteA_r2_proof : note_counters_siteA_r2.note_counters_siteA_r2_stmt LIB hp AI glob_shzA.
  Proof.
    unfold note_counters_siteA_r2.note_counters_siteA_r2_stmt.
    intros F RNG d st m c z pv slot hnv x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      x28 x29 x30 x31 FR fc AOK FP MC SF0 SF3 ZC PV8 PV0 PVLO SLT SLOT PWS OB FRM0.
    destruct (proj1 (A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d st m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                      & AUX & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RVA & VIM & VAB).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    unfold note_counters_siteA_r2.zs_cntA in ZC.
    destruct ZC as (CIN & COUT & CDT & CAD & RIN & ROUT & RAD & RDT).
    (* ---- the slot's stream: zero shadow over its 112 bytes, 0 < pv, its footprint (from the slot's rep) ---- *)
    destruct LR as (HA & LX).
    pose proof LX as ((STA & FRA) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (SLTi : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) SLTi) as SR.
    assert (PWi : nth (N.to_nat slot) (pws c) 0 = pv) by (rewrite <- nthN_nth; exact PWS).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.slot_repA in SR. rewrite PWi in SR.
    assert (STRM : shz0 psegs m pv 112 /\ 0 < pv /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr pv 3 + SHB) 14).
    { destruct SLOT as [(ds & NTH) | (ist & NTH)].
      - assert (NTHi : nth (N.to_nat slot) (d_h d) h_empty
                       = {| h_kind := DslZlib.K_DEF; h_p := Some (DslZlib.ZO_def z ds); h_n := hnv |})
          by (rewrite <- nthN_nth; exact NTH).
        rewrite NTHi in SR. cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.kind_ofA] in SR.
        destruct SR as (_ & HPV & ILA & SRS).
        destruct ILA as (bi & Hbi & Epi & Hni).
        assert (HbL : In bi (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hbi).
        destruct bi as [[psb Asb] ksb]. unfold ab3_addr, ab3_size in Epi, Hni. cbn [fst snd] in Epi, Hni.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m psb Asb ksb pv 112 HP
                    (A_minvA.In_LBa_l _ _ _ _ HbL) ltac:(clear - Epi; lia) ltac:(clear - Epi Hni; lia) ltac:(lia))
          as (SZP & AWP & RPV & WPV).
        apply SREP_DA in SRS.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA0_hz in SRS.
        destruct SRS as (dsq & _ & (Sq & pq & ghq & AT) & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz in AT.
        destruct AT as (ZS & EPS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (SZP0 & _)).
        rewrite EPS in SZP0.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.zsrepA in ZS.
        destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PVP & _ & _).
        split; [exact SZP0|]. split; [exact PVP|]. split; [exact RPV|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVP PV8; Z.div_mod_to_equations; lia.
      - assert (NTHi : nth (N.to_nat slot) (d_h d) h_empty
                       = {| h_kind := DslZlib.K_INF; h_p := Some (DslZlib.ZO_inf z ist); h_n := hnv |})
          by (rewrite <- nthN_nth; exact NTH).
        rewrite NTHi in SR. cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.kind_ofA] in SR.
        destruct SR as (_ & HPV & ILA & SRS).
        destruct ILA as (bi & Hbi & Epi & Hni).
        assert (HbL : In bi (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hbi).
        destruct bi as [[psb Asb] ksb]. unfold ab3_addr, ab3_size in Epi, Hni. cbn [fst snd] in Epi, Hni.
        destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m psb Asb ksb pv 112 HP
                    (A_minvA.In_LBa_l _ _ _ _ HbL) ltac:(clear - Epi; lia) ltac:(clear - Epi Hni; lia) ltac:(lia))
          as (SZP & AWP & RPV & WPV).
        apply SREP_IA in SRS.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_hz,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_x_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA_at_hz in SRS.
        destruct SRS as (ist' & SEQ & Sx & Wx & hx & ZS & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SH).
        destruct SH as (SZP0 & _).
        destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PVP & _ & _).
        split; [exact SZP0|]. split; [exact PVP|]. split; [exact RPV|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVP PV8; Z.div_mod_to_equations; lia. }
    destruct STRM as (SZP0 & PVP & RPV & RSHw).
    assert (PT : pv + 112 <= 2 ^ 60) by (unfold ATOP_MAX in AH; lia).
    pose proof (shz0_granNC m pv 112 2 SZP0 PV8 PV0 PT ltac:(lia) ltac:(lia)) as Z16.
    pose proof (shz0_granNC m pv 112 5 SZP0 PV8 PV0 PT ltac:(lia) ltac:(lia)) as Z40.
    pose proof (shz0_granNC m pv 112 11 SZP0 PV8 PV0 PT ltac:(lia) ltac:(lia)) as Z88.
    pose proof (shz0_granNC m pv 112 12 SZP0 PV8 PV0 PT ltac:(lia) ltac:(lia)) as Z96.
    replace (pv + 8 * 2) with (pv + 16) in Z16 by lia. replace (pv + 8 * 5) with (pv + 40) in Z40 by lia.
    replace (pv + 8 * 11) with (pv + 88) in Z88 by lia. replace (pv + 8 * 12) with (pv + 96) in Z96 by lia.
    (* V in target_run's fake frame, below ATOP (A_notemsgA l.245-250, word for word) *)
    assert (VT : V_A F + 648 <= ATOP).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FK.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in FK.
      unfold V_A, A_V_OFF, A_V_SIZE in *. lia. }
    (* ---- the invariant after writes to note_counters' frame [ac_sp F - 16, ac_sp F) only (A_notemsgA l.251-281) ---- *)
    assert (DJS : forall A0 n0, A0 + n0 <= ac_sp F - 16 \/ ac_sp F <= A0 -> disjoint_from [(ac_sp F - 16, ac_sp F)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (WA : warmA F [(ac_sp F - 16, ac_sp F)] []) by (apply warmA_cons_stk; [lia| lia| apply warmA_nil]).
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (FRAME : forall m1, munch [(ac_sp F - 16, ac_sp F)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
                    stk psegs m1 (ac_lo F) (ac_sp F) ->
                    A_minvA.MemInvAo LIB hp AI glob_shzA F RNG d st m1 c LA LBL errv /\ presFA AI F (winVA F) m m1).
    { intros m1 MU WM MI1 STA1.
      assert (SZ01 : stk_shz0 psegs m1 (ac_sp F) 131072).
      { unfold stk_shz0, shz0 in *. eapply u8ro_transport; [exact SZ0| exact MU|]. rewrite repeat_length.
        apply DJS. left. unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      assert (V1 : VAT psegs m1 (V_A F) c).
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size. apply DJS.
        unfold VSIZE. lia. }
      split.
      - eapply (A_notemsgA.minvo_close_nmA LIB hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG d d st st m m1
                  [(ac_sp F - 16, ac_sp F)] [] c c LA LBL errv MO0 AOK MU WM WA SI MI1 STA1);
          [ | reflexivity| exact SZ01| | exact V1| exact REL| exact WF| reflexivity| reflexivity| reflexivity| reflexivity
          | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity].
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.stdout_file_munchA; [exact SO| exact MU| exact WM| |];
            apply DJS; lia.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.scratch_okA_munchA;
            [exact SCR| reflexivity| exact MU| exact WM| | | | |]; try (apply DJS; lia).
          intros b Hb. apply DJS. left.
          assert (INb : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_belowK AI F RNG m st LA LBL b HP INb). lia.
      - eapply (presF_armA AI);
          first [ exact ACI_FILE | exact ACI_BUF | exact HP | exact AOK | exact MU | exact WM | exact WA | exact SI ]. }
    (* ==== note_counters' walk: to dsl_note's entry at ac_sp F ==== *)
    unfold ZArmsGen.note_counters.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ncntWA.ncA_run FR fc _ RNG m (ac_lo F) (ac_sp F) (V_A F) pv
              (zs_total_in z) (zs_total_out z) (zs_adler z) (zs_data_type z));
      [ exact STK | lia | unfold HIGHMEM_LO; lia | lia | clear - A32; Z.div_mod_to_equations; lia | exact MEMI | exact (proj1 RTC)
      | exact PVP | exact PV8 | exact PVLO | exact RIN | exact ROUT | exact RAD | exact RDT
      | exact CIN | exact COUT | exact CDT | exact CAD | exact Z16 | exact Z40 | exact Z88 | exact Z96
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | exact FIMG | exact RPV | exact RSHw | ].
    intros m1 y16 MU WM MI1 ST1.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    destruct (FRAME m1 MU WM MI1 ST1) as [MO1 PR1].
    assert (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d st m1 c)
      by (apply (proj2 (A_minvA.MemInvAc_iff LIB hp AI glob_shzA F RNG d st m1 c)); exists LA, LBL, errv; exact MO1).
    (* ==== the note at the caller's sp ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG d st m1 c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_tin _
                [PL.PA_lu (zs_total_in z); PL.PA_lu (zs_total_out z); PL.PA_lu (zs_adler z); PL.PA_i (zs_data_type z)]
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ncntWA.A_NC_FMT (ac_sp F) []
                x1 x5 x6 x7 x8 x9 (wz (zs_total_in z)) (wz (zs_total_out z)) (wz (zs_adler z)) (wz (zs_data_type z)) y16 x17
                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc).
      - exact AOK.
      - exact FP.
      - exact MC1.
      - exact SF0.
      - exact SF3.
      - unfold ARM_STACK_A, note_siteA_r2.NOTE_STACK_A. lia.
      - replace (8 * zlength (@nil word)) with 0 by reflexivity. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s]. unfold bytes_at. cbn [length]. split; [lia| split; [lia| intros i Hi; lia]].
      - vm_compute. reflexivity.
      - cbn [app note_siteA_r2.args_staticA note_siteA_r2.arg_staticA]. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
        change (bv_modulus 64) with (2 ^ 64).
        repeat split; first [ apply Z.mod_mod_divide; exists (2 ^ 32); reflexivity
                            | apply Z.mod_small; clear - RIN ROUT RAD; lia | clear - RIN ROUT RAD RDT; lia ].
      - unfold nl. apply A_notecntL.zline_tin; [exact RIN| exact ROUT| exact RAD| exact RDT].
      - vm_compute. reflexivity.
      - apply tin_line_len.
      - unfold nl. repeat first [apply bytes_ok_hex8| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                                | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
      - exact OB.
      - exact FRM0. }
    (* ---- the post at the call's memory m (A_notemsgA l.329-339) ---- *)
    intros r s' RNG' ms' [FPLE POST]. split; [exact FPLE|].
    unfold note_siteA_r2.note_postA in POST |- *.
    destruct POST as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM'
                      & ESND & MC'' & PR & MU2 & WM2 & KEEP).
    exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact ESND|]. split; [exact MC''|].
    split. { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.presFA_transA; [exact PR1| exact PR]. }
    split. { eapply munch_trans; [eapply munch_weaken; [| exact MU]| exact MU2].
             unfold sub_fp, note_siteA_r2.noteWA. intros x Ox. cbn [outside] in Ox |- *. destruct Ox as [O1 _]. split; [lia| exact I]. }
    split. { eapply wmono_trans; [exact WM| exact WM2]. }
    intros a Ha. rewrite (KEEP a Ha). apply MU. rewrite Mem.wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  Qed.
End NcSiteA.
