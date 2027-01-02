(*                     (row A_A09, SECOND WRITER on           's word          ; split agreed with                 ): THE r2
   RE-STATEMENT of A9_topJA over the r2 walk Sp/A9_segA (         , published         ). Base:          's retarget
            (frozen in                              ) of 11-15         D17b/DUA/Sp/A9_topJA.v (md5
                                   ); the r2 ASan pin (api r2         , ASan         , lps         ); names kept (   (c)).
   Row A_A09's join and exit (prime, pending, note, tail). Walk-internal lemmas: only my A9_topKA uses p9_joinA / p9_exitA.
   HEADER MAP (11-15 -> r2; target_run + offset only; the walk's own map: A9_segA l.10-20):
   (a) registers: SHB s8 -> s6; V s11 -> s10; the op index s5 -> s4 (reloaded at + 0x565c from the frame word 424); the
       result at the tail (+ 0x4818) in s8 (11-15: s6); r2's arm_regsA fixes s6 = SHB, s7 = shadow_of FB, s9 = V + 576,
       s10 = V, s11 = V + 192 (11-15: s8 SHB, s9 1, s11 V; s10 a binder).
   (b) the join (+ 0x47b4, A9_PRIME): s2 = s, s3 = bits, s4 = b1, s5 = b2 * 256 (as 11-15); THE VALUE b2 * 256 | b1 is kept
       in the frame word 248 (aflo_cells word 31) across deflatePrime / deflatePending (11-15: in s4): q9_prime stores it,
       so the frame after it is X' = AFrameWA.ascr_set248 X (b1 + 256 * b2), and q9_pend2 reads it back for the note;
       after deflatePrime s8 = &l1, s3 = &l2, s4 = bits (11-15: s6, s9, s3).
   (c) frame words: l1's address at 240 (word 30; 11-15: 232), l2's at 200 (word 25; 11-15: 184); the op index at 424
       (word 53; 11-15: 496, word 62).
   CHANGED STATEMENTS (old -> new):
   - p9_exitA: binder s10 dropped; `arm_clampQA .. s0 s10` -> `.. s0` (A_tr_closeA l.491); the state at A9_TAIL
     `.. y21 (wz r) (wz shadow) (wz SHB) (wz 1) s10 (wz V) ..` -> `.. y21 (wz SHB) (wz shadow) (wz r) (wz (V + 576)) (wz V)
     (wz (V + 192)) ..`.
   - p9_joinA: binders s10, y22, y25 dropped, y24 added (s8 is free at the join); `arm_clampQA .. s0 s10` -> `.. s0`; the
     state at A9_PRIME `.. (wz (b2 * 256)) y22 (wz shadow) (wz SHB) y25 s10 (wz V) ..` -> `.. (wz (b2 * 256)) (wz SHB)
     (wz shadow) y24 (wz (V + 576)) (wz V) (wz (V + 192)) ..`.
   No premise added or removed. PROOF (r2 edits): q9_prime's r2 premises (C240, C200, C248 by ASegKitA.c8_cb8S); ONE close
   of the invariant over q9_prime's store set (the word 248 and the two locals), as A_locCallA.pend_locA closes its call's
   set (AFrameWA.aframe_setsA / stk_frame_wA, A_inllwA.minvo_close_armLA, A_minvA.presF_armLA); the frame X' threaded to
   the calls, q9_pend2 (its r2 premises) and p9_exitA; q9_out from word 53; arm_clampQ_introA's 24 holes. *)
(*                   (G2 piece 4): ARM 9 [def_prime] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run),
   THE JOIN, at the CONCRETE representation: [p9_joinA]: from target_run + 0x4a5c (A9_PRIME: both paths that reach
   deflatePrime: no reset, or the reset returned Z_OK and the handle's name was stored) to the clamp entry:
     q9_prime (the two locals zeroed ; deflatePrime's entry), deflatePrime (PRIME) with the slot re-filed at its name
     (REFILE), q9_primed, the second deflatePending by my general A_locCallA.pend_locA (the invariant at the
     re-filed D-state ; the model is still at the arm's D-state: `k := fun _ => the model`), q9_pend2, the model's
     run (the handle stored back: the re-filed D-state by the premise [EQD]), the note (NSITE, "def_prime bits=%d
     val=%d rc=%d pend=%u pbits=%d"), q9_noted, q9_tail (the two locals out of scope), q9_out, the clamp.
   The machine-side D-state of the invariant is [Dcur] (the slot holds (z1, ds1) under the name hn1); the model
   runs at [d3]; [EQD] says a store into the slot gives the same D-state from either (after a reset: the re-file
   and the handle scan's store ; with no reset: Dcur = d3). The pattern is the patched DUA/Sp/A9_dprimeA.v
   l.1603-2066 with       's in-place call + re-file of A5_tuneA r0 l.476-563 and my arm 11 tail (A11_topTA r0).
   UNREAD. Every proof ends in Qed; no stand-in declarations. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo RelroLawsA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS A_copyTA A8_tailA A_libfullA ArmKit25A ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres AFrameWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inllwA A38_kitA.   (*            A11_segA / A11_modelA dropped (nothing cited;                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_leavesA A4_ubA.                (* r4 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmt2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateApi2 Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A9_dlemA.   (* r4: the note's line (image-free lemmas of it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A11_topCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A9_segA A9_modelA A_locCallA A_refileS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require A9_lem.

(* ===================================================================== *)
(** * arm 9's two locals (+ 176, shadow byte 22 ; + 192, shadow byte 24): what rides a memory change *)
(* ===================================================================== *)
Section Help9.
  Context {rc : runConstT}.

  (** the locals' whole shadow run [shadow + 4, shadow + 60) is mapped, with the two locals' bytes unpoisoned
      (A11_topCA.shmap11 at arm 9's two locals) *)
  Lemma shmap9 : forall FB (m : mem) (b1 b2 : byte), AddrA.img_hi <= shadow_of FB + 4 ->
    A_inllwA.loc_rest2A FB 144 4 18 160 4 20 m ->
    rw_cells psegs m (shadow_of FB + 22) [C1 b1] -> rw_cells psegs m (shadow_of FB + 24) [C1 b2] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 4) 56.
  Proof.
    intros FB m b1 b2 HI (_ & _ & _ & SA & SM & SE) S22 S24 x Hx.
    pose proof (A_zallocA.cells_mapped m _ _ SA HI) as M1.
    pose proof (A_zallocA.cells_mapped m _ _ S22 ltac:(lia)) as M2.
    pose proof (A_zallocA.cells_mapped m _ _ SM ltac:(lia)) as M3.
    pose proof (A_zallocA.cells_mapped m _ _ S24 ltac:(lia)) as M4.
    pose proof (A_zallocA.cells_mapped m _ _ SE ltac:(lia)) as M5.
    A11_topCA.msz11 M1. A11_topCA.msz11 M2. A11_topCA.msz11 M3. A11_topCA.msz11 M4. A11_topCA.msz11 M5.
    destruct (Z.lt_ge_cases (bv_unsigned x) (shadow_of FB + 22)) as [L1|G1]; [apply M1; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 22)) as [E1|N1]; [apply M2; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 23)) as [E2|N2]; [apply M3; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 24)) as [E3|N3]; [apply M4; lia| apply M5; lia].
  Qed.

  (** the rest of the locals rides a memory change that leaves target_run's fake frame but the two locals, and the
      locals' shadow run, as they were (the kept fact of A_locCallA.pend_locA, word for word) *)
  Lemma rest_ride9 : forall FB (ma mb : mem),
    (forall a, (FB + 32 <= a < FB + 480 /\ ~ (FB + 176 <= a < FB + 176 + 4) /\ ~ (FB + 192 <= a < FB + 192 + 4))
               \/ shadow_of FB + 4 <= a < shadow_of FB + 60 -> mb (Mem.wa a) = ma (Mem.wa a)) ->
    A_inllwA.loc_rest2A FB 144 4 18 160 4 20 ma -> A_inllwA.loc_rest2A FB 144 4 18 160 4 20 mb.
  Proof.
    intros FB ma mb KX REST.
    apply (A_inllwA.loc_rest2_agreeA FB 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat ma mb
             ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) REST).
    intros a Ha. apply KX. unfold A_FK_LOC, A_FK_LOCSZ in Ha. lia.
  Qed.
End Help9.

Section P9J.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis PRIME : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePrime_stmtA.
  Hypothesis REFILE : A_refileS.refile_defA_stmt ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI
                        glob_shzA.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.

  (** r1: THE ARM's EXIT, from target_run + 0x4818 (A9_TAIL; r2) with the result [r] in s8 (r2; 11-15: s6): q9_tail
      (the two locals go out of scope: the locals' pattern is back), q9_out (the op index back in s4, r2; 11-15: s5),
      the clamp entry (      's post). The three ends of the arm use it: the join (r = rc_okZ rc), the failed reset and
      no stream (r = DSL_SKIP). r2 (        ): s6 = SHB, s7 = shadow_of FB, s9 = V + 576, s10 = V, s11 = V + 192 as
      ArmStmtA.arm_regsA fixes them; s10 is no binder (r2's arm_clampQA takes gp tp s0) *)
  Lemma p9_exitA : forall (F : actxA) (RNG0 RNGN : footprint) (m00 mN : mem) (d00 dN : DS) (sN : PStateA) (cN : vmc)
      (LAN LBLN : list ablk3) (errvN : word) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (r KT : Z) (w1 w2 : word) (s0 : word) (FRN : bvmap 5 word) (fcN : bv 32)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNGN -> cells_size fsv = 104%nat ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNGN dN sN mN cN LAN LBLN errvN -> dinv dN ->
    rw_cells psegs mN (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) -> ax_424 X = Z.of_N 9%N ->
    presFA AI F (winArmA F) m00 mN ->
    A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 mN ->
    rw_cells psegs mN (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs mN (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs mN (ac_fr F + 176) [C4 w1] -> rw_cells psegs mN (ac_fr F + 192) [C4 w2] ->
    mf KT d00 dN -> 0 <= KT <= 17 -> 0 <= r < 2 ^ 64 -> frm0 fcN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF psegs RNGN
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 9%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0 (r, dN) sN RNGN)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
               y18 y19 y20 y21 (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) (wz r) (wz (V_A F + 576)) (wz (V_A F))
               (wz (V_A F + 192)) y28 y29 y30 y31)
          FRN (wz A9_segA.A9_TAIL) fcN None mN (seg_rom psegs)).
  Proof.
    (* r2: s6 = SHB, s7, s9 .. s11 stand in the state: the clamp entry's register file (arm_regs8A) fixes them *)
    intros F RNG0 RNGN m00 mN d00 dN sN cN LAN LBLN errvN T X hv sn st h2 fsv r KT w1 w2 s0 FRN fcN
           y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y28 y29 y30 y31
           AOK ESP FP0 FPLE FSV MON DIN FRMN E496 PR00 RESTN S22N S24N CLPN CLBN MFN KT0 RBX FCN.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO). unfold ARM_STACK_A in S1a.   (* r2: ARM_STACK_A is an atom to lia *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (AMB : amem_rng (ac_fr F) 512) by (clear - FWIN AH; unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (SHDs : Z.shiftr (ac_fr F) 3 = ac_fr F / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    pose proof (ASegKitA.frameA_facts (ac_fr F) AMB) as (FB0 & FB1 & SB0 & SB1 & SEP).
    assert (FPN : fpA F RNGN) by (fpAk FPLE; exact FP0).
    pose proof FPN as (FSTKN & FSTKSN & FIMGN & FIMGSN & _ & _ & _ & FFRN & FFRSN).
    pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIN & _).
    (* ==== q9_tail: the two locals go out of scope ==== *)
    eapply (A9_segA.q9_tail FRN fcN (ac_s1 F) (V_A F) (ac_fr F) _ RNGN mN (Z_to_bv 8 4) (Z_to_bv 8 4));
      [ exact AMB | exact MIN | exact S22N | exact S24N
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRSN| unfold shadow_of; lia| unfold shadow_of; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRSN| unfold shadow_of; lia| unfold shadow_of; lia]
      | ].
    intros mX MUX WMX MIX S22x S24x.
    (* ---- the invariant over the two shadow bytes (      's close over the locals' window) ---- *)
    destruct (A_inllwA.minvo_lwA LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full GS_FRAME
                ACI_FILE ACI_BUF F RNGN dN sN mN mX cN LAN LBLN errvN _ AOKs MON MUX WMX MIX) as (MOX & PRNX).
    { unfold A_inllwA.lw_piecesA.
      repeat (apply Forall_cons;
              [cbn [fst snd]; unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF, shadow_of;
               first [left; lia| right; lia]|]).
      apply Forall_nil. }
    assert (MCX : MemInvAc LIB LibRepA.hpA AI glob_shzA F RNGN dN sN mX cN)
      by (apply (proj2 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNGN dN sN mX cN)); exists LAN, LBLN, errvN; exact MOX).
    (* ---- at mX: the frame, the locals' pattern back ---- *)
    assert (RESTX : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 mX).
    { apply (A_inllwA.loc_rest2_lwA F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat mN mX _ AOKs
               ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) MUX); [| exact RESTN].
      repeat (apply Forall_cons;
              [cbn [fst snd]; unfold A_FK_LOC, shadow_of;
               first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia]|]).
      apply Forall_nil. }
    assert (CLPX : rw_cells psegs mX (ac_fr F + 176) [C4 w1]).
    { apply (ShadowKitA.rw_cells_munch psegs _ mN mX _ _ CLPN MUX). intros x Hx. cbn [outside].
      cbn [cells_size csize] in Hx. clear - Hx SEP. repeat split; try exact I; lia. }
    assert (CLBX : rw_cells psegs mX (ac_fr F + 192) [C4 w2]).
    { apply (ShadowKitA.rw_cells_munch psegs _ mN mX _ _ CLBN MUX). intros x Hx. cbn [outside].
      cbn [cells_size csize] in Hx. clear - Hx SEP. repeat split; try exact I; lia. }
    assert (FRMX : rw_cells psegs mX (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv)).
    { apply (A4_ubA.aframe_keep4A F T X hv sn st h2 fsv _ mN mX FSV FRMN MUX WMX).
      cbn [disjoint_from]. unfold SHB. rewrite ?SHDs. clear - FBa FBb S1a S1c AL AH.
      repeat split; try exact I; right; Z.div_mod_to_equations; lia. }
    assert (AKX : afkA F mX).
    { apply (A_inllwA.afk_join2A F mX 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat (-8) (-8) [C4 w1] [C4 w2]
               ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) eq_refl eq_refl eq_refl eq_refl RESTX).
      - replace (ac_fr F + A_FK_LOC + Z.of_nat 144) with (ac_fr F + 176) by (unfold A_FK_LOC; lia). exact CLPX.
      - replace (ac_fr F + A_FK_LOC + Z.of_nat 160) with (ac_fr F + 192) by (unfold A_FK_LOC; lia). exact CLBX.
      - replace (shadow_of (ac_fr F) + 4 + Z.of_nat 18) with (Z.shiftr (ac_fr F) 3 + SHB + 22)
          by (unfold shadow_of; lia). exact S22x.
      - replace (shadow_of (ac_fr F) + 4 + Z.of_nat 20) with (Z.shiftr (ac_fr F) 3 + SHB + 24)
          by (unfold shadow_of; lia). exact S24x. }
    assert (PR00X : presFA AI F (winArmA F) m00 mX)
      by (eapply (A_hsiteA.presFA_transA AI F); [exact PR00| exact PRNX]).
    (* ==== q9_out: the op index back in s4 (r2; 11-15: s5) from the frame word 424 (aflo_cells word 53; 11-15: 62) ;
            the clamp entry (      's post) ==== *)
    pose proof FRMX as FRMXu. unfold aframe_cells in FRMXu.
    assert (C424X : rw_cells psegs mX (ac_s1 F + 424) [C8 (wz (ax_424 X))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 FRMXu)).
    eapply (A9_segA.q9_out FRN fcN (ac_s1 F) (V_A F) (ac_fr F) _ RNGN mX (wz (ax_424 X)));
      [ lia | lia | exact C424X
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTKN| unfold ARM_STACK_A in *; lia| lia] | ].
    rewrite E496.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    change (wz A9_segA.A9_ACCT) with (wz A_tr_tailA.A_T_CLAMP).   (*           r2: 11-15's A9_EXIT = r2's A9_ACCT (+0x5660 = A_T_CLAMP) *)
    refine (A_tr_closeA.arm_clampQ_introA LIB LibRepA.hpA AI glob_shzA F RNG0 RNGN 9%N r
              d00 dN sN T X hv sn st h2
              fsv m00 mX _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RBX _).
    eapply (A_copyTA.endR_of_mfA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA
              F RNG0 RNGN d00 dN sN m00 mX cN T X hv sn st h2 fsv KT);
      [ exact FPLE | exact FPN | exact ESP | exact AOK | exact MCX | exact FRMX | exact AKX
      | exact PR00X | exact DIN | exact MFN
      | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FCN ].
  Qed.

  Lemma p9_joinA : forall (F : actxA) (RNG0 RNG1 : footprint) (m00 mJ : mem) (d00 d3 Dcur : DS) (s1 : PStateA) (cJ : vmc)
      (LAJ LBLJ : list ablk3) (errvJ : word) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (slot : N) (hn1 pv b0 b1 b2 KT : Z) (z1 : zstrm) (ds1 : deflate_state) (jp jb : word) (s0 : word)
      (FR3 : bvmap 5 word) (fcJ : bv 32)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y28 y29 y30 y31 : word),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG1 -> cells_size fsv = 104%nat ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 Dcur s1 mJ cJ LAJ LBLJ errvJ -> dinv Dcur ->
    rw_cells psegs mJ (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv) -> ax_424 X = Z.of_N 9%N ->
    presFA AI F (winArmA F) m00 mJ ->
    A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 mJ ->
    rw_cells psegs mJ (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs mJ (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs mJ (ac_fr F + 176) [C4 jp] -> rw_cells psegs mJ (ac_fr F + 192) [C4 jb] ->
    (slot < 16)%N ->
    nthN slot (d_h Dcur) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} ->
    nthN slot (pws cJ) 0 = pv ->
    (forall e, sd_h Dcur (set_nthN slot (d_h Dcur) e) = sd_h d3 (set_nthN slot (d_h d3) e)) ->
    A_ksiteS.mfA KT d00 d3 -> 0 <= KT <= 16 -> arm_room d00 ->
    0 < pv < 2^64 -> 0 <= hn1 < 2^64 -> 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    (* deflatePrime's two premises on the stream (ZdStmt2A.deflatePrime_stmtA): nothing pending, INIT or GZIP *)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds1 = false ->
     ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    frm0 fcJ ->
    implMDA RNG1 (A9_modelA.p9A_joinM slot hn1 z1 ds1 (Z.to_N b0 mod 18)%N (b1 + 256 * b2) d3) s1
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 9%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0)
      (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F)) y10 y11 y12 y13 y14 y15 y16 y17
               (wz pv) (wz (b0 mod 18)) (wz b1) (wz (b2 * 256)) (wz SHB) (wz (Z.shiftr (ac_fr F) 3 + SHB)) y24
               (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
          FR3 (wz A9_segA.A9_PRIME) fcJ None mJ (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG1 m00 mJ d00 d3 Dcur s1 cJ LAJ LBLJ errvJ T X hv sn st h2 fsv slot hn1 pv b0 b1 b2 KT z1 ds1 jp jb
           s0 FR3 fcJ y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y24 y28 y29 y30 y31
           AOK ESP FP0 FPLE FSV MOJ DIJ FRMJ E496 PR00 RESTJ S22J S24J CLPJ CLBJ SLT NTHJ PWSJ EQD MFT KT0 ROOM
           PVR HN1R B0R B1R B2R PND1 PST1 FCJ.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO). unfold ARM_STACK_A in S1a.   (* r2: ARM_STACK_A is an atom to lia *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (AMB : amem_rng (ac_fr F) 512) by (clear - FWIN AH; unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (SHDs : Z.shiftr (ac_fr F) 3 = ac_fr F / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (SHD : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (IH : AddrA.img_hi <= AddrA.img_hi) by lia.   (*           r2: 11-15's IH is false on r2; kept trivial *)
    pose proof (ASegKitA.frameA_facts (ac_fr F) AMB) as (FB0 & FB1 & SB0 & SB1 & SEP).
    assert (FP1 : fpA F RNG1) by (fpAk FPLE; exact FP0).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & _ & _ & _ & FFR1 & FFRS1).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (BM : 0 <= b0 mod 18 < 18) by (apply Z.mod_pos_bound; lia).
    assert (BITS : Z.of_N (Z.to_N b0 mod 18) = b0 mod 18) by (rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity).
    pose proof MOJ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIJ & _).
    (* ---- r2 (        ): the frame words that hold the locals' addresses, 240 (l1; aflo_cells word 30; 11-15: 232)
            and 200 (l2; word 25; 11-15: 184), and the word 248 (word 31), where the arm keeps the 16-bit value across
            deflatePrime / deflatePending (11-15: in s4) ; the footprints ---- *)
    pose proof FRMJ as FRMJu. unfold aframe_cells in FRMJu.
    assert (C240 : rw_cells psegs mJ (ac_s1 F + 240) [C8 (wz (ac_fr F + 176))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 30 FRMJu)).
    assert (C200 : rw_cells psegs mJ (ac_s1 F + 200) [C8 (wz (ac_fr F + 192))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 25 FRMJu)).
    pose proof (ASegKitA.c8_cb8S psegs mJ (ac_s1 F + 248) (wz (ax_248 X))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FRMJu))) as C248.
    assert (R240 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 240) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    assert (R200 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 200) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    assert (R248 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 248) 8)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    assert (RL1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 176) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RL2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 192) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (shadow_of (ac_fr F)) 64)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS1| lia| lia]).
    (* ==== q9_prime: the 16-bit value into the frame word 248 ; the two locals zeroed ; deflatePrime's entry ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A9_segA.q9_prime FR3 fcJ (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 mJ pv b1 b2 (wz (b0 mod 18)) jp jb _);
      [ lia | exact B1R | exact B2R | exact AMB | lia | lia | clear - FBb S1a S1c; lia | exact MIJ | exact C240 | exact C200
      | exact C248 | exact CLPJ | exact CLBJ | exact R240 | exact R200 | exact R248 | exact RL1 | exact RL2 | ].
    intros mK MUK WMK MIK C248K CLPK CLBK.
    replace (b2 * 256 + b1) with (b1 + 256 * b2) in C248K by (clear; lia).
    (* ---- r2 (        ): ONE close over the store set (the frame word 248, the two locals), as A_locCallA.pend_locA
            closes its call's set: the frame with the new scratch word (AFrameWA.aframe_setsA), the stack
            (AFrameWA.stk_frame_wA), the other invariant facts apart from the set, then A_inllwA.minvo_close_armLA ---- *)
    set (X' := AFrameWA.ascr_set248 X (b1 + 256 * b2)).
    assert (E424' : ax_424 X' = Z.of_N 9%N) by exact E496.
    pose proof MOJ as (VJ & RELJ & WFJ & CHJ & SCRJ & HPJ & LRJ & AEFJ & SOJ & PAYJ & CFGJ & IB1J & IB2J & IB3J & ERRJ
                       & SPCJ & MIJ0 & STKJ & AUXJ & RTJ & SZSJ & SWJ & SZVJ & GSJ & VHJ & PENJ).
    fold (LBa F LAJ LBLJ) in HPJ.
    assert (DJK : forall A n, (A + n <= ac_s1 F + 248 \/ ac_s1 F + 256 <= A) ->
                  (A + n <= ac_fr F + 176 \/ ac_fr F + 180 <= A) -> (A + n <= ac_fr F + 192 \/ ac_fr F + 196 <= A) ->
                  disjoint_from [(ac_s1 F + 248, ac_s1 F + 256); (ac_fr F + 176, ac_fr F + 180);
                                 (ac_fr F + 192, ac_fr F + 196)] A n).
    { intros A n H1 H2 H3. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (FRMK : rw_cells psegs mK (ac_s1 F) (aframe_cells (ac_fr F) T X' hv sn st h2 fsv)).
    { apply (AFrameWA.aframe_setsA F T X X' hv sn st h2 fsv _ mJ mK [(31%nat, b1 + 256 * b2)] FSV FRMJ MUK WMK).
      - constructor; [cbn; tauto| constructor].
      - apply Forall_cons; [cbn [fst snd]; split; [lia| exact C248K]| apply Forall_nil].
      - intros i Hi NI. cbn [map fst In] in NI. assert (NE : i <> 31%nat) by (intros ->; apply NI; left; reflexivity).
        apply DJK; clear - Hi NE FBa FBb S1a S1c; lia.
      - apply DJK; clear - FBa FBb S1a S1c; lia.
      - reflexivity. }
    assert (STK : stk psegs mK (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T X' hv sn st h2 fsv _ mJ mK FSV ESP ltac:(clear - S1a; lia) STKJ MUK WMK);
        [| exact FRMK].
      apply DJK; clear - FBa FBb S1a S1c AL; lia. }
    assert (SOK0 : stdout_file mK (psa_so s1)).
    { eapply (A_hsiteA.stdout_file_munchA _ mJ mK); [exact SOJ| exact MUK| exact WMK| |];
        apply DJK; clear - FWIN FBa FBb S1a S1c AL AH; lia. }
    assert (SZK : stk_shz0 psegs mK (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in SZSJ |- *. eapply bytes_at_transport; [exact SZSJ| exact MUK|].
      rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia). rewrite shadow_of_div.
      apply DJK; unfold ARM_STACK_A, SHB in *; clear - FWIN AL AH ALO ALS AAB AB47 A32 ESPn S1a S1c;
        Z.div_mod_to_equations; lia. }
    assert (BFJ : forall b, In b (ac_lb F ++ LAJ ++ LBLJ) ->
                  (ab3_addr b + ab3_size b <= ac_fr F
                   \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b)
                  /\ ((AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2147446784)
                      \/ (17594333495296 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP))).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPJ
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F LAJ LBLJ mJ _ HPJ Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      unfold ab3_addr, ab3_size in R1, R2, R3 |- *. cbn in D, R1, R2, R3 |- *. clear - D R1. split; [lia| exact R1]. }
    assert (SCRK0 : scratch_okA mK Dcur LAJ).
    { eapply (A_hsiteA.scratch_okA_munchA _ mJ mK Dcur Dcur LAJ); [exact SCRJ| reflexivity| exact MUK| exact WMK| | | | |].
      1-4: apply DJK; clear - FWIN FBa FBb S1a S1c AL; lia.
      intros b Hb.
      destruct (BFJ b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (DBF & BBK).
      apply DJK; clear - DBF BBK FS S1c S1a AL; lia. }
    assert (VK0 : VAT psegs mK (V_A F) cJ).
    { unfold VAT in VJ |- *. eapply rw_cells_transport; [exact VJ| exact MUK| exact WMK|]. rewrite vcells_size.
      apply DJK; unfold V_A, A_V_OFF, VSIZE; clear - FBa FBb S1a S1c VLO; lia. }
    assert (WAK : warmLA F [(ac_s1 F + 248, ac_s1 F + 256); (ac_fr F + 176, ac_fr F + 180);
                            (ac_fr F + 192, ac_fr F + 196)] []).
    { apply warmLA_cons_stk; [unfold ARM_STACK_A in *; clear - S1a; lia| clear - ESPn; lia|].
      apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_nil. }
    assert (SIK : scr_ivsA LAJ []) by (intros iv []).
    assert (MOK : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 Dcur s1 mK cJ LAJ LBLJ errvJ).
    { apply (A_inllwA.minvo_close_armLA LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full
               GS_FRAME ACI_FILE ACI_BUF F RNG1 Dcur Dcur s1 s1 mJ mK _ [] cJ cJ LAJ LBLJ errvJ MOJ AOKs MUK WMK WAK SIK);
        [ exact MIK | exact STK | exact SOK0 | reflexivity | exact SZK | exact SCRK0 | exact VK0 | exact RELJ | exact WFJ
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (PRJK : presFA AI F (winArmA F) mJ mK)
      by exact (A_minvA.presF_armLA AI F RNG1 s1 LAJ LBLJ mJ mK _ [] HPJ AOKs MUK WMK WAK SIK).
    (* ---- what the stores kept: the rest of the locals, the two shadow bytes ---- *)
    assert (KXK : forall a, (ac_fr F + 32 <= a < ac_fr F + 480 /\ ~ (ac_fr F + 176 <= a < ac_fr F + 176 + 4)
                             /\ ~ (ac_fr F + 192 <= a < ac_fr F + 192 + 4))
                            \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 -> mK (Mem.wa a) = mJ (Mem.wa a)).
    { intros a Ha. apply MUK.
      rewrite Mem.wa_unsigned by (rewrite SHD in Ha; unfold SHB in Ha; clear - Ha FBa FBb AH; Z.div_mod_to_equations; lia).
      cbn [outside]. rewrite SHD in Ha. unfold SHB in Ha. clear - Ha FWIN FBa FBb S1a S1c AL AH.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (RESTK : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 mK) by exact (rest_ride9 (ac_fr F) mJ mK KXK RESTJ).
    assert (S22K : rw_cells psegs mK (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)]).
    { apply (ShadowKitA.rw_cells_munch psegs _ mJ mK _ _ S22J MUK). intros x Hx. cbn [outside].
      cbn [cells_size csize] in Hx. rewrite SHDs in Hx. unfold SHB in Hx.
      clear - Hx SEP FWIN FBa FBb S1a S1c AL AH. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (S24K : rw_cells psegs mK (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)]).
    { apply (ShadowKitA.rw_cells_munch psegs _ mJ mK _ _ S24J MUK). intros x Hx. cbn [outside].
      cbn [cells_size csize] in Hx. rewrite SHDs in Hx. unfold SHB in Hx.
      clear - Hx SEP FWIN FBa FBb S1a S1c AL AH. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* ==== deflatePrime(s, bits, value) (PRIME): the stream's facts at mK (      's A8_tailA.a8A_callpreA) ==== *)
    pose proof MOK as (VK & RELK & WFK & CHK & SCRK & HPK & LRK & AEFK & SOK & PAYK & CFGK & IB1K & IB2K & IB3K & ERRK
                       & SPCK & MIK' & STKK & AUXK & RTK & SZSK & SWK & SZVK & GSK & VHK & PENK).
    fold (LBa F LAJ LBLJ) in HPK.
    destruct LRK as (HAK & LXK).
    pose proof LXK as (_ & _ & _ & _ & _ & _ & HLK & _).
    pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG1 Dcur s1 mK cJ LAJ LBLJ errvJ HAK slot z1 ds1 hn1 pv
                  (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.PRIME_STACK_A
                  (wz A9_segA.A9_RET_PRIME) fcJ AOKs FP1 MOK LXK SLT NTHJ PWSJ
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.PRIME_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.PRIME_STACK_A;
                        clear - ESPn; lia)
                  ltac:(clear - ESPn; lia)
                  ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FCJ)
      as (SRK & ZPK & SAK & ZFK).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds1 (b0 mod 18) (b1 + 256 * b2))
      as [ds2 rc0] eqn:EPR.
    replace (b2 * 256 + b1) with (b1 + 256 * b2) by (clear; lia).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (PRIME RNG1 (bmapA (d_blocks Dcur) LBLJ) HAK mK FR3 fcJ) with (lo := ac_lo F) (pv := pv) (z := z1)
        (ds := ds1) (bits := b0 mod 18) (value := b1 + 256 * b2);
        [ exact SRK | exact ZPK | exact SAK | exact ZFK | clear - BM; lia | clear - B1R B2R; lia | exact PND1
        | exact PST1 ]. }
    cbv beta. intros ms9 PO9. rewrite EPR in PO9. cbv beta iota in PO9.
    destruct PO9 as (t0p & t1p & t2p & a1p & a2p & a3p & a4p & a5p & a6p & a7p & t3p & t4p & t5p & t6p & fc9 & m9
                     & -> & FRM9 & RCR9 & MUK9 & WMK9 & MI9 & RT9 & ST9 & SZ9 & SREP9).
    rewrite (unsigned_lit (ac_s1 F)) in MUK9, ST9 by (clear - S1b S1d; lia).
    set (LK := bmapA (d_blocks Dcur) LBLJ) in *.
    (* ---- the call's write set: the stream's blocks, the free stack below s1 ---- *)
    assert (BLKK : forall b blk, In b (def_blksA ds1) -> LK b = Some blk -> In blk LBLJ)
      by (intros b blk _ E; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)).
    assert (FWP : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileS.strm_XA LK pv ds1 a)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds1))).
    { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. right. exists b, blk. cbn [fst snd] in Ha.
      split; [exact Hb|]. split; [exact E| exact Ha]. }
    assert (FWBP : Forall (fun iv : Z * Z => exists b, In b (LAJ ++ LBLJ) /\ ab3_addr b <= fst iv
                                             /\ snd iv <= ab3_addr b + ab3_size b)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds1))).
    { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. exists blk.
      split; [apply in_or_app; right; exact (BLKK b blk Hb E)| cbn [fst snd]; lia]. }
    assert (FWLP : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrA.img_hi <= fst iv)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA LK (def_blksA ds1))).
    { apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
      pose proof (blkA_range AI _ _ _ F LAJ LBLJ mK blk HPK
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLKK b blk Hb E))) as (Xa & _ & Xb).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in Xa. clear - Xa Xb. lia. }
    pose proof (A8_tailA.call_frame_okA AI F RNG1 s1 LAJ LBLJ mK m9 _ _ (ac_s1 F) AOKs HPK MUK9 WMK9 FWP
                  ltac:(clear - ESPn; lia)) as ZPC9.
    pose proof (A8_tailA.call_heapA AI F RNG1 s1 LAJ LBLJ mK m9 _ (ac_s1 F) AOKs HPK MUK9 WMK9 FWBP
                  ltac:(clear - S1a ESPn; lia)) as HP9.
    assert (AEF9 : aef_cells psegs PAEF_BLOCK PAEF_EXT m9 Dcur).
    { eapply (ATopKitA.aef_cells_munchNA _ mK m9 Dcur AEFK MUK9 WMK9).
      apply Forall_app. split; [eapply Forall_impl; [| exact FWLP]; intros iv Xa; exact (proj2 Xa)|].
      constructor; [cbn [fst snd]; clear - S1c FBa FBb IH; lia| constructor]. }
    (* ---- the slot re-filed at its name (REFILE) ---- *)
    destruct (REFILE F RNG1 Dcur s1 mK m9 cJ LAJ LBLJ errvJ HAK slot z1 z1 ds1 ds2 hn1 hn1 pv (ac_s1 F)
                AOKs MOK LXK DIJ SLT NTHJ PWSJ ltac:(clear - S1a; lia) ltac:(clear - ESPn; lia)
                ZPC9 HP9 AEF9 MI9 RT9 ST9 SREP9
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.A9_lem.dprime_blks14 _ _ _ _ _ EPR)
                (or_introl (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.A9_lem.dprime_gzhead14 _ _ _ _ _ EPR)))
      as (MO9p & PRK9 & DI9 & LX9).
    { intros Dh. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.dho_hpk _ _ ds1 ds2); [| exact Dh].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.A_deffU.hpk_prime14 ds1 (b0 mod 18) (b1 + 256 * b2)) as Xh.
      rewrite EPR in Xh. exact Xh. }
    set (Dp := A_refileS.refile_dA Dcur slot z1 ds2 hn1) in *.
    assert (MO9 : MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 Dp s1 m9 cJ LAJ LBLJ errvJ) by exact MO9p.
    clear MO9p.
    (* ---- what the call kept: target_run's frame, the locals (outside V's window) ---- *)
    assert (FRM9c : rw_cells psegs m9 (ac_s1 F) (aframe_cells (ac_fr F) T X' hv sn st h2 fsv)).
    { apply (A4_ubA.aframe_keep4A F T X' hv sn st h2 fsv _ mK m9 FSV FRMK MUK9 WMK9).
      apply A8_axA.disjoint_from_ForallA. apply Forall_app. split.
      - eapply Forall_impl; [| exact FWLP]. intros iv (Xa & Xb). right. clear - Xa S1a S1c. lia.
      - constructor; [cbn [fst snd]; right; lia| constructor]. }
    assert (RESTp : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 m9)
      by exact (A_inllwA.loc_rest2_keepVA AI F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat mK m9 AOKs
                  ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) PRK9 RESTK).
    assert (S22p : rw_cells psegs m9 (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)]).
    { apply (A_inllwA.lw_keepVA AI F mK m9 _ _ AOKs PRK9 S22K). right.
      unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
    assert (S24p : rw_cells psegs m9 (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)]).
    { apply (A_inllwA.lw_keepVA AI F mK m9 _ _ AOKs PRK9 S24K). right.
      unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
    assert (CLPp : rw_cells psegs m9 (ac_fr F + 176) [C4 (wz 0)]).
    { apply (A_inllwA.lw_keepVA AI F mK m9 _ _ AOKs PRK9 CLPK). left.
      unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
    assert (CLBp : rw_cells psegs m9 (ac_fr F + 192) [C4 (wz 0)]).
    { apply (A_inllwA.lw_keepVA AI F mK m9 _ _ AOKs PRK9 CLBK). left.
      unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
    assert (PR00p : presFA AI F (winArmA F) m00 m9).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR00|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PRJK|].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRK9| exact WVA]. }
    assert (NTHp : nthN slot (d_h Dp) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    { unfold Dp, A_refileS.refile_dA. rewrite A_hsiteA.d_h_sd_hA. apply A_hsiteA.nthN_set_nthN_sameA.
      rewrite HLK. lia. }
    (* ==== q9_primed: s5 = rc ; the second deflatePending's entry ==== *)
    eapply (A9_segA.q9_primed FR3 fc9 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m9 pv (wz rc0) (wz (ac_fr F + 176))
              (wz (ac_fr F + 192))).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== deflatePending(s, &l1, &l2) at the re-filed D-state (A_locCallA.pend_locA ; the model rides) ==== *)
    set (MM := A9_modelA.p9A_joinM slot hn1 z1 ds1 (Z.to_N b0 mod 18)%N (b1 + 256 * b2) d3).
    assert (U22 : u8ro psegs m9 (shadow_of (ac_fr F) + 22) [Z_to_bv 8 4]).
    { pose proof S22p as [[_ B22] _]. cbn [cells_bytes cbytes] in B22. rewrite app_nil_r in B22. exact B22. }
    assert (U24 : u8ro psegs m9 (shadow_of (ac_fr F) + 24) [Z_to_bv 8 4]).
    { pose proof S24p as [[_ B24] _]. cbn [cells_bytes cbytes] in B24. rewrite app_nil_r in B24. exact B24. }
    assert (MAP9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m9 (shadow_of (ac_fr F) + 4) 56)
      by (apply (shmap9 (ac_fr F) m9 _ _ ltac:(rewrite SHD; unfold SHB; clear - FBa IH; Z.div_mod_to_equations; lia)
                   RESTp S22p S24p)).
    assert (RLP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 8 * 22) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RLB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 8 * 24) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    eapply (A_locCallA.pend_locA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF PEND (fun _ : DS => MM)
              F RNG1 m9 Dp s1 cJ LAJ LBLJ errvJ (aframe_cells (ac_fr F) T X' hv sn st h2 fsv) slot hn1 pv
              (ac_fr F + 176) (ac_fr F + 192) A9_segA.A9_RET_PEND2 z1 ds2 (wz 0) (wz 0) _ FR3 fc9);
      [ exact MO9 | exact FRM9c
      | rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X' hv sn st h2 fsv FSV); clear - ESPn; lia
      | exact AOK | exact ESP | exact FP1 | lia | lia | lia
      | clear - FR32; Z.div_mod_to_equations; lia | clear - FR32; Z.div_mod_to_equations; lia
      | exact CLPp | exact CLBp
      | exact (A11_topCA.loc_slice11 RNG1 m9 (ac_fr F) 22 FR32 AMB ltac:(lia) eq_refl U22 MAP9 RLP RSH)
      | exact (A11_topCA.loc_slice11 RNG1 m9 (ac_fr F) 24 FR32 AMB ltac:(lia) eq_refl U24 MAP9 RLB RSH)
      | exact SLT | exact NTHp | exact PWSJ | exact PVR
      | unfold A9_segA.A9_RET_PEND2; cbn; lia | vm_compute; reflexivity | exact FRM9 | ].
    intros mQ prc2 pend2 pb2 LAq LBLq errvq fcQ t0q t1q t2q a1q a2q a3q a4q a5q a6q a7q t3q t4q t5q t6q
           EPD2 MOQ FRMQ PR9Q KXQ CLPQ CLBQ PRCR PDR2 PBR2 FCQ.
    cbv beta.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A9_dlemA.pend_cells ds2 prc2 pend2 pb2 EPD2) as [PCe2 BCe2].
    rewrite PCe2 in CLPQ. rewrite BCe2 in CLBQ.
    assert (RESTQ : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 mQ) by exact (rest_ride9 (ac_fr F) m9 mQ KXQ RESTp).
    assert (S22Q : rw_cells psegs mQ (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)])
      by (apply (A11_topCA.sh_ride11 (ac_fr F) m9 mQ _ 22 ltac:(intros a Ha; apply KXQ; right; lia) S22p)).
    assert (S24Q : rw_cells psegs mQ (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)])
      by (apply (A11_topCA.sh_ride11 (ac_fr F) m9 mQ _ 24 ltac:(intros a Ha; apply KXQ; right; lia) S24p)).
    (* ==== q9_pend2: the note's registers ; r2 (        ): the value from the frame word 248 (word 31 of X') ==== *)
    pose proof (AFrameWA.aframe_wordA F T X' hv sn st h2 fsv mQ 31 ltac:(lia) FRMQ) as C248Q.
    apply A_zallocA.implMDA_prefix.
    eapply (A9_segA.q9_pend2 FR3 fcQ (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 mQ pend2 pb2 (b1 + 256 * b2) (wz (b0 mod 18))
              (wz rc0));
      [ exact AMB | lia | lia | exact PDR2 | exact PBR2 | clear - B1R B2R; lia | exact CLPQ | exact CLBQ | exact C248Q
      | exact RL1 | exact RL2 | exact R248 | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ---- the re-filed D-state is the model's D-state after its store ; the meter ---- *)
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    assert (EDp : Dp = sd_h d3 (set_nthN slot (d_h d3) e2)) by exact (EQD e2).
    pose proof (ATopKitA.mf_of_mfA _ _ _ MFT) as MF3.
    assert (MFp : mf KT d00 Dp).
    { replace KT with (KT + 0) by lia. rewrite EDp.
      eapply mf_trans; [exact MF3| exact (ArmKitM2A.hstore_mf0 _ _ _ _ MF3)| lia| lia]. }
    pose proof (mf_pcfe _ _ _ MFp) as PCp.
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (OB : d_out_bytes Dp + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MFp) as Xa; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; clear - Xa RM3 KT0; lia).
    set (line := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A9_dlemA.dprime_line (b0 mod 18) (b1 + 256 * b2) rc0 pend2 pb2).
    assert (LL : 1 <= zlength line <= 239)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A9_dlemA.dprime_line_len _ _ _ _ _).
    (* ==== the model: deflatePrime and deflatePending as the machine ran them ; the handle stored back ==== *)
    subst MM. unfold A9_modelA.p9A_joinM. cbv beta zeta. rewrite BITS, EPR. cbv beta iota zeta. rewrite EPD2.
    cbv beta iota zeta.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta. fold e2. rewrite <- EDp.
    (* ==== dsl_note(V, "def_prime bits=%d val=%d rc=%d pend=%u pbits=%d\n", ..) (NSITE) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG1 Dp s1 mQ cJ LAq LBLq errvq ZF_def_prime_bits line
                [PA_i (b0 mod 18); PA_i (b1 + 256 * b2); PA_i rc0; PA_u pend2; PA_i pb2]
                A9_segA.A_FMT_def_prime9 (ac_s1 F) []).
      - exact AOKs.
      - exact FP1.
      - exact MOQ.
      - exact SMF0.
      - exact SMF3.
      - unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil. clear - S1b S1d. lia.
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [apply A8_tailA.arg_iA; [clear - BM; lia| reflexivity]|].
        split; [apply A8_tailA.arg_iA; [clear - B1R B2R; lia| reflexivity]|].
        split; [apply A8_tailA.arg_iA; [exact RCR9| reflexivity]|].
        split; [split; [lia| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A9_dlemA.sx32_u32_low; lia]|].
        split; [apply A8_tailA.arg_iA; [exact PBR2| reflexivity]| exact I].
      - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A9_dlemA.dprime_line_renders;
          [clear - BM; lia| clear - B1R B2R; lia| exact RCR9| exact PDR2| exact PBR2].
      - vm_compute. reflexivity.
      - exact LL.
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A9_dlemA.dprime_line_bytes _ _ _ _ _).
      - exact OB.
      - exact FCQ. }
    cbv beta. intros [uN dN0] sN RNGN msN (FPLEN & PON).
    destruct PON as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FRN & fcN & mN & ->
                     & FCN & EDN & MON & PRQN & MUQN & WMQN & KPN).
    cbn [snd] in EDN. subst dN0. cbn [fst snd].
    set (dN := A_nsiteS.vnote_dA true line Dp) in *.
    pose proof MON as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MIN & _).
    assert (FPN : fpA F RNGN) by (fpAk FPLEN; exact FP1).
    pose proof FPN as (FSTKN & FSTKSN & FIMGN & FIMGSN & _ & _ & _ & FFRN & FFRSN).
    (* ---- at mN: the frame (the note keeps every byte at or above its sp), the locals (outside V's window) ---- *)
    assert (FRMN : rw_cells psegs mN (ac_s1 F) (aframe_cells (ac_fr F) T X' hv sn st h2 fsv))
      by exact (ATopKitA.keep_cells20 mQ mN (ac_s1 F) (ac_s1 F) _ ltac:(lia) ltac:(lia) KPN FRMQ).
    assert (RESTN : A_inllwA.loc_rest2A (ac_fr F) 144 4 18 160 4 20 mN)
      by exact (A_inllwA.loc_rest2_keepVA AI F 144%nat 4%nat 18%nat 160%nat 4%nat 20%nat mQ mN AOKs
                  ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) PRQN RESTQ).
    assert (S22N : rw_cells psegs mN (Z.shiftr (ac_fr F) 3 + SHB + 22) [C1 (Z_to_bv 8 4)]).
    { apply (A_inllwA.lw_keepVA AI F mQ mN _ _ AOKs PRQN S22Q). right.
      unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
    assert (S24N : rw_cells psegs mN (Z.shiftr (ac_fr F) 3 + SHB + 24) [C1 (Z_to_bv 8 4)]).
    { apply (A_inllwA.lw_keepVA AI F mQ mN _ _ AOKs PRQN S24Q). right.
      unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
    assert (CLPN : rw_cells psegs mN (ac_fr F + 176) [C4 (wz pend2)]).
    { apply (A_inllwA.lw_keepVA AI F mQ mN _ _ AOKs PRQN CLPQ). left.
      unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
    assert (CLBN : rw_cells psegs mN (ac_fr F + 192) [C4 (wz pb2)]).
    { apply (A_inllwA.lw_keepVA AI F mQ mN _ _ AOKs PRQN CLBQ). left.
      unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
    assert (PR00N : presFA AI F (winArmA F) m00 mN).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR00p|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR9Q|].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRQN| exact WVA]. }
    (* ---- the model frame: KT + 1 notes ---- *)
    assert (MFN : mf (KT + 1) d00 dN)
      by (eapply mf_trans; [exact MFp| exact (ArmKit25A.vnote_d_mf true line Dp (proj2 LL) PCp)| lia| lia]).
    assert (DIN : dinv dN) by exact (ArmKit25A.vnote_d_dinv true line Dp (proj2 LL) OB DI9).
    assert (RBX : 0 <= rc_okZ rc0 < 2 ^ 64)
      by (unfold rc_okZ, DSL_OK, DSL_LIBERR; destruct (rc0 =? Z_OK); lia).
    (* ==== q9_noted: s8 = (rc != 0) (r2; 11-15: s6) ; then the arm's exit (p9_exitA) at the frame X' ==== *)
    apply A_zallocA.implMDA_retD.
    eapply (A9_segA.q9_noted FRN fcN (ac_s1 F) (V_A F) (ac_fr F) _ RNGN mN rc0); [exact RCR9|].
    change (if rc0 =? 0 then 0 else 1) with (rc_okZ rc0).
    eapply (p9_exitA F RNG0 RNGN m00 mN d00 dN sN _ LAq LBLq errvq T X' hv sn st h2 fsv (rc_okZ rc0) (KT + 1)
              (wz pend2) (wz pb2) s0 FRN fcN);
      [ exact AOK | exact ESP | exact FP0 | fptr; [exact FPLE| exact FPLEN] | exact FSV | exact MON | exact DIN
      | exact FRMN | exact E424' | exact PR00N | exact RESTN | exact S22N | exact S24N | exact CLPN | exact CLBN
      | exact MFN | lia | exact RBX | exact FCN ].
  Qed.
End P9J.
