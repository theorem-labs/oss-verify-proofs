(*                      (                                     ;                    layout): ROUTE KIT
   D17b/DUAU/Tr2/Sp/A2_tailAU.v, the TAIL of arm 2's CALL site, FRESH in the shape of          's ASan A_A02_tail.a2A_tailA:
   from the join target_run+0x2ac8 the note (Sites.note_siteA_r2), on rc = Z_OK and dlen' <= 16384 the report
   (Sites.report_siteGP_r2) and keep at K_RAW (Sp.A_ksiteS.keep_siteA_stmt), then Sp.A2_tailAUe.a2_endA. Section
   hypothesis HEAPFK (a live heap block lies apart from the fake region) is          's ASan A_A02_tail one (the
   concrete allocator: ARepExt.AHEAP_P_hb_fake). At the RA-1 instance LIB / LibRepA.hpA. Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts Printf_zlines12 Printf_lines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_hsiteA A_zallocA A_ksiteS A_ksiteA A1_fkwA AFpZoneA
  A_rsiteA ArmTopKitA ASpKitW RelroLawsA A_sitesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 a2A_call_stmtA_r2 note_siteA_r2 report_siteGP_r2
  acct_post_r2 acct_tailK_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_walk AU_A21_libF AU_A21_lib AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require A2_modelA ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A2_tailAUe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation CB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB.
#[local] Abbreviation C8 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8.
#[local] Abbreviation C1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C1.
#[local] Abbreviation cells_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size.
Local Notation wz z := (Z_to_bv 64 z).
Module WK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_walk.
Module PR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.
Module LW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module AP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.
Module NS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.
Module RS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.report_siteGP_r2.
Module T1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A2_tailAUe.
Module PM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.
Ltac zl2t := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.

(** an empty slice at a granule start whose first granule is addressable: its shadow fact from the 8-byte one *)
Lemma shz_empty_of8A : forall (m : mem) P, 0 < P -> P mod 8 = 0 -> shz psegs m P 8 -> shz psegs m P 0.
Proof.
  intros m P P0 P8 (r & LO & U). exists r. split.
  - destruct LO as [LO|LO]; [left; exact LO| right; split; [lia|]]. exfalso. destruct LO as [LR LO].
    clear - P8 LO LR. Z.div_mod_to_equations. lia.
  - unfold shz_bytes in *. replace (Nat.pred (nshz P 0)) with (Nat.pred (nshz P 8)); [exact U|].
    unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 8 - 1) / 8) with (P / 8) by (clear - P8; Z.div_mod_to_equations; lia).
    replace ((P + 0 - 1) / 8) with (P / 8 - 1) by (clear - P0 P8; Z.div_mod_to_equations; lia).
    replace (P / 8 - P / 8 + 1) with 1 by lia. replace (P / 8 - 1 - P / 8 + 1) with 0 by lia. reflexivity.
Qed.

Section A2TailAU2.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation HBa p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).

  (** the allocator law of          's ASan A_A02_tail (      's A1_tailA): a live heap block lies apart from the fake
      region (the concrete allocator: ARepExt.AHEAP_P_hb_fake) *)
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m -> In (HBa p A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (** the slice of sc_out's block from its payload: shadow facts and footprint for dsl_report, any length *)
  Lemma out_sliceA : forall L RNG st LB (m : mem) p A len, AHEAPa L RNG st LB m -> In (HBa p A 16400) LB -> 0 <= len <= 16384 ->
    shz psegs m (A + 16) len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (A + 16) len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of (A + 16)) (Z.of_nat (nshz (A + 16) len)).
  Proof.
    intros L RNG st LB m p A len HA IN LR.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (KQ & (BK & B0 & BT & BM) & BRNG & BSRNG & _).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    split; [| split].
    - destruct (Z.eq_dec len 0) as [->|NZ].
      + apply shz_empty_of8A; [lia| clear - BM; Z.div_mod_to_equations; lia|].
        exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG st LB m p A 16400 (A + 16) 8 HA IN
                        ltac:(lia) ltac:(lia) ltac:(lia))).
      + exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG st LB m p A 16400 (A + 16) len HA IN
                        ltac:(lia) ltac:(lia) ltac:(lia))).
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BRNG| lia| lia].
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BSRNG| |].
      + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of, !A_minvA.shadow_of_div.
        clear - BK IMG0 BM. Z.div_mod_to_equations. lia.
      + rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shad_shadow_of, !A_minvA.shadow_of_div.
        unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - BK IMG0 BM LR; Z.div_mod_to_equations; lia).
        clear - BK IMG0 BM LR. Z.div_mod_to_equations. lia.
  Qed.

  (** after a note-shaped site (note, report): the opened invariant again, sc_out's block found again in the new list by
      its cell, the cell and the output kept (outside the note's write set: HEAPFK), the tail's bundle *)
  Lemma after_noteA : forall F RNG RNG' (d d' : DS) s s' (m m' : mem) c c' LA LBL errv p2 A2 (out : list Z) dl u,
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= 2^47 ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv -> In (p2, A2, 16400) LA ->
    rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [C8 (wz (A2 + 16))] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A2 + 16) (to_bytes out) -> zlength out <= 16384 ->
    T1.tbA F m dl u ->
    MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m' c' -> presFA AI F (winVA F) m m' ->
    munch (NS.noteWA F (ac_s1 F)) m m' -> wmono psegs m m' ->
    exists LA' LBL' errv' p2', MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m' c' LA' LBL' errv' /\ In (p2', A2, 16400) LA'
      /\ rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [C8 (wz (A2 + 16))]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' (A2 + 16) (to_bytes out) /\ T1.tbA F m' dl u.
  Proof.
    intros F RNG RNG' d d' s s' m m' c c' LA LBL errv p2 A2 out dl u AOK ESP TOP MO IN2 SCO OUTB OUTL TB MC' PR MU WM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP' & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). unfold A_V_OFF, A_V_SIZE in VSZ.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HP IN2B)
      as (_ & (B2K & _ & B2T & _) & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B2K.
    pose proof (HEAPFK _ _ _ _ _ _ _ _ HP IN2B) as FK2.
    assert (INFB : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cf) (ac_fr F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)) (LBa F LA LBL))
      by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN2B INFB
                  ltac:(discriminate)) as D2F.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D2F.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKL1.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    assert (OLe : Z.of_nat (length out) <= 16384) by (zl2t; lia).
    pose proof (FKA _ INF) as BKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKF.
    assert (SCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi)
      by (unfold Z.le; vm_compute; discriminate).
    assert (RSI : RSTDOUT + 232 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi
                  /\ RSTDOUT_BUF + 1024 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi)
      by (split; unfold Z.le; vm_compute; discriminate).
    (* the cell and the output outside the note's write set *)
    assert (SCO' : rw_cells psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [C8 (wz (A2 + 16))]).
    { eapply rw_cells_transport; [exact SCO| exact MU| exact WM|].
      unfold NS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ. cbn [disjoint_from cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
      rewrite !A_minvA.shadow_of_div. unfold SHB, V_A, A_V_OFF in *.
      clear - FKL1 IMG0 AL ALO ALS ESP BKF SCI VSZ. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (OUT' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m' (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OUTB| exact MU|]. unfold to_bytes; rewrite length_map.
      unfold NS.noteWA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *. cbn [disjoint_from].
      rewrite !A_minvA.shadow_of_div. unfold SHB, V_A, A_V_OFF in *.
      clear - FK2 B2K B2T OLe D2F FKL1 FKL2 IMG0 AL AH ALO ALS AAB AB47 ESP VSZ BKF RSI. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    (* the new opened invariant and sc_out's block in its list *)
    destruct (proj1 (A_minvA.MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG' d' s' m' c') MC') as (LA' & LBL' & errv' & MO').
    pose proof MO' as (_ & _ & _ & _ & SCR' & HP' & _).
    destruct SCR' as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA' & _ & COUT' & _).
    fold (LBa F LA' LBL') in HP'.
    assert (IN2' : In (q2, B2, 16400) LA') by (rewrite ELA'; apply in_or_app; right; cbn; tauto).
    assert (IN2L' : In (q2, B2, 16400) (ac_lb F ++ LA' ++ LBL')) by (apply in_or_app; right; apply in_or_app; left; exact IN2').
    pose proof (In_LBa_l F LA' LBL' _ IN2L') as IN2B'. unfold to_ablock in IN2B'. cbn [fst snd] in IN2B'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP' IN2B')
      as (B20 & _ & B2T').
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in B20, B2T'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B20.
    pose proof (A_hsiteA.rw_cells_C8_eqHA m' _ _ _ SCO' COUT') as EW.
    apply (f_equal bv_unsigned) in EW.
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit in EW by lia.
    assert (EB : B2 = A2) by lia. subst B2.
    exists LA', LBL', errv', q2.
    split; [exact MO'|]. split; [exact IN2'|]. split; [exact SCO'|]. split; [exact OUT'|].
    eapply T1.tbA_presFA; [exact AOK| exact ESP| exact TOP| exact PR| exact TB].
  Qed.

  (* ===================================================================== *)
  (** the sites and the laws of part 1 *)
  (* ===================================================================== *)
  Hypothesis LAWS : LW.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis LRF : AP.lr_frame_lawA LIB.
  Hypothesis LRV : AP.lr_vm_lawA LIB.
  Hypothesis ACCT : AP.acct_post_clamp_r2A_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis NOTE : NS.note_siteA_r2_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis REPORT : RS.report_siteGP_r2_stmt LIB LibRepA.hpA AI glob_shzA.
  Hypothesis KEEP : A_ksiteS.keep_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.

  Lemma rc_mod32A : forall rcv, bv_unsigned (wz rcv) mod 2^32 = rcv mod 2^32.
  Proof.
    intros rcv. rewrite Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
    assert (E : rcv = rcv mod 2^64 + (2^32 * (rcv / 2^64)) * 2^32)
      by (pose proof (Z.div_mod rcv (2^64) ltac:(lia)); lia).
    rewrite E at 2. rewrite Z.mod_add by lia. reflexivity.
  Qed.

  (** [a2_tailAU]: THE TAIL, from the join +0x2ac8 (a2A_callwalkA's continuation: a0 = rc, s2 = n, s4 = the flag,
      s5 = &slen = F + 96, s9 = &dlen = F + 64) to the arm's post at the join of target_run *)
  Lemma a2_tailAU : forall (F : actxA) (RNG0 RNG : footprint) (m00 m : mem) (d00 d : DS) (s : PStateA) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (two : bool) (n rcv dlen' slen' K : Z) (out : list Z) (p2 : aptrA) (A2 : Z)
      (s0 : word) (FR : bvmap 5 word) (fc : bv 32)
      (y1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 x19 z28 z29 z30 z31 : word),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->
    fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    T1.tbA F m dlen' (if two then slen' else n) -> presFA AI F (winArmA F) m00 m ->
    In (p2, A2, 16400) LA -> rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [C8 (wz (A2 + 16))] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m (A2 + 16) (to_bytes out) -> Forall (fun b => 0 <= b < 256) out ->
    zlength out <= 16384 -> -2^31 <= rcv < 2^31 -> (rcv = 0 -> dlen' = zlength out) -> 0 <= dlen' <= 16384 ->
    0 <= n <= 8192 -> 0 <= (if two then slen' else n) < 2^64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d00 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d00 ->
    dinv d -> A_ksiteS.mfA K d00 d -> 0 <= K <= 16 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + 478 < 2^63 ->
    0 < zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    implMDA RNG (A2_modelA.s2A_tailM RESV two n (rcv, out, dlen', slen') d) s
      (fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
         (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
            /\ arm_postA LIB LibRepA.hpA AI glob_shzA F 2%N d00 m00 (wz (ac_gp F)) (wz RATP_A) s0
                 (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA 2 (fst p) (snd p)) s' RNG' ms'') ms')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) z5 z6 z7 s0 (wz (ac_s1 F)) (wz rcv) z11 z12 z13 z14 z15 z16 z17
              (wz n) x19 (wz (Z.b2z two)) (wz (ac_fr F + 96)) (wz 2) (wz (shadow_of (ac_fr F))) (wz 1) (wz (ac_fr F + 64))
              (wz (V_A F)) (wz (V_A F + 576)) z28 z29 z30 z31)
         FR (wz WK.AU_UU_RET_UNC) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m00 m d00 d s c LA LBL errv two n rcv dlen' slen' K out p2 A2 s0 FR fc
           y1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 x19 z28 z29 z30 z31
           AOK ESP ETOP FP0 FPK MO TB PR0 IN2 SCO OUTB OUTR OUTL RCR EDL DLR NR UR NOK NLE NSK DI MF K0 OB PLP PCFE ARS FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF23 & ATR).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_hi rc) as AH.
    unfold ARM_STACK_A in ALS.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RTC & SZS & SW & SZV & GLOB & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP) as (_ & _ & TOP47 & _).
    assert (TOPS : ac_s1 F + 536 <= 2^47) by lia.
    assert (MC : MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG d s m c)
      by (apply (proj2 (A_minvA.MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG d s m c)); exists LA, LBL, errv; exact MO).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB LibRepA.hpA glob_shzA F RNG0 RNG RNG
                  d s m c AOKs MC FPK FP0) as FP.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_bounds _ _ _ FFR) as (FR0 & FR1).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    pose proof (In_LBa_l F LA LBL _ IN2L) as IN2B. unfold to_ablock in IN2B. cbn [fst snd] in IN2B.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN2B)
      as (B20 & _ & B2T).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in B20, B2T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B20.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    destruct OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.sc_bases as (_ & EO & _).
    set (used := if two then slen' else n) in *.
    (* the two locals' cells *)
    pose proof TB as (_ & _ & (j0 & j1 & j2 & B) & _).
    apply PR.rw_cells_consA in B as [_ B]. apply PR.rw_cells_consA in B as [DL B].
    apply PR.rw_cells_consA in B as [_ B]. apply PR.rw_cells_consA in B as [SL _].
    assert (SL' : rw_cells psegs m (ac_fr F + 96) [C8 (wz used)]) by (eapply PR.rw_cells_eqaddrA; [exact SL| cbn; lia]).
    clear DL SL.
    (* ==== the model: the note, the report decision, the rc ==== *)
    unfold A2_modelA.s2A_tailM. cbv beta iota zeta. fold used.
    (* ==== +0x2ac8: s3 = rc ; a4 = slen' ; the note's arguments ; jal dsl_note ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (WK.au2_s2 FR fc (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG m (ac_fr F + 96) used (wz rcv) (wz (Z.b2z two)) (wz n));
      [ lia | lia | lia | exact MI | exact SL' | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia] |].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ==== the note (NOTE) ==== *)
    set (l1 := A2_modelA.s2A_line two n used rcv) in *.
    destruct (T1.a2_line_okAU two n used rcv) as [LL1 LB1]. fold l1 in LL1, LB1.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE F RNG d s m c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_uncompress_two l1
                [PM.PA_i (if two then 1 else 0); PM.PA_lu n; PM.PA_lu used; PM.PA_i rcv] WK.AU_UU_FMT (ac_s1 F) []).
      - exact AOKs.
      - exact FP.
      - exact MC.
      - exact SMF0.
      - exact SMF3.
      - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - rewrite ESP. clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - vm_compute. reflexivity.
      - cbn [NS.args_staticA app]. refine (conj _ (conj _ (conj _ (conj _ I)))); cbn [NS.arg_staticA].
        + destruct two; cbn [Z.b2z]; (split; [lia| vm_compute; reflexivity]).
        + split; [lia| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia; reflexivity].
        + split; [exact UR| rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia; reflexivity].
        + split; [exact RCR| apply rc_mod32A].
      - unfold l1, A2_modelA.s2A_line, nl.
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zlines12.zline_uncompress; [destruct two; lia| lia| lia| exact RCR].
      - vm_compute. reflexivity.
      - exact LL1.
      - exact LB1.
      - lia.
      - exact FRM. }
    cbv beta. intros [[] d6] s6 RNG6 ms6 [FPK6 NP6].
    unfold NS.note_postA in NP6.
    destruct NP6 as (q0 & q1 & q2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & FR6 & fc6 & m6
                     & -> & FRM6 & ED6 & MC6 & PR6 & MU6 & WM6 & KP6).
    cbn [snd] in ED6, MC6 |- *. subst d6.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU_UU_RET_NOTE)
      by (unfold WK.AU_UU_RET_NOTE; cbn; lia).
    set (d6 := NS.vnote_dA true l1 d) in *.
    assert (MF6 : A_ksiteS.mfA 1 d d6)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; [lia| exact PCFE]).
    assert (DI6 : dinv d6)
      by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [lia| lia| exact DI]).
    pose proof (A_ksiteS.mfa_out_bytes _ _ _ MF6) as MOB6.
    pose proof (A_ksiteS.mfa_pc _ _ _ MF6) as MPC6. pose proof (A_ksiteS.mfa_fe _ _ _ MF6) as MFE6.
    pose proof (A_ksiteS.mfa_prog _ _ _ MF6) as MPG6.
    assert (PC6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d6 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d6) by lia.
    assert (OB6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d6 + 239 < 2^63) by lia.
    assert (MF06 : A_ksiteS.mfA (K + 1) d00 d6) by exact (T1.mfA_trans K 1 d00 d d6 MF MF6 ltac:(lia) ltac:(lia)).
    assert (FPK06 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG6)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK| exact FPK6]).
    destruct (after_noteA F RNG RNG6 d d6 s s6 m m6 c _ LA LBL errv p2 A2 out dlen' used AOK ESP TOPS MO IN2 SCO OUTB OUTL TB
                MC6 PR6 MU6 WM6) as (LA6 & LBL6 & errv6 & p26 & MO6 & IN26 & SCO6 & OUT6 & TB6).
    assert (PR06 : presFA AI F (winArmA F) m00 m6).
    { eapply A_hsiteA.presFA_transA; [exact PR0|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
        [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F)| exact PR6]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB LibRepA.hpA glob_shzA F RNG0 RNG6 RNG6
                  _ s6 m6 _ AOKs MC6 FPK06 FP0) as FP6.
    pose proof FP6 as (FSTK6 & _ & FIMG6 & _ & _ & _ & _ & FFR6 & _).
    pose proof MO6 as (_ & _ & _ & _ & _ & HP6 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI6 & _).
    fold (LBa F LA6 LBL6) in HP6.
    destruct (PR.arm2_slotsA F m6 (proj1 TB6)) as (_ & S424 & S176 & _ & _).
    pose proof TB6 as (_ & _ & (k0 & k1 & k2 & B6) & _).
    apply PR.rw_cells_consA in B6 as [_ B6]. apply PR.rw_cells_consA in B6 as [DL6 _].
    assert (DL6' : rw_cells psegs m6 (ac_fr F + 64) [C8 (wz dlen')]) by (eapply PR.rw_cells_eqaddrA; [exact DL6| cbn; lia]).
    clear DL6.
    assert (SOUT6 : rw_cells psegs m6 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE + 1216) [C8 (wz (A2 + 16))])
      by (rewrite EO; exact SCO6).
    (* ==== +0x2aec: the report decision ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (WK.au2_s3 FR6 fc6 (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG6 m6 rcv (ac_fr F + 64) dlen'
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (A2 + 16)).
    all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE; lia).
    all: try exact RCR.
    all: try exact MI6.
    all: try exact S176.
    all: try exact DL6'.
    all: try exact S424.
    all: try exact SOUT6.
    all: try (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK6| lia| lia]).
    all: try (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR6| lia| lia]).
    all: try (rewrite EO; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG6| lia| lia]).
    - (* ======== rc not Z_OK or dlen' above 16384: no report, no keep ======== *)
      intros NC. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      assert (CF : ((rcv =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool = false).
      { unfold Z_OK. change (Z.of_N SC_OUT) with 16384.
        destruct (Z.eqb_spec rcv 0) as [R0|R0]; destruct (Z.leb_spec dlen' 16384) as [L0|L0]; try reflexivity.
        exfalso. exact (NC (conj R0 L0)). }
      rewrite CF.
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_retD'.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbn [fst snd].
      apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      eapply (T1.a2_endA AI glob_shzA LAWS ACI_GOTSTD ACI_STDC LRF LRV ACCT F RNG0 RNG6 m00 m6 d00 d6 s6 _ dlen' used rcv (K + 1) s0);
        [ exact AOK | exact ESP | exact ETOP | exact FP0 | exact FPK06 | exact MC6 | exact TB6 | exact PR06
        | exact NOK | exact NLE | exact NSK | exact DI6 | exact MF06 | lia | exact RCR | exact FRM6 ].
    - (* ======== rc = Z_OK and dlen' <= 16384: dsl_report, keep at K_RAW ======== *)
      intros R0 DLE. subst rcv. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      pose proof (EDL eq_refl) as EDL0. subst dlen'.
      assert (CT : ((0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool = true).
      { unfold Z_OK. change (Z.of_N SC_OUT) with 16384. apply andb_true_intro. split; [reflexivity| apply Z.leb_le; lia]. }
      rewrite CT.
      (* the output's slice as dsl_report takes it *)
      assert (IN26L : In (p26, A2, 16400) (ac_lb F ++ LA6 ++ LBL6))
        by (apply in_or_app; right; apply in_or_app; left; exact IN26).
      pose proof (In_LBa_l F LA6 LBL6 _ IN26L) as IN26B. unfold to_ablock in IN26B. cbn [fst snd] in IN26B.
      destruct (out_sliceA _ _ _ _ m6 p26 A2 (zlength out) HP6 IN26B ltac:(zl2t; lia)) as (SZo & Ro & Ros).
      (* ==== dsl_report(V, "  out", 0, sc_out, dlen) (REPORT) ==== *)
      apply A_hsiteA.implMDA_bindD_cps. apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (REPORT F RNG6 d6 s6 m6 _ (DslBytes.s "  out"%string) out WK.AU_UU_OUT (A2 + 16) 0 (ac_s1 F) (wz 0)).
        - exact AOKs.
        - exact FP6.
        - exact MC6.
        - exact SMF0.
        - exact SMF3.
        - unfold NS.NOTE_STACK_A, ARM_STACK_A. lia.
        - lia.
        - rewrite ESP. clear - A32. Z.div_mod_to_equations. lia.
        - vm_compute. reflexivity.
        - vm_compute. discriminate.
        - lia.
        - rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia. reflexivity.
        - exact OUTR.
        - exact OUT6.
        - exact SZo.
        - lia.
        - lia.
        - left. lia.
        - exact Ro.
        - exact Ros.
        - exact OB6.
        - exact FRM6. }
      cbv beta. intros [[] d7] s7 RNG7 ms7 [FPK7 NP7].
      unfold NS.note_postA in NP7.
      destruct NP7 as (r0 & r1 & r2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & r3 & r4 & r5 & r6 & FR7 & fc7 & m7
                       & -> & FRM7 & ED7 & MC7 & PR7 & MU7 & WM7 & KP7).
      cbn [snd] in ED7, MC7 |- *. subst d7.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU_UU_RET_REP)
        by (unfold WK.AU_UU_RET_REP; cbn; lia).
      set (l2 := report_line (DslBytes.s "  out"%string) 0 out) in *.
      pose proof (A_rsiteA.rpt_line_length (DslBytes.s "  out"%string) 0 out ltac:(vm_compute; discriminate)) as LL2.
      fold l2 in LL2.
      set (d7 := NS.vnote_dA true l2 d6) in *.
      assert (MF7 : A_ksiteS.mfA 1 d6 d7).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; [exact (proj2 LL2)| exact PC6]. }
      assert (DI7 : dinv d7)
        by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [exact (proj2 LL2)| exact OB6| exact DI6]).
      pose proof (A_ksiteS.mfa_pc _ _ _ MF7) as MPC7. pose proof (A_ksiteS.mfa_fe _ _ _ MF7) as MFE7.
      pose proof (A_ksiteS.mfa_prog _ _ _ MF7) as MPG7.
      assert (PC7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d7 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d7) by lia.
      assert (MF07 : A_ksiteS.mfA (K + 1 + 1) d00 d7) by exact (T1.mfA_trans (K + 1) 1 d00 d6 d7 MF06 MF7 ltac:(lia) ltac:(lia)).
      assert (FPK07 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG7)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK06| exact FPK7]).
      destruct (after_noteA F RNG6 RNG7 d6 d7 s6 s7 m6 m7 _ _ LA6 LBL6 errv6 p26 A2 out (zlength out) used AOK ESP TOPS MO6 IN26
                  SCO6 OUT6 OUTL TB6 MC7 PR7 MU7 WM7) as (LA7 & LBL7 & errv7 & p27 & MO7 & IN27 & SCO7 & OUT7 & TB7).
      assert (PR07 : presFA AI F (winArmA F) m00 m7).
      { eapply A_hsiteA.presFA_transA; [exact PR06|].
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
          [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F)| exact PR7]. }
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIB LibRepA.hpA glob_shzA F RNG0 RNG7 RNG7
                    _ s7 m7 _ AOKs MC7 FPK07 FP0) as FP7.
      pose proof FP7 as (FSTK7 & _ & FIMG7 & _ & _ & _ & _ & FFR7 & _).
      pose proof MO7 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI7 & _).
      destruct (PR.arm2_slotsA F m7 (proj1 TB7)) as (_ & _ & S176' & _ & _).
      pose proof TB7 as (_ & _ & (h0 & h1 & h2 & B7) & _).
      apply PR.rw_cells_consA in B7 as [_ B7]. apply PR.rw_cells_consA in B7 as [DL7 _].
      assert (DL7' : rw_cells psegs m7 (ac_fr F + 64) [C8 (wz (zlength out))]) by (eapply PR.rw_cells_eqaddrA; [exact DL7| cbn; lia]).
      clear DL7.
      assert (SOUT7 : rw_cells psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE + 1216) [C8 (wz (A2 + 16))])
        by (rewrite EO; exact SCO7).
      (* ==== +0x2b1c: keep's arguments ==== *)
      apply A_zallocA.implMDA_prefix.
      eapply (WK.au2_s4 FR7 fc7 (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG7 m7 (ac_fr F + 64) (zlength out)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE (A2 + 16)).
      all: try (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE; zl2t; lia).
      all: try exact MI7.
      all: try exact S176'.
      all: try exact DL7'.
      all: try exact SOUT7.
      all: try (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK7| lia| lia]).
      all: try (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR7| lia| lia]).
      all: try (rewrite EO; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FIMG7| lia| lia]).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      (* ==== keep(V, K_RAW, sc_out, dlen) (KEEP) ==== *)
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (KEEP F RNG7 d7 s7 m7 _ LA7 LBL7 errv7 K_RAW out (A2 + 16) (p27, A2, 16400) (ac_s1 F) []).
        - exact AOKs.
        - exact FP7.
        - exact MO7.
        - exact DI7.
        - rewrite MPG7, MPG6. exact PLP.
        - exact PC7.
        - exact ARS.
        - apply PR.rw_cells_nilA. lia.
        - cbn [cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Z.of_nat]. lia.
        - rewrite ESP. clear - A32. Z.div_mod_to_equations. lia.
        - unfold KILL_STACK_A, ARM_STACK_A. lia.
        - left. reflexivity.
        - exact OUTR.
        - zl2t. lia.
        - exact OUT7.
        - apply in_or_app; right; apply in_or_app; left; exact IN27.
        - unfold ab3_addr. cbn [fst snd]. lia.
        - unfold ab3_addr, ab3_size. cbn [fst snd]. zl2t. lia.
        - unfold WK.AU_UU_TAIL. vm_compute. reflexivity.
        - exact FRM7. }
      cbv beta. intros [[] d8] s8 RNG8 ms8 [FPK8 KP8]. cbv beta iota delta [A_ksiteS.keepA_postA] in KP8.
      destruct KP8 as (ra8 & t08 & t18 & t28 & a08 & a18 & a28 & a38 & a48 & a58 & a68 & a78 & t38 & t48 & t58 & t68 & FR8 & fc8
                       & m8 & c8 & -> & FRM8 & MC8 & FRC8 & PR78 & DI8 & MF78 & WR8).
      cbn [snd] in MC8, DI8, MF78 |- *.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even WK.AU_UU_TAIL)
        by (unfold WK.AU_UU_TAIL; cbn; lia).
      (* ==== ret (rc_okZ 0): +0x2b34, the end ==== *)
      apply A_hsiteA.implMDA_retD'. cbv beta. cbn [fst snd].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
      assert (FPK08 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG8)
        by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans; [exact FPK07| exact FPK8]).
      assert (MF08 : A_ksiteS.mfA (K + 1 + 1 + 0) d00 d8)
        by exact (T1.mfA_trans (K + 1 + 1) 0 d00 d7 _ MF07 MF78 ltac:(lia) ltac:(lia)).
      eapply (T1.a2_endA AI glob_shzA LAWS ACI_GOTSTD ACI_STDC LRF LRV ACCT F RNG0 RNG8 m00 m8 d00 _ s8 c8 (zlength out) used 0
                (K + 1 + 1 + 0) s0);
        [ exact AOK | exact ESP | exact ETOP | exact FP0 | exact FPK08 | exact MC8
        | eapply T1.tbA_presFA; [exact AOK| exact ESP| exact TOPS| exact PR78| exact TB7]
        | eapply A_hsiteA.presFA_transA; [exact PR07|];
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.presFA_widen AI F);
          [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.winVA_arm F)| exact PR78]
        | exact NOK | exact NLE | exact NSK | exact DI8 | exact MF08 | lia | lia | exact FRM8 ].
  Qed.
End A2TailAU2.
