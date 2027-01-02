(*        (                ),            (G2, the ASan ORIGINAL image; arm 18 [inf_header], MINE). UNREAD. Nothing
   is called proved. r0.
   Orig/DUA/Sp/A18_ihA.v: MY TAIL-SIDE TEXT FOR dsl.c's ihdr RECORD: the four helpers of        's patched arm 18
   texts that NAME A DATA ADDRESS (AddrA.d_ihdr, dsl.c's static ihdr record) and so fall under             's term
   (b) ("not copied as a code-free helper: restate it in your tail text, or report"). SAID PLAINLY: the lines are
          's, placed here by                       (spec                                ) after I READ EACH LINE:
   - they name NO code address, NO register and NO frame offset;
   - what they name of the image is DATA LAYOUT, each by its name in the no-patch tree's own tables and never as a
     numeral: AddrA.d_ihdr (Orig/DUA/AddrA: a parsing-only notation, so this text reads the NO-PATCH image's
     address), PenvA.A_SPINE_STRS (the spine's strings), A_DSLC_LO / A_DSLC_HI, RERRNO_A, RAUXV_CELL, A_GOT_STDOUT,
     A_STDOUT_CONST, HIGHMEM_LO, F_syscalls.got_ssp / ssp_guard, Stdio_kit's RBstdout range, PAEF_BLOCK / PAEF_EXT;
   - every numeric relation among them is closed by lia or vm_compute AT COMPILE TIME over the no-patch tables: a
     layout that did not fit would be a red build, not a silent pass.
   THE LINES:
   - Orig/DUA/Sp/A_hdrX2A.v 9e93d08fae1ab8712f6b84955f99099f l.84-107: [ihdr_cells_C4A], [ihdr_cells_CBA] (the ihdr
     record's padding word as a cell and back) ; one changed path: `le4_of_bytesA` -> `A18_nhA.le4_of_bytesA`.
   - Orig/DUA/Sp/A_hdrXA.v 7aa2a5508e03675119ec72aae529c253 l.107-294: [spine_strs_below_ihdrA] (every spine string
     lies below the ihdr record: by vm_compute over the no-patch tables), [minvo_ihdrA] (the opened invariant and the
     arm-level preservation across the 48-byte store into the ihdr record; Section hypotheses GS_FRAME, ACI_DSLC).
   The import block = A_hdrXA's l.4-50 without its Requires of A_defcopyA, A_tr_18A, A_hdrBA, A_hdrTA, plus
   A18_nhA and what the lines name by full path.
   No watched word. *)
(*                     (row A_A18; r2 ASan pin         ):         D17b/DUA/Sp/A18_ihA through relabel_a1 + repath_a1
   (               ; no image literal) and                     (                       ;       's UBSan-domain rule): the
   Require of D17b.DU.Sp.U_header -> D17b.DUA.Tr2.Sp.A18_uhdrA (my     helper; this text uses none of its names) +
   D17b.DU.Tr2.Sp.ZtLawsPfU; the Require of D17b.DslSpec.LibRepU (unbuilt in      ) -> D17b.DU.Tr2.LibRepP. No other edit.
   rauxv_okA: built over RTlsA ED.2 (   , placed by       's round l0rt), whose rauxv_okA has        's 4 witnesses
   (av vs r rnd) and conjuncts, so minvo_ihdrA's destruct / exists (l.200-201 of the source) stand as         wrote them
   (                   hold until RTlsA ed.2). NO statement change beyond repath_a1's module paths (                
   against          ihdr_cells_C4A, ihdr_cells_CBA, minvo_ihdrA SAME; spine_strs_below_ihdrA differs only in the path of
   PenvA.A_SPINE_STRS, D17b.DslSpec -> D17b.DUA.Tr2). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA ZtLawsA ZtLawsPfA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_ighStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A18_uhdrA.   (*               helper for         U_header (                 ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2.Sp Require ZtLawsPfU.   (*           ib_lookup_update_same (placed) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require LibRepP.   (*                 , the UBSan-domain LibRepU ->       's r2 DU twin, as A_hdrKA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileIS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKitTD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_armexitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_hdrMA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hdrKA.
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

From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A18_nhA.

Section IhdrC.
  Context {rc : runConstT}.
  (** dsl.c's ihdr record, its padding word as a cell (tr_H13A's form) and back *)
  Lemma ihdr_cells_C4A : forall m (h e n c emax nmax cmax : Z) pad, length pad = 4%nat ->
    rw_cells psegs m AddrA.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax);
                                   CB 4 pad] ->
    rw_cells psegs m AddrA.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax);
                                   C4 (le_bytes_to_word pad)].
  Proof.
    intros m h e n c emax nmax cmax pad PL H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast;
      [exact H| cbn; repeat (split; try exact I)| | reflexivity].
    cbn [cells_bytes cbytes]. rewrite A18_nhA.le4_of_bytesA by exact PL. reflexivity.
  Qed.
  Lemma ihdr_cells_CBA : forall m (h e n c emax nmax cmax : Z),
    rw_cells psegs m AddrA.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax);
                                   C4 (wz 0)] ->
    rw_cells psegs m AddrA.d_ihdr [C8 (wz h); C8 (wz e); C8 (wz n); C8 (wz c); C4 (wz emax); C4 (wz nmax); C4 (wz cmax);
                                   CB 4 (repeat (Z_to_bv 8 0) 4)].
  Proof.
    intros m h e n c emax nmax cmax H. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast;
      [exact H| cbn; repeat (split; try exact I); reflexivity| | reflexivity].
    cbn [cells_bytes cbytes]. rewrite le4_zeroA. reflexivity.
  Qed.
End IhdrC.

(** every spine string lies below dsl.c's ihdr record *)
Lemma spine_strs_below_ihdrA :
  Forall (fun p : Z * list Z => fst p + zlength (snd p) + 1 <= AddrA.d_ihdr)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.A_SPINE_STRS.
Proof.
  apply Forall_forall. intros p Hp.
  assert (E : forallb (fun p : Z * list Z => fst p + zlength (snd p) + 1 <=? AddrA.d_ihdr)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.A_SPINE_STRS = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in E. apply Z.leb_le. exact (E p Hp).
Qed.

Section MinvI.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  (** the invariant after dsl.c rewrote its ihdr record (U's U_header.minvo_ihdr): every conjunct but the library (an
      argument, at the new table) rides through a 48-byte store inside dsl.c's statics *)
  Lemma minvo_ihdrA : forall F RNG (d : DS) s m m' c LA LBL errv id,
    actx_siteA F -> MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv ->
    munch [(AddrA.d_ihdr, AddrA.d_ihdr + 48)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
    LIB m' (sd_t d (zt_set_ihdr (d_t d) id)) (pws c) LA LBL ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG (sd_t d (zt_set_ihdr (d_t d) id)) s m' c LA LBL errv
    /\ presFA AI F (winVA F) m m'.
  Proof.
    intros F RNG d s m m' c LA LBL errv id AOK MO MU WM MI' LR'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr)).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (W := [(AddrA.d_ihdr, AddrA.d_ihdr + 48)]) in MU.
    assert (DJ : forall A n, A + n <= AddrA.d_ihdr \/ AddrA.d_ihdr + 48 <= A -> disjoint_from W A n).
    { intros A n H. unfold W. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (HB : forall b, In b (ac_lb F ++ LA ++ LBL) -> AddrA.d_ihdr + 48 <= ab3_addr b).
    { intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP Hb) as (R1 & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1. lia. }
    assert (VB : AddrA.d_ihdr + 48 <= V_A F).
    { destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKk.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
    assert (SHV : forall x, 0 <= x -> AddrA.d_ihdr + 48 <= shadow_of x).
    { intros x X. rewrite shadow_of_div. unfold SHB. pose proof (Z.div_pos x 8 X ltac:(lia)). lia. }
    split.
    { split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. apply DJ. right. exact VB. }
      split; [exact REL|]. split; [destruct WF; constructor; assumption|].
      split.
      { assert (ACH : forall head ar LA', (forall b, In b LA' -> In b (ac_lb F ++ LA ++ LBL)) ->
                  arena_chain psegs m head ar LA' -> arena_chain psegs m' head ar LA').
        { intros head ar. revert head. induction ar as [|[b t] ar IH]; intros head LA' SUB0 CH0;
            destruct LA' as [|[[b' A] sz] LA']; cbn in CH0 |- *; try exact CH0.
          destruct CH0 as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
          exists next. split.
          - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. apply DJ. right.
            pose proof (HB _ (SUB0 _ (or_introl eq_refl))) as X. unfold ab3_addr in X. cbn in X. lia.
          - apply IH; [| exact CH']. intros b0 Hb0. apply SUB0. right. exact Hb0. }
        apply ACH; [| exact CH]. intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb. }
      split.
      { assert (SCR' : scratch_okA m' d LA).
        { eapply (A_hsiteA.scratch_okA_munchA W m m' d d LA); [exact SCR| reflexivity| exact MU| exact WM| | | | |];
            try (apply DJ; lia).
          intros b Hb. apply DJ. right. apply HB. apply in_or_app; right; apply in_or_app; left; exact Hb. }
        exact SCR'. }
      split.
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
        constructor; [| constructor]. cbn [fst snd].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range.
        left. right. left. destruct ACI_DSLC as (iv & I1 & I2 & I3). exists iv. split; [exact I1|].
        unfold A_DSLC_LO, A_DSLC_HI in *. lia. }
      split; [exact LR'|].
      split.
      { assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d).
        { destruct AEF as (A1 & A2 & A3 & (rest & LRr & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
          split; [| split; [| split]].
          - eapply rw_cells_transport; [exact A1| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
          - eapply rw_cells_transport; [exact A2| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
          - eapply rw_cells_transport; [exact A3| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
          - exists rest. split; [exact LRr|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia]. }
        exact AEF'. }
      split. { eapply (A_hsiteA.stdout_file_munchA W m m'); [exact SO| exact MU| exact WM| |]; apply DJ; lia. }
      assert (BUF : AddrA.d_ihdr + 48 <= ab3_addr (ac_buf F)) by (apply HB; apply in_or_app; left; exact INB).
      split. { eapply bytes_at_transport; [exact PAY| exact MU|]. apply DJ. right. unfold zlength in *. lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MU|]. apply DJ. right. unfold zlength in *. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split. { unfold RERRNO_A in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia]. }
      split. { destruct SPC as [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *.
               split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia]). }
      split; [exact MI'|].
      split. { eapply stk_transport_disjoint; [exact STK| exact MU| exact WM|]. apply DJ. right. unfold HIGHMEM_LO in *. lia. }
      split.
      { destruct AUX as (av & axvs & axr & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS).
        exists av, axvs, axr, rnd. split; [| split; [| split]].
        - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; lia].
        - eapply bytes_at_transport; [exact B1| exact MU| apply DJ; right; unfold HIGHMEM_LO in *; lia].
        - eapply bytes_at_transport; [exact B2| exact MU| apply DJ; right; unfold HIGHMEM_LO in *; lia].
        - repeat (split; [assumption|]). exact XS. }
      split.
      { revert RTC.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_asan_mem,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.A_UARGOT,
          shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
        intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
        split; [split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; cbn; lia])|].
        split; [eapply rw_cells_transport; [exact U1| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; cbn; lia]|].
        split; [eapply rw_cells_transport; [exact U2| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; cbn; lia]|].
        split; [split; [| split; [| split]]; (eapply cell_munchA; [exact MU| apply DJ; cbn; lia| lia| cbn; lia| eassumption])|].
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM| cbn [cells_size csize Nat.add]; apply DJ; cbn; lia]). }
      split. { unfold stk_shz0, shz0, u8ro in *. eapply bytes_at_transport; [exact SZ0| exact MU|]. apply DJ. right.
               apply SHV. unfold HIGHMEM_LO in *. lia. }
      split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
      split. { unfold shz0 in *. eapply u8ro_transport; [exact SHZV| exact MU|]. apply DJ. right. apply SHV. lia. }
      split.
      { apply (GS_FRAME m m' GLOB). intros a (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in HI.
        split; [| intros X; apply WM; exact X]. apply MU.
        assert (SA : AddrA.d_ihdr + 48 <= shadow_of a) by (apply SHV; lia).
        assert (SB : shadow_of a < 2^64) by (rewrite shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia).
        rewrite Mem.wa_unsigned by lia. unfold W. cbn [outside]. split; [lia| exact I]. }
      split; [eapply vhull_okA_mono; [exact VH| exact WM| fprf]|].
      split; [| exact PENr].
      { revert PENm. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.PenvA.penvA_m.
        intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
        split; [| split; [| split]].
        - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.ashsafe. repeat split; apply DJ; lia.
        - exists can.
          split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
            cbv [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard];
            apply DJ; lia.
        - split; [| exact LT].
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
          let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
          in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
            with v.
          let v := eval vm_compute in (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
          in change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.Stdio_kit.RBstdout))
            with v.
          apply DJ. lia.
        - apply Forall_forall. intros [a str] Hin.
          pose proof (proj1 (Forall_forall _ _) STRS _ Hin) as (B & FB & A1 & A2 & U & AW).
          pose proof (proj1 (Forall_forall _ _) spine_strs_below_ihdrA _ Hin) as SB. cbn [fst snd] in *.
          split; [| split; [exact FB| split; [exact A1| split; [exact A2| split]]]].
          + eapply bytes_at_transport; [exact B| exact MU|].
            rewrite length_app. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.zb. rewrite length_map.
            cbn [length]. unfold zlength in *. apply DJ. left. lia.
          + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
            rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
            apply DJ. right. unfold zlength in *. Z.div_mod_to_equations. lia.
          + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SWr). split; [exact AR|]. split; [exact AN|].
            exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SWr| exact WM]. } }
    (* ---- presFA: the ihdr record is library-writable (alib_w), so no client address of the arm changed ---- *)
    intros a Ra Hc. split; [| intros X; apply WM; exact X]. apply MU. rewrite Mem.wa_unsigned by lia.
    unfold W. cbn [outside]. split; [| exact I]. intros Hih.
    destruct Hc as [(Hs & _)|[(b & Hb & Rb)|[(b & Hb & Rb & _)|[(Hr & NL)|(a' & Ha' & _ & ->)]]]].
    - clear - Hs Hih ALS ALO AL. unfold ARM_STACK_A in *. lia.
    - pose proof (HB b ltac:(apply in_or_app; left; exact Hb)). lia.
    - pose proof (FKA _ Hb) as FKk.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk. lia.
    - apply NL. left. unfold A_DSLC_LO, A_DSLC_HI. lia.
    - assert (A0 : 0 <= a').
      { destruct Ha' as [X|(b & Hb & Rb)]; [clear - X ALS ALO AL; unfold ARM_STACK_A in *; lia|].
        pose proof (FKA _ Hb) as FKk.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKk. lia. }
      pose proof (SHV a' A0). lia.
  Qed.
End MinvI.
