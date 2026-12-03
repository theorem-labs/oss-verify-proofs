(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateNewSpillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ItemWalkResultAU ItemInputPostsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzqS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzSlotLeafSA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU SAU_A53_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_walk SAU_A53_err SAU_A53_K4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.
Import SAU_A53_state.

Definition error_w44 (F : actxA) (FB : Z) :=
  [(FB+176,FB+180); (shadow_of FB+22,shadow_of FB+23); (ac_s1 F-16,ac_s1 F)].



Lemma errnum_rest44 : forall {rc : runConstT} F FB m m',
  ABase.ablk FB (FB+1024) -> FB+1024 <= ac_s1 F-16 -> shadow_of FB+108 <= ac_s1 F-16 ->
  ArmLocalKitSA.dfk_restA FB 176 22 m -> munch (error_w44 F FB) m m' -> wmono psegsAUS m m' ->
  ArmLocalKitSA.dfk_restA FB 176 22 m'.
Proof.
  intros rc F FB m m' BK ST SH (HD & (b0 & L) & (b1 & R) & SL & SR) MU WM.
  pose proof (ArmLocalKitSA.fk_bandsLK FB BK) as AP.
  unfold ArmLocalKitSA.dfk_restA.
  split; [|split; [exists b0|split; [exists b1|split]]].
  all: eapply rw_cells_transport; [eassumption|exact MU|exact WM|].
  1: change (disjoint_from (error_w44 F FB) FB 24).
  2: change (disjoint_from (error_w44 F FB) (FB+32) 144).
  3: change (disjoint_from (error_w44 F FB) (FB+176+4) 684).
  4: change (disjoint_from (error_w44 F FB) (shadow_of FB) 22).
  5: change (disjoint_from (error_w44 F FB) (shadow_of FB+22+1) 85).
  all: unfold error_w44; cbn [disjoint_from]; clear - AP ST SH;
    destruct AP as [AP|AP]; repeat split; try exact I; lia.
Qed.

Section Segment44.
  Context {rc : runConstT}.
  Variable RESV : list (Z*Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable gr : mem -> (N -> option ablk3) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Hypothesis LR_GZ53 : SAU_A53_slot.slot_rep53_law librep gr gz_defrep gz_infrep.

  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  Lemma error_segment : forall F FB RNG d s m c sv slot g pv (zw:word) (Q:machine_state->Prop)
      (FR:bvmap 5 word)(fc:bv 32) (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x24 x25 x26 x27 x28 x29 x30 x31:word),
    ctx53 RESV F FB sv -> FB mod 64=0 -> st53c librep hp AI F FB RNG d s m c sv -> dinv d -> gzslot53 d c slot g pv ->
    rw_cells psegsAUS m (ac_s1 F+80) [C8 zw] -> rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] ->
    (forall mx a7, st53c librep hp AI F FB RNG d s mx c sv -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx ->
      -2^31<=GzqS.gz_errnum g<2^31 -> rw_cells psegsAUS mx (ac_s1 F+80) [C8 zw] ->
      ExecF.evtF psegsAUS RNG Q (MS (mkR (wz (addr! (AddrAUS.f_dsl_step+0x3344))) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F))
             (wz (V_A F)) (wz AddrAUS.d___str__101) x25 x22 x24 x26 (wz (GzqS.gz_errnum g)) a7 x18 (wz (shadow_of FB)) (wz FB) (wz (FB+176))
             x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None mx (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17 x18
              (wz (shadow_of FB)) (wz FB) (wz (FB+176)) x22 (wz pv) x24 x25 x26 x27 x28 x29 x30 x31)
              FR (wz (addr! (AddrAUS.f_dsl_step+0x3300))) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros CTX F64 (FP & MC & (lo & mid & DF) & DK) DI SLOT ZC VC NEXT.
    pose proof CTX as (OK & SP & BK & _). change (ABase.ablk FB (FB+1024)) in BK.
    pose proof (ABase.ablk_lin _ _ BK) as (_ & F0 & FT & FT47).
    pose proof OK as (_ & LOW & ROOM & AB & AB47 & _). unfold ARM_STACK_A in ROOM. unfold SAU_DS_FRAME in SP.
    pose proof BK as BANDS. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in BANDS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (F8 : FB mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
    assert (SBND : 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64 /\ shadow_of FB + 23 <= ac_s1 F - 16 /\
        (FB+180 <= shadow_of FB+22 \/ shadow_of FB+23 <= FB+176)) by
      (rewrite !ShzArithA.shadow_of_div; unfold HIGHMEM_LO, SHB in *; Z.div_mod_to_equations; lia).
    destruct (ArmLocalKitSA.dfkA_splitA FB m 176 22 DK ltac:(unfold SAU_DS_LOC;lia)
      ltac:(unfold SAU_DS_FKN;lia) ltac:(lia)) as (REST & (w & CELL) & SC).
    pose proof (ArmLocalKitSA.fk_local_rngA librep hp AI F FB RNG d s m c 176 FP MC
      ltac:(unfold SAU_DS_LOC;lia) ltac:(unfold SAU_DS_FKN;lia)) as RE.
    pose proof (ArmLocalKitSA.fk_shbyte_rngA librep hp AI F FB RNG d s m c 22 FP MC ltac:(lia)) as RS.
    pose proof (proj1 DK) as HD.
    assert (MI : mem_inv psegsAUS m).
    { apply MemInvAc_iff in MC. destruct MC as (LA & LBL & errv & M).
      destruct M as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _). exact H. }
    assert (FW : Forall (local53_iv F FB 176 22) (error_w44 F FB)) by
      (unfold error_w44; repeat (constructor; [unfold local53_iv; cbn [fst snd]; lia|]); constructor).
    pose proof (close_local53 RESV librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m) as CLOSE.
    eapply ItemWalkResultAU.open_shadow;[lia|lia|exact MI|eexists;exact SC|exact RS|].
    intros m1 M1 W1 I1 S1.
    assert (C1' : rw_cells psegsAUS m1 (FB+176) [C4 w]).
    { eapply rw_cells_transport; [exact CELL|exact M1|exact W1|]. cbn [disjoint_from cells_size csize]; lia. }
    eapply ItemWalkResultAU.sa45_s5b; [lia|lia|exact F8|exact I1|exact C1'|exact RE|].
    intros m2 M2 W2 I2 C2.
    assert (S2 : rw_cells psegsAUS m2 (shadow_of FB+22) [C1 (Z_to_bv 8 4)]).
    { eapply rw_cells_transport; [exact S1|exact M2|exact W2|]. cbn [disjoint_from cells_size csize]; lia. }
    assert (M02 : munch (error_w44 F FB) m m2).
    { intros x (L & S & _). rewrite (M2 x (conj L I)). exact (M1 x (conj S I)). }
    pose proof (wmono_trans psegsAUS _ _ _ W1 W2) as W02.
    destruct (CLOSE m2 c sv lo mid _ 176 22 CTX F64 ltac:(unfold SAU_DS_LOC; lia) ltac:(unfold SAU_DS_FKN; lia) ltac:(lia)
      MC DF HD I2 M02 W02 FW) as (MC2 & _).
    eapply (sa53_gzerror_call librep hp AI gr gz_defrep gz_infrep LR_GZ53 F FB RNG d s m2 c slot g pv 176 (addr! (AddrAUS.f_dsl_step+0x3318)));
      [exact OK|exact SP|exact BK|exact F64|lia|lia|reflexivity|exact FP|exact MC2|exact DI|exact SLOT|exact C2|
       exact (ArmLocalKitSA.shz_scope4A FB m2 176 F64 eq_refl F0 ltac:(lia) S2)|exact RE|exact RS|apply bv_eq; vm_compute; reflexivity|].
    intros msg GE m3 y11 y12 y13 y14 y15 y16 ER C3 M3 W3 I3 ST3.
    assert (S3 : rw_cells psegsAUS m3 (shadow_of FB+22) [C1 (Z_to_bv 8 4)]).
    { eapply rw_cells_transport; [exact S2|exact M3|exact W3|]. cbn [disjoint_from cells_size csize]; lia. }
    eapply (ItemWalkResultAU.close_shadow Q RNG (shadow_of FB) FB (GzqS.gz_errnum g));
      [lia|lia|lia|lia|exact F8|exact ER|exact I3|exact C3|eexists;exact S3|exact RS|exact RE|].
    intros m4 M4 W4 I4 S4.
    assert (C4' : rw_cells psegsAUS m4 (FB+176) [C4 (wz (GzqS.gz_errnum g))]).
    { eapply rw_cells_transport; [exact C3|exact M4|exact W4|]. cbn [disjoint_from cells_size csize]; lia. }
    assert (M04 : munch (error_w44 F FB) m m4).
    { intros x X. destruct X as (L & S & T & _).
      replace (FB+176+4) with (FB+180) in M3 by lia.
      rewrite (M4 x (conj S I)), (M3 x (conj L (conj T I))).
      apply M02. exact (conj L (conj S (conj T I))). }
    pose proof (wmono_trans psegsAUS _ _ _ W02 (wmono_trans psegsAUS _ _ _ W3 W4)) as W04.
    destruct (CLOSE m4 c sv lo mid _ 176 22 CTX F64 ltac:(unfold SAU_DS_LOC; lia) ltac:(unfold SAU_DS_FKN; lia) ltac:(lia)
      MC DF HD I4 M04 W04 FW) as (MC4 & DF4 & HD4 & PR4).
    assert (KEPT:forall off v, 80<=off<=88 -> rw_cells psegsAUS m (ac_s1 F+off) [C8 v] -> rw_cells psegsAUS m4 (ac_s1 F+off) [C8 v]).
    { intros off v OF C. eapply rw_cells_transport;[exact C|exact M04|exact W04|].
      unfold error_w44; cbn [disjoint_from cells_size csize];intuition lia. }
    assert (VM:rw_cells psegsAUS m4 (ac_s1 F+88) [C8 (wz (V_A F))]) by (apply KEPT;[lia|exact VC]).
    destruct (DeflateNewSpillAU.bounds F RNG 88 OK SP FP ltac:(lia)) as (RB & AL8 & RR & _).
    eapply ItemWalkResultAU.note;[exact RB|exact AL8|exact I4|exact VM|exact RR|].
    apply NEXT; [|exact PR4|exact ER|apply KEPT;[lia|exact ZC]]. split; [exact FP|]. split; [exact MC4|]. split; [exists lo,mid; exact DF4|].
    pose proof (ArmLocalKitSA.slot_bandsA FB BK) as (_ & _ & _ & _ & SHH & SHL).
    eapply (ArmLocalKitSA.dfkA_joinA FB m4 176 22); [|unfold SAU_DS_LOC;lia|unfold SAU_DS_FKN;lia|lia|exact C4'|exact S4].
    exact (errnum_rest44 F FB m m4 BK ltac:(lia) ltac:(lia) REST M04 W04).
  Qed.
End Segment44.
