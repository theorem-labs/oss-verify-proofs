(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                      (                        ,                   ;                         ): retarget_r3 found no image
   value to change (the .rt was byte-identical). The 13 Requires of AU texts NOT in       that none of the five lemmas below
   uses were dropped (ArmFrameA, A_sitesA, PenvKeepA, A_nsiteS, A_hputLS, A_pendCloseA, A_copyCS, A_copyTA, A_tr_CA, A_wisiteS,
   A_ksiteA, ArmKitM1A, AFpkTacA: the 11-15 arm-23 proof that needed them moved to A_infcopy23A, see the note at the end);
   no statement, name or proof line changed. The one unplaced import left is ArmKit25A (its [mf]): built over the
   byte-identical     copy of            's published         , so this text is PROVISIONAL (    ) until        places it. *)
(* reloc14 01d17510053a74e17fac24a30bbea1b4 *)
(*         (ASan arm 23 [inf_copy], DRAFT           ;           arm plan): arm 23 on the dsl ASan image, the twin of U's
   U_copy (arm 23) over A_copyTA's copy tail. The path (A_tr_CA): dsl_step's entry (A_entryA.arm_entryA); tr_C0A (the
   store of 0 to the hn slot, dsl_step's frame cell sp + 112); want_inf(V, hn) (pc-inflate's A_wisiteS, WSITE); tr_C1A
   (NULL -> the exit, SKIP);
   dsl_zalloc(V, 112) (A_sitesA.zalloc_siteA); tr_C2A (NULL -> the exit, SKIP); then inflateCopy, the note, dsl_hput and
   the exit: A_copyTA.copy_tail_genA. The library representation is LibRepA.librepA. Section hypotheses: the sites not
   yet proved (WSITE, the copy call ICOPY in A_copyCS's shape, the hput and note sites), and the laws.
   The statement is ArmStmtA r15's arm_stmtA, whose premise `aresv_ok (ac_L F) RESV` (r14) the zalloc site and the copy
   call take. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2 InflateCarDef.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2 Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. 
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. 
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. 
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require RelroLawsA.   (* H35: the RELRO cells' laws *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.

Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBa c F' := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F'
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

(** eight bytes as one word cell (A_cstrWA.rw_cells_CB8_C8A, restated) *)
Lemma rw_cells_CB8_C8CA : forall m A bs, rw_cells psegs m A [CB 8 bs] -> rw_cells psegs m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r.
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.le8_of_bytes. exact HL.
Qed.

(** mfA (A_ksiteS) is ArmKit25A's mf, field by field *)
Lemma mf_of_mfA : forall k (d d' : DS), A_ksiteS.mfA k d d' -> mf k d d'.
Proof. intros k d d' H. destruct H. constructor; assumption. Qed.

(** the arena grant moves no counted field *)
Lemma mf_zgrantA : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (A_zallocA.zgrantA d p t).
Proof.
  intros d p t H. unfold A_zallocA.zgrantA.
  constructor; cbn; try reflexivity; try lia; first [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

(** the copy keeps the stream's header id and its carrier (U's inflateCopy_call_ok keep, mk_zt_inf over zt_slot_okA) *)
Definition keep_infA (s s' : inflate_state) : Prop := is_head s' = is_head s /\ (LibRepA.CARS s -> LibRepA.CARS s').
Lemma mk_zt_infA : forall t z s s' n, zt_slot_okA t (A_hsiteS.hput_eA K_INF (ZO_inf z s) n) -> keep_infA s s' ->
  zt_slot_okA t (A_hsiteS.hput_eA (kind_ofA (Some (ZO_inf z s'))) (ZO_inf z s') n).
Proof.
  intros t z s s' n H (E & CS). unfold zt_slot_okA, A_hsiteS.hput_eA in *. cbn [h_p h_n] in *.
  destruct H as (H & C). split; [rewrite E; exact H| exact (CS C)].
Qed.

(** F''s fake frame and its shadow ride through every presFA at the sites' context push_fkA F F'blk, when V is apart from
    F''s frame (A_infoA's KXP) *)
Lemma keep_fprimeA : forall {rc : runConstT} AI (F : actxA) (F' : Z) (ma mb : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F' (F' + 512) -> F' mod 64 = 0 ->
  (forall a, F' <= a < F' + 512 -> ~ winVA F a) ->
  presFA AI (push_fkA F (FKBa 3 F')) (winVA (push_fkA F (FKBa 3 F'))) ma mb ->
  forall a, F' <= a < F' + 512 \/ shadow_of F' <= a < shadow_of F' + 64 -> mb (Mem.wa a) = ma (Mem.wa a).
Proof.
  intros rc AI F F' ma mb FBK F64 NV PR a [Ha|Ha].
  - assert (FBK' := FBK). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FBK'.
    pose proof (@ATOP_hi rc) as AH.
    refine (proj1 (PR a _ _)); [lia|].
    unfold aclientA, push_fkA. cbn [ac_sp ac_lb ac_fk ac_fr]. right; right; left. exists (FKBa 3 F').
    split; [left; reflexivity|].
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512.
    split; [lia|]. exact (NV a Ha).
  - assert (FBK' := FBK). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FBK'.
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    assert (SHF0 : shadow_of F' = F' / 8 + SHB) by apply shadow_of_div.
    refine (proj1 (PR a _ _)).
    + rewrite SHF0 in Ha. unfold SHB in *. clear - Ha FBK' AH. Z.div_mod_to_equations. lia.
    + unfold aclientA, push_fkA. cbn [ac_sp ac_lb ac_fk ac_fr]. right; right; right; right.
      exists (F' + 8 * (a - shadow_of F')).
      assert (EQS : shadow_of (F' + 8 * (a - shadow_of F')) = a).
      { assert (K0' : 0 <= a - shadow_of F') by lia.
        assert (F8 : F' mod 8 = 0) by (clear - F64; Z.div_mod_to_equations; lia).
        assert (FP0' : 0 <= F') by lia.
        unfold shadow_of in K0' |- *. rewrite shr3_add by assumption. lia. }
      split; [right; exists (FKBa 3 F'); split; [left; reflexivity|]|].
      * cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3) with 512. lia.
      * split; [apply NV; lia| symmetry; exact EQS].
Qed.

(* zlib 1.4 (      ,           ): ARM 23 itself (Section InfCopyA, infcopy_A) stood here; it is DUA/Sp/A_infcopy23A now,
   word for word. This text keeps the small lemmas above, which 28 texts of the A layer cite (they sat behind the
   arm's proof, red at the 1.4 copy call). *)
