(*                      (            ;    ,     ;        RA-1;           's approval       ): THE PROOF OF ROW A_A24 (ASan arm
   24, dsl.c OP_INF_BACK, inlined in target_run of the r2 ASan pin         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A24_proof.
   Statement:                 EDITION 2 (        , placed): A_A24_stmt := ArmBudAS.arm_stmtAxTSB .. (LibRepA.librepA
   ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA .. 24. Theorem A_A24_body is that statement's
   body, word for word; Theorem A_A24_proof : Seg.A_A24.A_A24_stmt closes the row.
   Route: the 11-15         D17b/DUA/Sp/A24A.v (replay-free), through           's               +             , then the
   counted rule file                                                  and                        r2 changes: the machine walk
   is my D17b/DUA/Tr2/Pf/A_A24_walk (        ) and A_A24_sh (        ), the 11-15 Sp/A24_segA / A24_shA's lemmas under their
   names at the r2 offsets and registers; arm_regsA fixes s6 .. s11 (no s6 / s10 binders, arm_clampQA without s10); H_flag's
   names from H_flagP (   ); the note lines from my Sp/A24_linesA (   );           's hand rows ACI_BUFH / ACI_RSEG; the core
   inf_back_A (11-15 arm_stmtA form, at the RA-1 instance) is lifted by arm_stmtAx_of, arm_stmtAxT_of and
   ArmBudAS.arm_stmtAxTSB_ofT with BK24 / BKK24 (   ). Section hypotheses: the 11-15 ones restated at the instance, plus
   BK24 / BKK24.      (proof only): inf_back_A's proof is cut into the named lemmas inf_back_A_s, inf_back_A_cl,
   inf_back_A_s4 and inf_back_A_r9 (my                     each states the goal over the context a Show printed at its cut
   line; inf_back_A_cl over the 520 of its 804 context names its tail uses). The 11-15 header follows. *)
(* r0 (g-residue,                ,           ;             's lane, the tops of arms 24, 25, 22; A TEXT OF MY TRIAL
   TREE tgr ONLY; UNREAD; NOTHING IS CALLED PROVED; A STAGE: it ends after a `Show.` inside the proof).
   THE TOP OF ARM 24 (dsl.c OP_INF_BACK) OF THE ORIGINAL ASan target_run: `inf_back_A : arm_stmtA .. 24`, THE
   CONTRACT's STATEMENT word for word, AT THE CONCRETE LIBRARY REPRESENTATION (as arm 25's top r10, A_endA). THE MODEL
   IS THE PATCHED ARM's (ZArmsGen.op_inf_back).
   Machine segments:       's A24_segA r3 048f5bab (a24A_s1 .. s10) and A24_shA r1 d59969a6 (a24A_open / fail / fin).
   THE LOCALS: the arm opens st (112 bytes at FB + 256) and c (48 bytes at FB + 400) of target_run's fake frame; their
   shadow run [SF + 32, SF + 56) goes f8 -> 00 at a24A_open and back at a24A_fail / a24A_fin. Between the two the
   contract's afkA does not hold, so the invariant is carried by A_inllwA.minvo_lwA (the shadow run) and
   A38_kitA.minvc_vwV38 (V's cells), which take no afkA; afkA comes back after the close.
   STAGE r0: the split (the clamp entry), the model's choice and flag, a24A_open, a24A_s1 and its close. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InfBack.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a ImplA ImplAKit FrameA FrameOccA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import H_flagP.   (*            H_flag's names at their r2 import point (   ) *)
(*            the 11-15 Require of D17b/DU/Sp/U_vnote (UBSan's note walk) is dropped: none of its names is cited (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA A_hsiteS A_hsiteA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require EntryKitA ArmReadA A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require PenvKeepA A_nsiteS A_stageSo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_pieces Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA AFrameWA ATopKitA A_tr_tailA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A24_walk A_A24_sh.   (*            the r2 walk (11-15: Sp/A24_segA, Sp/A24_shA) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKit ASpKitS ASpPres AFpZoneA A38_kitA A_inllwA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKitG ASpClose A_libfullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA A_armexitA A_s0kit LibRepAP ASpKitW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_i2wStmt A_ibiStmt A_ibiwStmt A_ibewStmt ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_sitesA A_pendCloseA A_pendGLA A_copyTA A_hputLS RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wisiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_isyncKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepFullA ZtWinPfA ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require U_zlines_IB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A24_linesA.   (*            11-15 DU/Sp/A24_aux's six image-free note-line facts (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmBudA2 ArmBudAS.   (*            the budget lift (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A24.   (* the row's statement, edition 2 (RA-1) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.

(** ---- LOCAL FORMS OF THE LOCALS (            's YES,       ): TO BE REPLACED BY A_inllwA's ---- *)
(** a slice of a byte run (A_tr_24B.ib_bytes_slice's lines) *)
Lemma bytes_slice24 : forall {rc : runConstT} (m : mem) a bs off k,
  bytes_at psegs m a bs -> (off + k <= length bs)%nat ->
  bytes_at psegs m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros rc m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app in H.
  destruct H as [_ H]. rewrite length_firstn in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_app in H.
  destruct H as [H _]. exact H.
Qed.

(** st's and c's shadow bytes in the open pattern (a24A_open's): zero *)
Lemma shz_open24 : forall {rc : runConstT} (m : mem) FB,
  rw_cells psegs m (shadow_of FB + 4) A_A24_sh.ib24_shcells_open -> 0 <= FB -> FB mod 32 = 0 ->
  shz0 psegs m (FB + 256) 112 /\ shz0 psegs m (FB + 400) 48.
Proof.
  intros rc m FB H B0 B32. destruct H as [[_ BA] _].
  assert (EL : length (cells_bytes A_A24_sh.ib24_shcells_open) = 56%nat) by (vm_compute; reflexivity).
  unfold shz0, u8ro. split.
  - assert (E1 : shadow_of (FB + 256) = shadow_of FB + 4 + Z.of_nat 28).
    { rewrite !shadow_of_div. change (Z.of_nat 28) with 28. Z.div_mod_to_equations. lia. }
    assert (E2 : nshz (FB + 256) 112 = 14%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
      replace ((FB + 256 + 112 - 1) / 8 - (FB + 256) / 8 + 1) with 14 by (Z.div_mod_to_equations; lia). reflexivity. }
    rewrite E1, E2.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_ext; [exact (bytes_slice24 m _ _ 28 14 BA ltac:(rewrite EL; lia))| vm_compute; reflexivity].
  - assert (E1 : shadow_of (FB + 400) = shadow_of FB + 4 + Z.of_nat 46).
    { rewrite !shadow_of_div. change (Z.of_nat 46) with 46. Z.div_mod_to_equations. lia. }
    assert (E2 : nshz (FB + 400) 48 = 6%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
      replace ((FB + 400 + 48 - 1) / 8 - (FB + 400) / 8 + 1) with 6 by (Z.div_mod_to_equations; lia). reflexivity. }
    rewrite E1, E2.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_ext; [exact (bytes_slice24 m _ _ 46 6 BA ltac:(rewrite EL; lia))| vm_compute; reflexivity].
Qed.

(** the locals' junk run (ArmStmtA.afkA's first part) as five pieces at the fake-frame offsets [32, 256), st
    [256, 368), [368, 400), c [400, 448), [448, 480) *)
Lemma loc_split24 : forall {rc : runConstT} (m : mem) FB (bs : list byte),
  rw_cells psegs m (FB + A_FK_LOC) [CB A_FK_LOCSZ bs] ->
  exists j0 jst j1 jc j2,
    rw_cells psegs m (FB + 32) [CB 224 j0] /\ rw_cells psegs m (FB + 256) [CB 112 jst]
    /\ rw_cells psegs m (FB + 368) [CB 32 j1] /\ rw_cells psegs m (FB + 400) [CB 48 jc]
    /\ rw_cells psegs m (FB + 448) [CB 32 j2].
Proof.
  intros rc m FB bs H.
  pose proof (rw_cells_split_CB psegs m (FB + A_FK_LOC) [] A_FK_LOCSZ bs [] [224%nat; 112%nat; 32%nat; 48%nat; 32%nat]
                H eq_refl) as S.
  cbn [app mk_CB_cells] in S. unfold A_FK_LOC in S.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _)) in S.
  destruct S as [S0 S].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _)) in S.
  destruct S as [S1 S].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _)) in S.
  destruct S as [S2 S].
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ [_] _)) in S.
  destruct S as [S3 S4].
  match type of S1 with rw_cells _ _ ?a _ => replace a with (FB + 256) in S1 by (cbn; lia) end.
  match type of S2 with rw_cells _ _ ?a _ => replace a with (FB + 368) in S2 by (cbn; lia) end.
  match type of S3 with rw_cells _ _ ?a _ => replace a with (FB + 400) in S3 by (cbn; lia) end.
  match type of S4 with rw_cells _ _ ?a _ => replace a with (FB + 448) in S4 by (cbn; lia) end.
  do 5 eexists. split; [exact S0|]. split; [exact S1|]. split; [exact S2|]. split; [exact S3| exact S4].
Qed.

(** the five pieces back into the locals' junk run (loc_split24's converse; st's and c's cells of any shape) *)
Lemma loc_join24 : forall {rc : runConstT} (m : mem) FB (j0 j1 j2 : list byte) (stc ccs : list cell),
  rw_cells psegs m (FB + 32) [CB 224 j0] -> rw_cells psegs m (FB + 256) stc -> cells_size stc = 112%nat ->
  rw_cells psegs m (FB + 368) [CB 32 j1] -> rw_cells psegs m (FB + 400) ccs -> cells_size ccs = 48%nat ->
  rw_cells psegs m (FB + 448) [CB 32 j2] ->
  exists bs, rw_cells psegs m (FB + A_FK_LOC) [CB A_FK_LOCSZ bs].
Proof.
  intros rc m FB j0 j1 j2 stc ccs H0 HS ES H1 HC EC H2.
  assert (H : rw_cells psegs m (FB + 32) ([CB 224 j0] ++ stc ++ [CB 32 j1] ++ ccs ++ [CB 32 j2])).
  { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)). split; [exact H0|].
    replace (FB + 32 + Z.of_nat (cells_size [CB 224 j0])) with (FB + 256) by (cbn; lia).
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)). split; [exact HS|].
    rewrite ES. replace (FB + 256 + Z.of_nat 112) with (FB + 368) by lia.
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)). split; [exact H1|].
    replace (FB + 368 + Z.of_nat (cells_size [CB 32 j1])) with (FB + 400) by (cbn; lia).
    apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)). split; [exact HC|].
    rewrite EC. replace (FB + 400 + Z.of_nat 48) with (FB + 448) by lia. exact H2. }
  pose proof (rw_cells_merge psegs m (FB + 32) [] ([CB 224 j0] ++ stc ++ [CB 32 j1] ++ ccs ++ [CB 32 j2]) []
                ltac:(rewrite app_nil_r; exact H)) as M.
  cbn [app] in M.
  assert (SZ : cells_size ([CB 224 j0] ++ stc ++ [CB 32 j1] ++ ccs ++ [CB 32 j2]) = A_FK_LOCSZ).
  { rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_size_app. rewrite ES, EC. reflexivity. }
  rewrite SZ in M. unfold A_FK_LOC. eexists. exact M.
Qed.

(** a 4-byte junk cell as a 4-byte word inside a cell list (A_isyncKitA.cb8_c8_inI's lines, F_fmt_fp_lib.le4_of_bytes) *)
Lemma cb4_c4_in24 : forall {rc : runConstT} (m : mem) A pre post bs, rw_cells psegs m A (pre ++ CB 4 bs :: post) ->
  rw_cells psegs m A (pre ++ C4 (le_bytes_to_word bs) :: post).
Proof.
  intros rc m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.F_fmt_fp_lib.le4_of_bytes by exact H2. exact Hb.
  - rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Cells.cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

(** the heap list grows by a grant: the old list is inside the new one *)
Lemma lba_incl24 : forall F LA LBL (NL : list ablk3), incl (LBa F LA LBL) (LBa F LA (NL ++ LBL)).
Proof.
  intros F LA LBL NL x Hx. unfold LBa in *. apply in_app_or in Hx. apply in_or_app.
  destruct Hx as [Hx|Hx]; [left| right; exact Hx]. rewrite !map_app in *.
  apply in_app_or in Hx. apply in_or_app. destruct Hx as [Hx|Hx]; [left; exact Hx| right].
  apply in_app_or in Hx. apply in_or_app. destruct Hx as [Hx|Hx]; [left; exact Hx| right].
  apply in_or_app. right. exact Hx.
Qed.

(** ---- LOCAL FORMS FOR THE ONE CLOSE (the patched DUA/Sp/A24A.v l.200-286's helpers, at the Orig homes) ---- *)
(** a block of the arena list and a block of LBL are distinct heap blocks (the heap list is NoDup) *)
Lemma lba_neq24 : forall F (LA LBL : list ablk3) x y, List.NoDup (LBa F LA LBL) -> In x LA -> In y LBL ->
  to_ablock x <> to_ablock y.
Proof.
  intros F LA LBL x y ND Hx Hy. unfold LBa in ND. apply List.NoDup_app_remove_r in ND. rewrite !map_app in ND.
  apply List.NoDup_app_remove_l in ND.
  exact (nodup_app_neq (map to_ablock LA) (map to_ablock LBL) _ _ ND (in_map _ _ _ Hx) (in_map _ _ _ Hy)).
Qed.

(** sc_win's payload block is the 4th from the arena's end, outside the payload arena *)
Lemma pay_arena_app4L24 : forall (LA0 : list ablk3) x1 x2 x3 x4, A_hsiteS.pay_arenaA (LA0 ++ [x1; x2; x3; x4]) = LA0.
Proof.
  intros LA0 x1 x2 x3 x4. unfold A_hsiteS.pay_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

(** the arena part of a NoDup heap list is NoDup *)
Lemma lba_LA_nodup24 : forall F (LA LBL : list ablk3), List.NoDup (LBa F LA LBL) -> List.NoDup (map to_ablock LA).
Proof.
  intros F LA LBL ND. unfold LBa in ND. apply List.NoDup_app_remove_r in ND. rewrite !map_app in ND.
  apply List.NoDup_app_remove_l in ND. apply List.NoDup_app_remove_r in ND. exact ND.
Qed.

(** ZtInvU.ztinv across a new window (LibRepU.ztinv_set_win's proof, at the ASan D-state) *)
Lemma ztinv_set_win24 : forall (d : DS) w, ZtInvU.ztinv d -> arr_len w = Z.of_N SC_WIN ->
  (forall j, 0 <= arr_get w j < 256) -> ZtInvU.ztinv (sd_t d (zt_set_win (d_t d) w)).
Proof.
  intros d w (HF & IB & DG & IH & IV & FT & XL & HR & IC & _ & DH) WL WG.
  unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS,
    ZtInvU.IHDR_VIEW, ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES,
    ZtInvU.DEF_HDRP in *.
  cbn [sd_t d_t d_h zt_set_win zt_heads zt_ibufs zt_ihdr zt_next_hid zt_win].
  split; [exact HF|]. split; [exact IB|]. split; [exact DG|]. split; [exact IH|]. split; [exact IV|].
  split; [exact FT|]. split; [exact XL|]. split; [exact HR|].
  split; [exact IC| split; [split; [exact WL| exact WG]| exact DH]].
Qed.

(** sc_win's payload block lies in the library arena (all but the last three arena blocks) *)
Lemma lib_arena_app4L24 : forall (LA0 : list ablk3) b4 b3 b2 b1, In b4 (lib_arenaA (LA0 ++ [b4; b3; b2; b1])).
Proof.
  intros LA0 b4 b3 b2 b1. unfold lib_arenaA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app_2. cbn [firstn]. apply in_or_app. right. left. reflexivity.
Qed.

(** a byte of a zero shadow run off the image: Some 0 *)
Lemma shz0_byte24 : forall {rc : runConstT} (m : mem) P len x, shz0 psegs m P len ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P len) -> AddrA.img_hi <= x -> m (Mem.wa x) = Some (Z_to_bv 8 0).
Proof.
  intros rc m P len x SZ Hx HI. unfold shz0, u8ro, bytes_at in SZ. destruct SZ as (H0 & H1 & H).
  rewrite repeat_length in H1.
  pose proof (H (Z.to_nat (x - shadow_of P)) ltac:(rewrite repeat_length; lia)) as E.
  rewrite Z2Nat.id in E by lia. replace (shadow_of P + (x - shadow_of P)) with x in E by lia.
  rewrite nth_error_repeat in E by lia.
  unfold mrd in E. destruct (m (Mem.wa x)) as [b|] eqn:Em; [exact E|].
  rewrite ref_seg_rom_none in E; [discriminate E|]. rewrite Mem.wa_unsigned by lia. right. exact HI.
Qed.

(** a range off the image whose every byte has a writable view is a stack run *)
Lemma stk_wv24 : forall {rc : runConstT} (m : mem) lo hi, AddrA.img_hi <= lo -> hi <= 2^64 ->
  (forall a, lo <= a < hi -> wview psegs m (Mem.wa a) <> None) -> stk psegs m lo hi.
Proof.
  intros rc m lo hi H0 H1 H. split; [lia|]. split; [exact H1|]. intros a Ha. split; [exact (H a Ha)|].
  pose proof (H a Ha) as W. rewrite ref_wview_overlay in W by (rewrite Mem.wa_unsigned by lia; lia).
  rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
  destruct (m (Mem.wa a)) as [b|]; [exists b; reflexivity| exfalso; apply W; reflexivity].
Qed.

Section InfBackA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation LR_FRAMEc := A_libfullA.lr_frame_full.
  #[local] Abbreviation LR_VM := A_libfullA.lr_vm_full.

  (** the arm-family equation (the patched text's Z24): THE SAME MODEL as the patched arm's *)
  Hypothesis Z24 : zstepD 24%N = ZArmsGen.op_inf_back (amallocD RESV) afreeD psa_so set_so_psa.
  (** the image ranges the closes read (arm 5's, word for word) *)
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the stage site (A_stageSo's statement over the opened invariant; its proof text A_stageA is not built over the
      contract set: a Section hypothesis, as the board says) *)
  Hypothesis STAGE : A_stageSo.stage_siteAo_stmt LIB hp AI glob_shzA.
  (** __asan_memset (memset(&st, 0, 112) and memset(&c + 8, 0, 32); arm 25's MSETF, word for word) *)
  Hypothesis MSETF : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.asan_memset_run6aF.
  (** infback.c's three calls as whole calls (the patched top's IBIW / ZIB / IBEW, at the Orig homes) *)
  Hypothesis IBIW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ibiwStmt.inflateBackInit_stmtA AI RESV.
  (** the note site (arm 25's NOTE, word for word) *)
  Hypothesis NOTE : A_nsiteS.note_siteA_stmt LIB hp AI glob_shzA.
  (** inflateBackInit_'s reads: the hook's counters in a client range (DISCHARGE: Orig.DUA.Sp.HookCiInstA.hook_ciA_drv
      at the instance's aci), the version string's first byte and its shadow (DISCHARGE: Orig.DUA.Sp.GlobInstA.vers_globA
      at the instance's glob_shzA = GlobShzA.glob_shz_tabA) *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  Hypothesis VERS : forall m, mem_inv psegs m -> glob_shzA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.

  (** A_pendGLA's other client-range laws (A_pendGLA.minvc_close_callLA_fpk's Section, word for word): laws of the heap
      interface's client ranges; DISCHARGE at the closure's AI (aci = ADslRanges.drv_img_ranges): no text found yet *)
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.

  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation LIBX := (librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation FKB24 cfk F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake cfk) (ac_fr F)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk)).

  (** LOCAL (the patched libkeep24's lines, at target_run's fake frame): a call that keeps every client address at sp
      but X, X in the hook's counters or in the fake frame, keeps librepAx's own footprint; the blocks' shadow is pinned
      by the heap before and after (A_sitesA.shadow_pin_hbA) *)
  Lemma libkeepL24 : forall F LA LBL sp (m m' : mem) (X : Z -> Prop) (d : DS) ps HA L RNG st0 L' RNG' st' LB' cfk,
    AHEAPa L RNG st0 (LBa F LA LBL) m -> In (FKB24 cfk F) (ac_fk F) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a, X a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a
                      \/ (ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk)) ->
    AHEAPa L' RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    LIBX m d ps LA LBL HA ->
    keepsA m m' (A_hputLS.lib_fpA ZtRepA.tfpA d ps LA LBL HA).
  Proof.
    intros F LA LBL sp m m' X d ps HA L RNG st0 L' RNG' st' LB' cfk HP INF ZP XB HP' INC LX.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL))
      by (intros b Hb; apply In_LBa_l; apply in_or_app; right; exact Hb).
    assert (INFK : In (FKB24 cfk F) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFK)
      as (F0 & _ & _).
    cbn in F0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in F0.
    (* a heap block of LA / LBL: client, apart from the fake frame and from the hook's counters *)
    assert (KBL : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros [[p A] n] a Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (INB _ Hb)
                    INFK ltac:(discriminate)) as DJ.
      cbn in DJ.
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, n)); split; [exact (INB _ Hb)| cbn; lia]|].
      intros Xa. destruct (XB a Xa) as [Hh|Hf]; [| lia].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    (* a block's shadow: pinned by the heap before and after *)
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP (INB _ Hb) HP' (INC _ (INB _ Hb)) Ha) as [E Wv].
      split; [exact E| intros _; exact Wv]. }
    (* dsl.c's statics and ihdr: client image (ACI_DSLC), apart from the hook's counters and from the fake frame *)
    assert (KST : forall a, statics_rngA a \/ ihdr_rangeA a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha. pose proof ACI_DSLC as (iv & IN & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      assert (R : AddrA.d_dsl_alloc_armed <= a < (AddrA.d_sc_win + 0x8)) by (unfold statics_rngA, ihdr_rangeA in Ha; lia).
      apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XB a Xa) as [Hh|Hf]; [| lia].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (LAI : forall b, In b (lib_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply A_pendCloseA.pay_arena_In; exact Hb).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply LibRepAP.bmapA_In; exact E).
    (* a slot's footprint: its payload in a payload-arena block, its state's blocks in LBL, their shadow *)
    assert (SLF : forall j a, (j < 16)%nat ->
              slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
              exists b, In b (LA ++ LBL) /\ ((ab3_addr b <= a < ab3_addr b + ab3_size b)
                                             \/ exists a', ab3_addr b <= a' < ab3_addr b + ab3_size b /\ a = shadow_of a')).
    { intros j a Hj HS. pose proof (SLOTS j Hj) as SR. unfold slot_repA in SR. unfold slot_fpA in HS.
      destruct SR as (_ & _ & SR).
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st1]|]; try contradiction.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left. lia.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left. lia.
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]].
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]]. }
    intros a Ha0 [HST|[HT|(j & Hj & HS)]].
    - exact (KST a (or_introl HST)).
    - destruct (A_libfullA.tfp_full m (d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)]; [exact (KST a (or_intror Hi))|].
      exact (KBL b a (LAI b Hb) Hr).
    - destruct (SLF j a Hj HS) as (b & Hb & [Hr|(a' & Hr & ->)]); [exact (KBL b a Hb Hr)| exact (KBS b a' Hb Hr)].
  Qed.

  (** LOCAL (the patched close_callF24's plan, at target_run's fake frame): the opened invariant across a library call
      that writes the hook's counters (X) and a range [l, h) of the arms' locals: the hybrid memory mh (the call's bytes
      on [l, h), the old ones elsewhere); A_inllwA.minvo_lwA from m to mh, A_pendGLA.minvc_close_callLA_fpk from mh to m' *)
  Lemma close_callL24 : forall (lr : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop)
      F RNG RNG' (d d' : DS) s s' (m m' : mem) c LA LBL NL errv sp (X : Z -> Prop) l h,
    actx_siteA F -> MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    ac_lo F <= sp -> sp <= ac_sp F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' ->
    ac_fr F + A_FK_LOC <= l -> l < h -> h <= V_A F ->
    (forall x : word, l <= bv_unsigned x < h -> m x <> None /\ m' x <> None) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a ->
       ~ X a -> ~ (l <= a < h) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    A_pendGLA.call_X_okLA LA LBL X ->
    (forall a, X a -> (exists b, In b LA /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
                      \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a) ->
    AHEAPa (ac_L F) RNG' (psa_m s') (LBa F LA (NL ++ LBL)) m' -> psa_so s' = psa_so s ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' -> mem_inv psegs m' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    vm_rel hp (ac_pay F) (ac_cfg F) d' c -> vm_wf d' ->
    d_arena d' = d_arena d -> d_t d' = d_t d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d ->
    lr m' d' (pws c) LA (NL ++ LBL) ->
    MemInvAo lr hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv /\ presFA AI F (winArmA F) m m'.
  Proof.
    intros lr F RNG RNG' d d' s s' m m' c LA LBL NL errv sp X l h AOK MO SPL SPS FPLE L0 L1 L2 MPH ZP XOK XB
           HP' SOE AEF' MI' RT' ST' REL' WF' EAR ET EP EC LR'.
    pose proof MO as (_ & _ & _ & _ & _ & HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI0 & _).
    fold (LBa F LA LBL) in HP.
    set (mh := fun x : word => if ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool then m' x else m x).
    assert (EIN : forall x : word, l <= bv_unsigned x < h -> mh x = m' x).
    { intros x Hx. unfold mh. replace ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool with true; [reflexivity|].
      symmetry. apply andb_true_iff. split; [apply Z.leb_le| apply Z.ltb_lt]; lia. }
    assert (EOUT : forall x : word, ~ (l <= bv_unsigned x < h) -> mh x = m x).
    { intros x Hx. unfold mh. replace ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool with false; [reflexivity|].
      symmetry. apply andb_false_iff.
      destruct (Z_le_gt_dec l (bv_unsigned x)); [right; apply Z.ltb_ge; lia| left; apply Z.leb_gt; lia]. }
    assert (WVS : forall (mm : mem) x, mm x <> None -> wview psegs mm x <> None).
    { intros mm x Hx. unfold wview. destruct (mm x) eqn:E; [discriminate| contradiction]. }
    assert (WVE : forall (m1 m2 : mem) x, m1 x = m2 x -> wview psegs m1 x = wview psegs m2 x)
      by (intros m1 m2 x E; unfold wview; rewrite E; reflexivity).
    assert (MUh : munch [(l, h)] m mh) by (intros x Hx; cbn [outside] in Hx; apply EOUT; lia).
    assert (WMh : wmono psegs m mh).
    { intros x Hx. destruct (Z_le_gt_dec l (bv_unsigned x)) as [X1|X1];
        [destruct (Z_lt_ge_dec (bv_unsigned x) h) as [X2|X2]|].
      - rewrite (WVE mh m' x (EIN x ltac:(lia))). apply WVS. exact (proj2 (MPH x ltac:(lia))).
      - rewrite (WVE mh m x (EOUT x ltac:(lia))). exact Hx.
      - rewrite (WVE mh m x (EOUT x ltac:(lia))). exact Hx. }
    assert (MIh : mem_inv psegs mh).
    { intros x b Hx. unfold mh in Hx.
      destruct ((l <=? bv_unsigned x) && (bv_unsigned x <? h))%bool; [exact (MI' x b Hx)| exact (MI0 x b Hx)]. }
    assert (LPh : A_inllwA.lw_piecesA F [(l, h)])
      by (unfold A_inllwA.lw_piecesA; constructor; [cbn [fst snd]; left; lia| constructor]).
    destruct (A_inllwA.minvo_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG d s m mh c LA LBL errv
                [(l, h)] AOK MO MUh WMh MIh LPh) as (MOh & PRh).
    pose proof MOh as (_ & _ & _ & _ & _ & HPh & _).
    fold (LBa F LA LBL) in HPh.
    (* the call's frame from the hybrid *)
    assert (ZPh : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
              m' (Mem.wa a) = mh (Mem.wa a) /\ (wview psegs mh (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha HC HX. destruct (Z_le_gt_dec l a) as [X1|X1]; [destruct (Z_lt_ge_dec a h) as [X2|X2]|].
      - assert (IN : l <= bv_unsigned (Mem.wa a) < h) by (rewrite Mem.wa_unsigned by exact Ha; lia).
        rewrite (EIN _ IN). split; [reflexivity|]. intros W1. rewrite (WVE mh m' (Mem.wa a) (EIN _ IN)) in W1. exact W1.
      - assert (OUT : ~ (l <= bv_unsigned (Mem.wa a) < h)) by (rewrite Mem.wa_unsigned by exact Ha; lia).
        rewrite (EOUT _ OUT), (WVE mh m (Mem.wa a) (EOUT _ OUT)). exact (ZP a Ha HC HX ltac:(lia)).
      - assert (OUT : ~ (l <= bv_unsigned (Mem.wa a) < h)) by (rewrite Mem.wa_unsigned by exact Ha; lia).
        rewrite (EOUT _ OUT), (WVE mh m (Mem.wa a) (EOUT _ OUT)). exact (ZP a Ha HC HX ltac:(lia)). }
    assert (MOc : MemInvAo lr hp AI glob_shzA F RNG' d' s' m' c LA (NL ++ LBL) errv).
    { eapply (A_pendGLA.minvc_close_callLA_fpk LIB hp AI glob_shzA).
      all: first [ exact GS_ACI | exact ACI_DSLC | exact ACI_ERRNO | exact ACI_GOTSTD | exact ACI_STDC | exact ACI_AUXV
                 | exact ACI_FILE | exact ACI_BUF | exact ACI_SSP | exact ACI_BUFH | exact ACI_RSEG
                 | exact AOK | exact MOh | exact SPL | exact SPS | exact FPLE | exact ZPh | exact XOK | exact HP' | exact SOE
                 | exact AEF' | exact MI' | exact RT' | exact ST' | exact REL' | exact WF' | exact EAR | exact ET | exact EP
                 | exact EC | exact LR' | idtac ]. }
    assert (PRc : presFA AI F (winVA F) mh m').
    { eapply (A_copyTA.presF_callXA AI F RNG RNG' s s' LA LBL NL sp mh m' X);
        [ exact AOK | exact HPh | exact HP' | exact SPL | exact SPS | exact ZPh | exact XB ]. }
    split; [exact MOc|].
    eapply ASpPres.presFA_trans; [exact PRh|].
    eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRc|].
    intros a Ha. unfold winVA, winArmA, V_A, A_V_OFF, A_FK_LOC in *. lia.
  Qed.

  (** two word cells at one address hold one word (      's A7_getdictA.C8_det7, its lines) *)
  Lemma C8_det24 : forall m A (w w' : word), rw_cells psegs m A [C8 w] -> ro_cells psegs m A [C8 w'] -> w = w'.
  Proof.
    intros m A w w' [[_ B1] _] [_ B2]. cbn [cells_bytes cbytes] in B1, B2. rewrite app_nil_r in B1, B2.
    destruct B1 as (_ & _ & H1). destruct B2 as (_ & _ & H2).
    assert (E : le8 w = le8 w').
    { apply nth_error_ext. intros i. destruct (Nat.lt_ge_cases i 8) as [Hi|Hi].
      - rewrite <- (H1 i ltac:(rewrite length_le8; exact Hi)). apply (H2 i ltac:(rewrite length_le8; exact Hi)).
      - rewrite (proj2 (nth_error_None (le8 w) i)) by (rewrite length_le8; exact Hi).
        rewrite (proj2 (nth_error_None (le8 w') i)) by (rewrite length_le8; exact Hi). reflexivity. }
    rewrite <- (le_bytes_to_word_le8 w), <- (le_bytes_to_word_le8 w'), E. reflexivity.
  Qed.

  (** heap blocks lie apart from the fake region (a law of the heap interface;       's arm 7 HEAPFK, word for word;
      DISCHARGE at the closure's AI: none found) *)
  (** inflateBack as one call (the patched top's ZIB, at the Orig home) *)
  Hypothesis ZIB : ZiBackStmtA.inflateBack_stmtA AI.
  (** inflateBackEnd as one call (the patched top's IBEW, at the Orig home) *)
  Hypothesis IBEW : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_ibewStmt.inflateBackEnd_stmtA AI RESV.
  (** infback.c's and inftrees.c's tables through their shadow (DISCHARGE: Orig.DUA.Sp.GlobInstA.ibtab_globA at the
      instance's glob_shzA) *)
  Hypothesis IBTAB_A : forall m, mem_inv psegs m -> glob_shzA m ->
    shz0 psegs m ZiBackStmtA.IB_LENFIX_A 2048 /\ shz0 psegs m ZiBackStmtA.IB_DISTFIX_A 128
    /\ shz psegs m ZiBackStmtA.IB_ORDER_A 38
    /\ shz psegs m AddrA.d_inflate_table__lbase 62 /\ shz psegs m AddrA.d_inflate_table__lext 62
    /\ shz0 psegs m AddrA.d_inflate_table__dbase 64 /\ shz0 psegs m AddrA.d_inflate_table__dext 64.
  Hypothesis HEAPFK : forall L RNG st LB m p A n, AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A.

  (** LOCAL (the patched blk_win24 / blk_all24, at the Orig homes): a slice of a live heap block, everything
      inflateBack_stmtA asks of a buffer *)
  Lemma blk_win24 : forall L RNG st LB (m : mem) p A n P len,
    AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> 0 < len -> P + len <= A + n ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P len /\ ZiBackStmtA.win_shA RNG P len
    /\ amem_rng P len /\ AddrA.img_hi <= P.
  Proof.
    intros L RNG st LB m p A n P len HP IN H1 H2 H3.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (NB & (ABK & N0 & ATP & A16) & RA & RS & ASH & WR & _ & (RLO & RHI & RL & RH & RLA & RHA & RRS & RWS)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in RRS, RWS.
    rewrite !Z.shiftr_div_pow2 in RRS, RWS by lia. change (2 ^ 3) with 8 in RRS, RWS.
    assert (RLHI : RLO + 64 <= RHI) by (clear - RLA RHA NB; lia).
    split; [| split; [| split]].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split.
      { unfold amem_rng, HIGHMEM_LO, SHB. clear - ABK ATP H1 H2 H3 AH. lia. }
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AREQMAX in NB; lia|].
      exists RLO, RHI. split; [clear - RL; Z.div_mod_to_equations; lia|]. split; [clear - RH; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold shw.
      replace (Z.of_nat (nshz RLO (RHI - RLO))) with ((RHI - RLO) / 8).
      + replace (shadow_of RLO) with (2147450880 + RLO / 8) by (rewrite shadow_of_div; unfold SHB; lia).
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in RWS. exact RWS.
      + unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - RLHI; Z.div_mod_to_equations; lia). clear - RL RH RLHI. Z.div_mod_to_equations. lia.
    - unfold ZiBackStmtA.win_shA. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RRS| |];
        rewrite !shadow_of_div; unfold SHB; clear - RL RH RLA RHA H1 H2 H3 RLHI; Z.div_mod_to_equations; lia.
    - unfold amem_rng, HIGHMEM_LO, SHB. clear - ABK ATP H1 H2 H3 AH. lia.
    - clear - ABK H1. lia.
  Qed.

  Lemma blk_all24 : forall L RNG st LB (m : mem) p A n P len,
    AHEAPa L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> 0 < len -> P + len <= A + n ->
    shz psegs m P len /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m P len /\ amem_rng P len
    /\ AddrA.img_hi <= P /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG P len
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P len))
    /\ ZiBackStmtA.win_shA RNG P len /\ A mod 16 = 0.
  Proof.
    intros L RNG st LB m p A n P len HP IN H1 H2 H3.
    pose proof (@ATOP_hi rc) as AH.
    destruct (blk_win24 L RNG st LB m p A n P len HP IN H1 H2 H3) as (AW & WS & AM & IH).
    destruct (A_hsiteA.blk_rng_subA AI L RNG st LB m p A n P len HP IN H1 H3 H2) as (R1 & R2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN)
      as (_ & (ABK & N0 & ATP & A16) & _ & _ & ASH & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ABK.
    split; [| exact (conj AW (conj AM (conj IH (conj R1 (conj R2 (conj WS A16))))))].
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShzHeapA.shz_of_ablock_any psegs m A n P len ASH);
      [clear - ABK; lia| clear - ATP AH; lia| clear - A16; Z.div_mod_to_equations; lia| exact H1| exact H3| exact H2].
  Qed.

  (** ---- LOCAL FORMS FOR THE ONE CLOSE (the patched DUA/Sp/A24A.v's libkeep24 / win_apart24 / lrx_win_updA /
      LIBW24 / minvo_setwin24 / aclient_incl24, at the Orig homes; the laws they read are discharged: SREP_*_FRAME_A by
      Orig.DUA.LibRepFullA.rep_lawsA_full, TREP_WIN_SET_A / TREP_WIN_TFP_A by Orig.DUA.ZtWinPfA.trepA_win_set_ok /
      trepA_win_tfp_ok) ---- *)
  (** a client address at sp is one at every lower sp' and of every larger heap list *)
  Lemma acl_mono24 : forall LB LB' sp sp' a, incl LB LB' -> sp' <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB' sp' a.
  Proof.
    intros LB LB' sp sp' a INC SPL [H|[H|[(b & Hb & Hr)|(a' & [H|[H|(c & A & n & Hb & Hr)]] & E)]]].
    - left; lia.
    - right; left; exact H.
    - right; right; left. exists b. split; [apply INC; exact Hb| exact Hr].
    - right; right; right. exists a'. split; [left; exact H| exact E].
    - right; right; right. exists a'. split; [right; left; exact H| exact E].
    - right; right; right. exists a'. split; [right; right; exists c, A, n; split; [apply INC; exact Hb| exact Hr]| exact E].
  Qed.

  (** a client address of a heap list lies below ATOP (the image, the blocks, every shadow) or at / above sp *)
  Lemma acl_lo24 : forall L RNG st LB (m : mem) sp a, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    (0 <= a < ATOP) \/ (sp <= a < 2^47).
  Proof.
    intros L RNG st LB m sp a HP [H|[(iv & INiv & IVL & IVH)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
    - right; exact H.
    - left. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv INiv) as I1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv INiv) as I2.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in I1. pose proof (@ATOP_lo rc) as AL. lia.
    - left. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb)
        as (B0 & _ & B1).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia.
    - left. pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      assert (A'R : 0 <= a' < 2^47).
      { destruct Ha' as [H|[(iv & INiv & IVL & IVH)|(cc & Ac & nc & Hbc & Hrc)]]; [lia| |].
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv INiv) as I1.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv INiv) as I2.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in I1. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hbc)
            as (B0 & _ & B1).
          cbn in B0, B1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
  Qed.

  (** libkeepL24 with a range W left out of the conclusion (the patched libkeep24's W): X lies in the hook's counters,
      in W or in the fake frame *)
  Lemma libkeepWL24 : forall F LA LBL sp (m m' : mem) (X W : Z -> Prop) (d : DS) ps HA L RNG st0 L' RNG' st' LB' cfk,
    AHEAPa L RNG st0 (LBa F LA LBL) m -> In (FKB24 cfk F) (ac_fk F) ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    (forall a, X a -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a \/ W a
                      \/ (ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk)) ->
    AHEAPa L' RNG' st' LB' m' -> incl (LBa F LA LBL) LB' ->
    LIBX m d ps LA LBL HA ->
    keepsA m m' (fun a => A_hputLS.lib_fpA ZtRepA.tfpA d ps LA LBL HA a /\ ~ W a).
  Proof.
    intros F LA LBL sp m m' X W d ps HA L RNG st0 L' RNG' st' LB' cfk HP INF ZP XB HP' INC LX.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (LBa F LA LBL))
      by (intros b Hb; apply In_LBa_l; apply in_or_app; right; exact Hb).
    assert (INFK : In (FKB24 cfk F) (LBa F LA LBL)) by (apply In_LBa_fk; exact INF).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INFK)
      as (F0 & _ & _).
    cbn in F0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in F0.
    assert (KBL : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b -> ~ W a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros [[p A] n] a Hb Ha NW. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP (INB _ Hb)
                    INFK ltac:(discriminate)) as DJ.
      cbn in DJ.
      apply ZP; [lia| right; right; left; exists (to_ablock (p, A, n)); split; [exact (INB _ Hb)| cbn; lia]|].
      intros Xa. destruct (XB a Xa) as [Hh|[Hw|Hf]]; [| exact (NW Hw)| lia].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP (INB _ Hb) HP' (INC _ (INB _ Hb)) Ha) as [E Wv].
      split; [exact E| intros _; exact Wv]. }
    assert (KST : forall a, statics_rngA a \/ ihdr_rangeA a -> ~ W a ->
                  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
    { intros a Ha NW. pose proof ACI_DSLC as (iv & IN & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      assert (R : AddrA.d_dsl_alloc_armed <= a < (AddrA.d_sc_win + 0x8)) by (unfold statics_rngA, ihdr_rangeA in Ha; lia).
      apply ZP; [lia| right; left; exists iv; split; [exact IN| lia]|].
      intros Xa. destruct (XB a Xa) as [Hh|[Hw|Hf]]; [| exact (NW Hw)| lia].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. lia. }
    assert (LAI : forall b, In b (lib_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
    assert (PAI : forall b, In b (A_hsiteS.pay_arenaA LA) -> In b (LA ++ LBL))
      by (intros b Hb; apply in_or_app; left; apply A_pendCloseA.pay_arena_In; exact Hb).
    assert (LBI : forall b blk', bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; eapply LibRepAP.bmapA_In; exact E).
    assert (SLF : forall j a, (j < 16)%nat ->
              slot_fpA (bmapA (d_blocks d) LBL) (nth j ps 0) (nth j (d_h d) h_empty) a ->
              exists b, In b (LA ++ LBL) /\ ((ab3_addr b <= a < ab3_addr b + ab3_size b)
                                             \/ exists a', ab3_addr b <= a' < ab3_addr b + ab3_size b /\ a = shadow_of a')).
    { intros j a Hj HS. pose proof (SLOTS j Hj) as SR. unfold slot_repA in SR. unfold slot_fpA in HS.
      destruct SR as (_ & _ & SR).
      destruct (h_p (nth j (d_h d) h_empty)) as [[bs|bs|z ds|z st1]|]; try contradiction.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left. lia.
      - destruct SR as (_ & _ & (b & Hb & Ew & Hn)). exists b. split; [exact (PAI b Hb)|]. left. lia.
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]].
      - destruct SR as ((b & Hb & Ew & Hn) & _).
        destruct HS as [[Hs|(b' & blk' & Hb' & E' & Hr')]|(a' & [Hs|(b' & blk' & Hb' & E' & Hr')] & ->)].
        + exists b. split; [exact (PAI b Hb)|]. left. unfold fp_strmA in Hs. lia.
        + exists blk'. split; [exact (LBI b' blk' E')| left; exact Hr'].
        + exists b. split; [exact (PAI b Hb)|]. right. exists a'. unfold fp_strmA in Hs. split; [lia| reflexivity].
        + exists blk'. split; [exact (LBI b' blk' E')| right; exists a'; split; [exact Hr'| reflexivity]]. }
    intros a Ha0 [[HST|[HT|(j & Hj & HS)]] NW].
    - exact (KST a (or_introl HST) NW).
    - destruct (A_libfullA.tfp_full m (d_t d) LA HA a TR HT) as [Hi|(b & Hb & Hr)]; [exact (KST a (or_intror Hi) NW)|].
      exact (KBL b a (LAI b Hb) Hr NW).
    - destruct (SLF j a Hj HS) as (b & Hb & [Hr|(a' & Hr & ->)]); [exact (KBL b a Hb Hr NW)| exact (KBS b a' Hb Hr)].
  Qed.

  (** no slot's footprint meets sc_win's payload (the patched win_apart24) *)
  Lemma win_apart24 : forall L RNG st F (m : mem) (d : DS) ps LA LBL HA LA0 p4 A4 b3 b2 b1 i a,
    AHEAPa L RNG st (LBa F LA LBL) m -> LIBX m d ps LA LBL HA ->
    LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] -> (i < 16)%nat ->
    slot_fpA (bmapA (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a ->
    ~ (A4 + 16 <= a < A4 + 16 + ZiBackStmtA.WIN_A).
  Proof.
    intros L RNG st F m d ps LA LBL HA LA0 p4 A4 b3 b2 b1 i a HP LX ELA Hi Ha Hw.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (INw : In (p4, A4, 32784) LA) by (rewrite ELA; apply in_or_app; right; left; reflexivity).
    assert (INwL : In (to_ablock (p4, A4, 32784)) (LBa F LA LBL))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INw).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p4, A4, 32784) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INw)) as (WK & _ & WT).
    unfold ab3_addr, ab3_size in WK, WT. cbn [fst snd] in WK, WT.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in WK.
    unfold ZiBackStmtA.WIN_A in Hw.
    assert (BR : forall bl x, In bl (ac_lb F ++ LA ++ LBL) -> ab3_addr bl <= x < ab3_addr bl + ab3_size bl -> 0 <= x < ATOP).
    { intros bl x Hbl Hx. pose proof (blkA_range AI _ _ _ F LA LBL m bl HP Hbl) as (BK & _ & BT).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BK. lia. }
    assert (OTH : forall bl, In bl (ac_lb F ++ LA ++ LBL) -> to_ablock bl <> to_ablock (p4, A4, 32784) ->
                  ab3_addr bl <= a < ab3_addr bl + ab3_size bl -> False).
    { intros [[pb Ab] nb'] Hb NE Hr.
      assert (INb : In (to_ablock (pb, Ab, nb')) (LBa F LA LBL)) by (apply In_LBa_l; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP INb INwL NE)
        as DJ.
      cbn in DJ. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr. lia. }
    assert (PAYB : forall pv n, in_lib_arenaA LA pv n -> pv <= a < pv + n -> False).
    { intros pv n (pb & Hpb & Epv & Hn) Hr. rewrite ELA, pay_arena_app4L24 in Hpb.
      apply (OTH pb); [apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; left; exact Hpb| |lia].
      pose proof (lba_LA_nodup24 F LA LBL ND) as NDA. rewrite ELA, map_app in NDA.
      exact (nodup_app_neq _ _ _ _ NDA (in_map _ _ _ Hpb) (or_introl eq_refl)). }
    assert (PAYS : forall pv n a', in_lib_arenaA LA pv n -> pv <= a' < pv + n -> 0 <= a' < ATOP).
    { intros pv n a' (pb & Hpb & Epv & Hn) Hr. rewrite ELA, pay_arena_app4L24 in Hpb.
      apply (BR pb); [apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; left; exact Hpb| lia]. }
    assert (LBK : forall bl, In bl LBL -> ab3_addr bl <= a < ab3_addr bl + ab3_size bl -> False).
    { intros bl Hbl Hr. apply (OTH bl); [apply in_or_app; right; apply in_or_app; right; exact Hbl| |exact Hr].
      intros E. exact (lba_neq24 F LA LBL _ _ ND INw Hbl (eq_sym E)). }
    assert (SHD : forall a', 0 <= a' < ATOP -> a = shadow_of a' -> False).
    { intros a' Ha' ->. rewrite shadow_of_div in Hw. unfold SHB in Hw. clear - Ha' Hw WK WT AH. Z.div_mod_to_equations. lia. }
    pose proof LX as (_ & (_ & SLOTS) & _). destruct (SLOTS i Hi) as (_ & _ & SR). unfold slot_fpA in Ha.
    destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st']|]; [ | | | | exact Ha].
    - destruct SR as (_ & _ & IA). exact (PAYB _ _ IA Ha).
    - destruct SR as (_ & _ & IA). exact (PAYB _ _ IA Ha).
    - destruct SR as (IA & _).
      destruct Ha as [[Hs|(b & blk & _ & E & Hr)]|(a' & [Hs|(b & blk & _ & E & Hr)] & Ea)].
      + unfold fp_strmA in Hs. exact (PAYB _ _ IA Hs).
      + exact (LBK blk (LibRepAP.bmapA_In _ _ _ _ E) Hr).
      + unfold fp_strmA in Hs. exact (SHD a' (PAYS _ _ _ IA Hs) Ea).
      + refine (SHD a' (BR blk a' _ Hr) Ea).
        apply in_or_app; right; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ E).
    - destruct SR as (IA & _).
      destruct Ha as [[Hs|(b & blk & _ & E & Hr)]|(a' & [Hs|(b & blk & _ & E & Hr)] & Ea)].
      + unfold fp_strmA in Hs. exact (PAYB _ _ IA Hs).
      + exact (LBK blk (LibRepAP.bmapA_In _ _ _ _ E) Hr).
      + unfold fp_strmA in Hs. exact (SHD a' (PAYS _ _ _ IA Hs) Ea).
      + refine (SHD a' (BR blk a' _ Hr) Ea).
        apply in_or_app; right; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ E).
  Qed.

  (** a new window: the library's representation with zt_win replaced (the patched lrx_win_updA) *)
  Lemma lrx_win_updA24 : forall L RNG st F (m m' : mem) (d : DS) ps LA LBL HA (w : arr) LA0 p4 A4 b3 b2 b1,
    AHEAPa L RNG st (LBa F LA LBL) m -> LIBX m d ps LA LBL HA ->
    LA = LA0 ++ [(p4, A4, 32784); b3; b2; b1] ->
    rw_cells psegs m' (A4 + 16) [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice w 0 ZiBackStmtA.WIN_A))] ->
    keepsA m m' (fun a => A_hputLS.lib_fpA ZtRepA.tfpA d ps LA LBL HA a /\ ~ (A4 + 16 <= a < A4 + 16 + ZiBackStmtA.WIN_A)) ->
    arr_len w = ZiBackStmtA.WIN_A -> (forall j, 0 <= arr_get w j < 256) ->
    LIBX m' (sd_t d (zt_set_win (d_t d) w)) ps LA LBL HA.
  Proof.
    intros L RNG st F m m' d ps LA LBL HA w LA0 p4 A4 b3 b2 b1 HP LX ELA WC KP WL WG.
    pose proof LX as LX0.
    destruct LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    assert (INw : In (p4, A4, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p4, A4, 32784) HP INw) as (WK & _ & _).
    unfold ab3_addr, ab3_size in WK. cbn [fst snd] in WK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in WK.
    assert (KS : forall a, statics_rngA a -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha. assert (R : 0 <= a < 2^64) by (unfold statics_rngA in Ha; lia).
      refine (proj1 (KP a R (conj (or_introl Ha) _))). unfold statics_rngA in Ha. unfold ZiBackStmtA.WIN_A. lia. }
    assert (RCK : forall A0 cs, rw_cells psegs m A0 cs ->
                  (forall a, A0 <= a < A0 + Z.of_nat (cells_size cs) -> statics_rngA a) -> rw_cells psegs m' A0 cs).
    { intros A0 cs RC HR. eapply A_hsiteA.rw_cells_agreeA; [exact RC|].
      intros a Ha. apply KS. apply HR. exact Ha. }
    split; [split|].
    { destruct STA as ((armed & AR & C1) & (w1 & C2) & (w2 & C3) & (w3 & C4) & (w4 & C5)).
      split; [exists armed; split; [exact AR| apply (RCK _ _ C1); intros a Ha; cbn in Ha; unfold statics_rngA; lia]|].
      split; [exists w1; apply (RCK _ _ C2); intros a Ha; cbn in Ha; unfold statics_rngA; lia|].
      split; [exists w2; apply (RCK _ _ C3); intros a Ha; cbn in Ha; unfold statics_rngA; lia|].
      split; [exists w3; apply (RCK _ _ C4); intros a Ha; cbn in Ha; unfold statics_rngA; lia|].
      exists w4; apply (RCK _ _ C5); intros a Ha; cbn in Ha; unfold statics_rngA; lia. }
    { unfold fa_ready1A in *. apply (RCK _ _ FR1). intros a Ha. cbn in Ha. unfold statics_rngA. lia. }
    split; [split|].
    { cbn [d_t sd_t].
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtWinPfA.trepA_win_set_ok m m' (d_t d) LA HA LA0 p4 A4 b3 b2 b1 w
               TR ELA ltac:(clear - WK; lia) WL WG WC).
      intros a Ha [Ht Hw]. exact (KP a Ha (conj (or_intror (or_introl Ht)) Hw)). }
    { intros i Hi. cbn [d_h d_blocks sd_t]. pose proof (SLOTS i Hi) as SR. unfold slot_repA in SR |- *.
      destruct SR as (K1 & K2 & SR). split; [exact K1|]. split; [exact K2|].
      assert (KF : forall a, 0 <= a < 2^64 -> slot_fpA (bmapA (d_blocks d) LBL) (nth i ps 0) (nth i (d_h d) h_empty) a ->
                   m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)).
      { intros a Ha Hs. apply KP; [exact Ha|]. split; [right; right; exists i; split; [exact Hi| exact Hs]|].
        exact (win_apart24 L RNG st F m d ps LA LBL HA LA0 p4 A4 b3 b2 b1 i a HP LX0 ELA Hi Hs). }
      unfold slot_fpA in KF.
      destruct (h_p (nth i (d_h d) h_empty)) as [[bs|bs|z ds|z st']|]; [| | | | exact I].
      - destruct SR as (Hn & BA & IA). split; [exact Hn|]. split; [| exact IA].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact BA|]. intros j Hj.
        unfold to_bytes in Hj. rewrite length_map in Hj. pose proof BA as (B0 & B1 & _).
        unfold to_bytes in B1. rewrite length_map in B1.
        destruct (KF (nth i ps 0 + Z.of_nat j) ltac:(lia) ltac:(unfold zlength; lia)) as [E _].
        unfold mrd. rewrite E. reflexivity.
      - destruct SR as (Hn & BA & IA). split; [exact Hn|]. split; [| exact IA].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.bytes_at_keep; [exact BA|]. intros j Hj.
        unfold to_bytes in Hj. rewrite length_map in Hj. pose proof BA as (B0 & B1 & _).
        unfold to_bytes in B1. rewrite length_map in B1.
        destruct (KF (nth i ps 0 + Z.of_nat j) ltac:(lia) ltac:(unfold zlength; lia)) as [E _].
        unfold mrd. rewrite E. reflexivity.
      - destruct SR as (IA & SRp). split; [exact IA|].
        apply ((proj1 LibRepFullA.rep_lawsA_full) m m' _ HA _ z ds SRp). intros a Ha Hs. exact (KF a Ha Hs).
      - destruct SR as (IA & SRp). split; [exact IA|].
        apply ((proj1 (proj2 LibRepFullA.rep_lawsA_full)) m m' _ HA _ z st' SRp). intros a Ha Hs. exact (KF a Ha Hs). }
    split; [exact LRL|]. split; [exact PERM|].
    split.
    { intros i a Hi HL Fa Ta. cbn [d_t sd_t] in Ta.
      apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtWinPfA.trepA_win_tfp_ok (d_t d) w LA HA a)) in Ta.
      exact (SAP i a Hi HL Fa Ta). }
    split; [exact LEN4|]. split; [exact HL16|]. split; [exact PL16|]. split; [exact SWA|].
    split; [exact (ztinv_set_win24 d w ZTI WL WG)|].
    intros i a bs Hi HB Fa Ta. cbn [d_t sd_t] in Ta.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtWinPfA.trepA_win_tfp_ok (d_t d) w LA HA a)) in Ta.
    exact (BTA i a bs Hi HB Fa Ta).
  Qed.

  (** LIB at the D-state with the window [w] put in: the close runs at the old window with LIBW24 (close_callL24 keeps
      d_t), minvo_setwin24 puts the new window into the D-state afterwards (the patched LIBW24 / minvo_setwin24) *)
  Definition LIBW24 (w : arr) : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop :=
    fun m d ps LA LBL => LIB m (sd_t d (zt_set_win (d_t d) w)) ps LA LBL.

  Lemma minvo_setwin24 : forall w F RNG (d : DS) s m c LA LBL errv,
    MemInvAo (LIBW24 w) hp AI glob_shzA F RNG d s m c LA LBL errv ->
    MemInvAo LIB hp AI glob_shzA F RNG (sd_t d (zt_set_win (d_t d) w)) s m c LA LBL errv.
  Proof.
    intros w F RNG d s m c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                                        & SPC & MI & STK & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    split; [exact V|]. split; [exact REL|]. split; [destruct WF; constructor; cbn; assumption|].
    split; [exact CH|]. split; [exact SCR|]. split; [exact HP|]. split; [exact LR|]. split; [exact AEF|].
    exact (conj SO (conj PAY (conj CFG (conj IB1 (conj IB2 (conj IB3 (conj ERR (conj SPC (conj MI (conj STK (conj AUX
             (conj RT (conj SZS (conj SW (conj SZV (conj GS (conj VH PEN))))))))))))))))).
  Qed.

  (**           (   ): the 11-15 V_below_frameA of Sp/A_tr_closeA (l.446-457), dropped by the r2 text; word for word *)
  Lemma V_below_frame24 : forall F, actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE ->
    0 <= ac_fr F /\ V_A F + 648 <= ac_lo F /\ V_A F + 648 <= ac_s1 F /\ 0 <= ac_s1 F /\ ac_s1 F + 704 <= 2^64.
  Proof.
    intros F AOK ESP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
    unfold V_A, A_V_OFF, A_V_SIZE, ARM_STACK_A, A_TRF_SIZE in *. lia.
  Qed.

  (**           (    , Qed split): the tail of inf_back_A from its line 1856 on, stated over its context there (a Show dump) *)
  (**           (    , Qed split): the tail of inf_back_A_s from its line 2186 on, stated over its context there (a Show dump) *)
  Lemma inf_back_A_cl :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (hv sn st h2 : word),
    forall (fsv : list cell),
    forall (s0 a0 s3 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (FSV : cells_size fsv = 104%nat),
    let X4 : ascrA := X in
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < Z.of_nat (length (d_prog d))),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (RV14 : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (LA LBL : list ablk3),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (IB2 : ac_cfg F + Z.of_nat (length (d_cfg d)) <= ac_pay F),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (AOKS : actx_siteA F),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (FIMGS : ExecF.rng RNG (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = Z.of_nat (length (d_prog d))),
    forall (E3 : mv_pc c = d_pc d),
    forall (E4 : mv_op_off c = d_op_off d),
    forall (E5 : mv_frame_end c = d_fe d),
    forall (Erest : mv_cfg c = ac_cfg F ∧ mv_cfg_len c = Z.of_nat (length (d_cfg d)) ∧ mv_repeats c = d_repeats d ∧ mv_terse c = zb (d_terse d) ∧ mv_step_max c = d_step_max d ∧ mv_budget c = d_budget d ∧ mv_steps c = d_steps d ∧ mv_n_ok c = d_n_ok d ∧ mv_n_liberr c = d_n_liberr d ∧ mv_n_skip c = d_n_skip d ∧ mv_saw_liberr c = zb (d_saw_liberr d) ∧ mv_last_rc c = d_last_rc d ∧ mv_n_chk c = d_n_chk d ∧ mv_n_fail c = d_n_fail d ∧ mv_failed c = zb (d_failed d) ∧ mv_alloc_base c = d_alloc_base d ∧ mv_out_bytes c = d_out_bytes d ∧ mv_out_written c = d_out_written d ∧ mv_digest c = d_digest d ∧ mv_rng c = d_rng d ∧ mv_live c = d_live d ∧ hs_rel hp (d_h d) (mv_h c) ∧ mv_bits c = d_bits d ∧ mv_nbits c = d_nbits d),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (S1a : ac_lo F + (131072 - 704) <= ac_s1 F),
    forall (S1b : ac_s1 F + 704 <= 2 ^ 47),
    forall (S1c : ATOP + 4096 <= ac_lo F),
    forall (S1d : 0 <= ac_s1 F),
    forall (FBL : 6529024 <= ac_fr F ∧ ac_fr F + 1128 <= ATOP),
    forall (VLO38 : V_A F + 648 <= ac_lo F),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (d1 : DS),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeepA d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (PC1 : d_pc d1 <= d_fe d1),
    forall (kf : bool),
    forall (d3 : DS),
    forall (EFL : flagD d1 = (kf, d3)),
    forall (WF3 : vm_wf d3),
    forall (K3 : dkeepA d1 d3),
    forall (MF3 : mf 0 d1 d3),
    forall (DI3 : dinv d3),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (cfk : Z),
    forall (INFK : In (FKB24 cfk F) (ac_fk F)),
    forall (VSZK : 480 + 648 <= AFake_iface.fk_fsize cfk),
    forall (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : amem_rng (V_A F) A_V_SIZE),
    forall (VIM : 6529024 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (VF0 : 0 <= ac_fr F),
    forall (VLO : V_A F + 648 <= ac_lo F),
    forall (VS1 : V_A F + 648 <= ac_s1 F),
    forall (S10 : 0 <= ac_s1 F),
    forall (S1H : ac_s1 F + 704 <= 2 ^ 64),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (PD1 : to_bytes (d_prog d1) = P),
    forall (PLP1 : 0 < zlength (d_prog d1)),
    forall (T1 : zt_in_ok (d_t d1) = true),
    forall (T2 : zt_out_ok (d_t d1) = true),
    forall (T3 : zt_dict_ok (d_t d1) = true),
    forall (T4 : zt_win_ok (d_t d1) = true),
    forall (A1 : Z),
    forall (B1K : 6529024 <= A1 ∧ A1 + 8208 <= 2147446784 ∨ 17594333495296 <= A1 ∧ A1 + 8208 <= ATOP),
    forall (B1T : A1 + 8208 <= ATOP),
    forall (RSo : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG (ac_s1 F + o) 8),
    forall (RIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (AFSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 hv sn st h2 fsv)) = 704),
    forall (T13 : zt_in_ok (d_t d3) = true),
    forall (T23 : zt_out_ok (d_t d3) = true),
    forall (T33 : zt_dict_ok (d_t d3) = true),
    forall (T43 : zt_win_ok (d_t d3) = true),
    forall (PLP3 : 0 < zlength (d_prog d3)),
    forall (inb : list Z),
    forall (d4 : DS),
    forall (RNG4 : footprint),
    forall (FPLE4 : ITreeAU2.fp_le RNG RNG4),
    forall (c4 : vmc),
    forall (K34 : dkeepA d3 d4),
    forall (MF4 : A_ksiteS.mfA 0 d3 d4),
    forall (DI4 : dinv d4),
    forall (INB4 : zlength inb <= Z.of_N (A_stageSo.scr_capA 0)),
    forall (INBR : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (FP4 : fpA F RNG4),
    forall (FSTK4 : ExecF.rng RNG4 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS4 : ExecF.rng RNG4 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FIMGS4 : ExecF.rng RNG4 (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR4 : AFake_iface.afake_rng (ac_L F) RNG4),
    forall (FV4 : ExecF.rng RNG4 (V_A F) A_V_SIZE),
    forall (FVS4 : ExecF.rng RNG4 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR4 : ExecF.rng RNG4 (ac_fr F) 2048),
    forall (FFRS4 : ExecF.rng RNG4 (shadow_of (ac_fr F)) 256),
    forall (RSo4 : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG4 (ac_s1 F + o) 8),
    forall (RIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FKK : 6529024 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= 2147446784 ∨ 17594333495296 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= ATOP),
    forall (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB),
    forall (VE : V_A F = ac_fr F + 480),
    forall (CSZS : Z.of_nat (cells_size A_A24_sh.ib24_shcells_open) = 56),
    forall (lj0 lj1 jc lj2 : list byte),
    forall (RST5 : ExecF.rng RNG4 (ac_fr F + 256) 112),
    let W56 : list (Z * Z) := [(ac_fr F + 256, ac_fr F + 256 + 112); (ac_s1 F - 4096, ac_s1 F - 4096 + 4096); (shadow_of (ac_s1 F - 4096), shadow_of (ac_s1 F - 4096) + 512)] in
    forall (NB6 : Z.of_nat (nshz (ac_s1 F - 4096) 4096) = 512),
    forall (SSH : shadow_of (ac_s1 F - 4096) = (ac_s1 F - 4096) / 8 + SHB),
    forall (LA6 LBL6 : list ablk3),
    forall (errv6 : word),
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF6 : vm_wf d4),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB36 : ac_pay F + zlength (d_prog d4) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T16 : zt_in_ok (d_t d4) = true),
    forall (T26 : zt_out_ok (d_t d4) = true),
    forall (T36 : zt_dict_ok (d_t d4) = true),
    forall (T46 : zt_win_ok (d_t d4) = true),
    forall (LA06 : list ablk3),
    forall (r1 r2 r3 r4 : aptrA),
    forall (D2 D3 D4 : Z),
    forall (ELA6 : LA6 = LA06 ++ [(r4, D4, 32784); (r3, D3, 32784); (r2, D2, 16400); (r1, A1, 8208)]),
    forall (INr4 : In (r4, D4, 32784) LA6),
    forall (R4K : 6529024 <= D4 ∧ D4 + 32784 <= 2147446784 ∨ 17594333495296 <= D4 ∧ D4 + 32784 <= ATOP),
    forall (R4T : D4 + 32784 <= ATOP),
    forall (m7 : mem),
    forall (MI7 : mem_inv psegs m7),
    forall (CST7 : rw_cells psegs m7 (ac_fr F + 256) [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (MO7 : MemInvAo LIB hp AI glob_shzA F RNG4 d4 s m7 c4 LA6 LBL6 errv6),
    forall (SCI7 : rw_cells psegs m7 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (R1T : A1 + 8208 <= ATOP),
    forall (R1K : ABase.ablk A1 (A1 + 8208)),
    forall (INr1 : In (r1, A1, 8208) LA6),
    forall (DFA1 : A1 + 8208 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= A1),
    forall (LINB : Z.of_nat (length (to_bytes inb)) <= 8192),
    forall (INBB7 : bytes_at psegs m7 (A1 + 16) (to_bytes inb)),
    forall (WVA : ∀ a : Z, winVA F a → winArmA F a),
    forall (PRm7 : presFA AI F (winArmA F) m m7),
    forall (V7 : VAT psegs m7 (V_A F) c4),
    forall (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF7 : vm_wf d4),
    forall (CH7 : arena_chain psegs m7 (mv_arena c4) (d_arena d4) LA6),
    forall (SCR7 : scratch_okA m7 d4 LA6),
    forall (HP7 : AHEAPa (ac_L F) RNG4 (psa_m s) (LBa F LA6 LBL6) m7),
    forall (LR7 : LIB m7 d4 (pws c4) LA6 LBL6),
    forall (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d4),
    forall (SO7 : stdout_file m7 (psa_so s)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog d4))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog d4) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR7 : rw_cells psegs m7 RERRNO_A [C4 errv6]),
    forall (SPC7 : astdout_ptr_cells m7),
    forall (MI7' : mem_inv psegs m7),
    forall (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (AUX7 : rauxv_okA m7 (ac_ab F)),
    forall (RTC7 : RtCellsA.rt_cellsA m7),
    forall (SZ07 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SW7 : stk_shw psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SHZV7 : shz0 psegs m7 (V_A F) A_V_SIZE),
    forall (GLOB7 : glob_shzA m7),
    forall (VHU7 : vhull_okA RNG4 m7 (V_A F)),
    forall (PEN7 : PenvA.penvA RNG4 m7),
    forall (HA7 : Z → option Z),
    forall (LX7 : LIBX m7 d4 (pws c4) LA6 LBL6 HA7),
    forall (LRL7 : lbl_relA (d_blocks d4) LBL6),
    forall (VB7 : bytes_at psegs m7 A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]),
    forall (VS7 : ∃ vk : Z, u8ro psegs m7 (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] ∧ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk ∧ 0 <= vk < 256),
    forall (STL7 : stk psegs m7 (ac_lo F) (ac_s1 F)),
    forall (STH7 : stk psegs m7 (ac_s1 F) (ac_sp F)),
    forall (SZWI : stk_shz0 psegs m7 (ac_s1 F) A_ibiwStmt.IBIW_STACK_A),
    forall (ZST7 : shz0 psegs m7 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (BR1 : 0 <= u8_val c P < 256),
    forall (EWBm : Z.land (u8_val c P) 7 + 8 = 8 + u8_val c P mod 8),
    forall (WBM : 0 <= u8_val c P mod 8 < 8),
    forall (EN01 : d_alloc_n d1 = d_alloc_n d),
    forall (EN13 : d_alloc_n d3 = d_alloc_n d1),
    forall (EN34 : d_alloc_n d4 = d_alloc_n d3),
    forall (ist : inflate_state),
    forall (d5 : DS),
    forall (sB5 : PStateA),
    forall (RNG5 : footprint),
    forall (FPLE5 : ITreeAU2.fp_le RNG4 RNG5),
    forall (m8 : mem),
    forall (nbI : list (N * (aptrA * Z))),
    forall (NLI : list ablk3),
    forall (ED5 : d5 = sd_alloc_n (sd_blocks d4 (nbI ++ d_blocks d4)) (d_alloc_n d5)),
    forall (AN5 : d_alloc_n d4 <= d_alloc_n d5 <= d_alloc_n d4 + 1),
    forall (IDS5 : ∀ b : N, In b (map fst nbI) → d_alloc_n d4 <= Z.of_N b < d_alloc_n d5),
    forall (NDnb : List.NoDup (map fst nbI)),
    forall (LRn : lbl_relA nbI NLI),
    forall (HP8 : AHEAPa (ac_L F) RNG5 (psa_m sB5) (LBa F LA6 (NLI ++ LBL6)) m8),
    forall (SO8 : psa_so sB5 = psa_so s),
    forall (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 d5),
    forall (MI8 : mem_inv psegs m8),
    forall (RT8 : RtCellsA.rt_cellsA m8),
    forall (ST8 : stk psegs m8 (ac_lo F) (ac_s1 F)),
    forall (SZ8 : stk_shz0 psegs m8 (ac_s1 F) A_ibiwStmt.IBIW_STACK_A),
    forall (ZP8 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a → ¬ A_ibiwStmt.ibiwX (ac_fr F + 256) a → m8 (wa a) = m7 (wa a) ∧ (wview psegs m7 (wa a) ≠ None → wview psegs m8 (wa a) ≠ None)),
    forall (ZST8 : shz0 psegs m8 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (PERMnb : Permutation (map fst nbI) (inf_blksA ist)),
    forall (WS8 : 0 < is_wsize ist <= ZiBackStmtA.WIN_A),
    forall (WN8 : is_wnext ist = 0),
    forall (SN8 : is_sane ist = 1),
    forall (Sst : Z),
    let BM : N → option ablk3 := bmapA (nbI ++ d_blocks d4) (NLI ++ LBL6) in
    forall (BR8 : ZiBackStmtA.brep_infA m8 BM Sst (D4 + 16) ist),
    forall (SAP8 : Sst + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 ∨ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= Sst),
    forall (DJ67 : ∀ A0 n0 : Z, A0 + n0 <= ac_fr F + 256 + 64 ∨ ac_fr F + 256 + 80 <= A0 → disjoint_from [(ac_fr F + 256 + 64, ac_fr F + 256 + 80)] A0 n0),
    forall (K78 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a → ¬ ac_fr F + 256 <= a < ac_fr F + 368 → ¬ A_hookStmt.hook_XA a → m8 (wa a) = m7 (wa a)),
    forall (INFKB : In (FKB24 cfk F) (LBa F LA6 LBL6)),
    forall (KF78 : ∀ a : Z, ac_fr F <= a < ac_fr F + 480 → ¬ ac_fr F + 256 <= a < ac_fr F + 368 → m8 (wa a) = m7 (wa a)),
    forall (KS78 : ∀ a : Z, shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 → m8 (wa a) = m7 (wa a)),
    forall (KFR78 : ∀ a : Z, ac_s1 F <= a < ac_s1 F + 704 → m8 (wa a) = m7 (wa a)),
    forall (AF7 : aframeA F T X4 hv sn st h2 fsv m7),
    forall (AF8 : aframeA F T X4 hv sn st h2 fsv m8),
    forall (SHO8 : rw_cells psegs m8 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (R08 : rw_cells psegs m8 (ac_fr F + 32) [CB 224 lj0]),
    forall (R18 : rw_cells psegs m8 (ac_fr F + 368) [CB 32 lj1]),
    forall (C8c : rw_cells psegs m8 (ac_fr F + 400) [CB 48 jc]),
    forall (R28 : rw_cells psegs m8 (ac_fr F + 448) [CB 32 lj2]),
    forall (SCI8 : rw_cells psegs m8 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    let res : InfBack.ib_result := if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d5)) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d5)) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) in
    forall (FP5 : fpA F RNG5),
    forall (FSTK5 : ExecF.rng RNG5 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS5 : ExecF.rng RNG5 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG5 : ExecF.rng RNG5 65536 (6529024 - 65536)),
    forall (FIMGS5 : ExecF.rng RNG5 (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR5 : AFake_iface.afake_rng (ac_L F) RNG5),
    forall (FV5 : ExecF.rng RNG5 (V_A F) A_V_SIZE),
    forall (FVS5 : ExecF.rng RNG5 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR5 : ExecF.rng RNG5 (ac_fr F) 2048),
    forall (FFRS5 : ExecF.rng RNG5 (shadow_of (ac_fr F)) 256),
    forall (RSo5 : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG5 (ac_s1 F + o) 8),
    forall (RIMG5 : ExecF.rng RNG5 65536 (6529024 - 65536)),
    forall (C32 : rw_cells psegs m8 (ac_s1 F + 32) [C8 (wz (ac_fr F + 408))]),
    forall (ZC8 : shz0 psegs m8 (ac_fr F + 400) 48),
    forall (MAPC : MemRel.mapped m8 (ac_fr F + 408) 32),
    forall (SHZC : shz psegs m8 (ac_fr F + 408) 32),
    forall (AWC : Callee6a.asan_win m8 (ac_fr F + 408) 32),
    forall (SZW8 : shz0 psegs m8 (ac_s1 F - 4096) 4096),
    forall (MAPS8 : MemRel.mapped m8 (ac_s1 F - 4096) 4096),
    forall (mC : mem),
    forall (FLC : MemFill.filled mC (ac_fr F + 408) (ac_fr F + 408 + 32) (MemFill.ms_bb 0)),
    forall (AGC : MemRel.agree_out ((ac_fr F + 408, 32) :: stk_out (ac_s1 F) 4096) m8 mC),
    forall (SZC : stk_shz0 psegs mC (ac_s1 F) 4096),
    forall (GRC : ∀ x : word, m8 x ≠ None → mC x ≠ None),
    forall (MIC : mem_inv psegs mC),
    let WC : list (Z * Z) := [(ac_fr F + 408, ac_fr F + 408 + 32); (ac_s1 F - 4096, ac_s1 F - 4096 + 4096); (shadow_of (ac_s1 F - 4096), shadow_of (ac_s1 F - 4096) + 512)] in
    forall (MUC : munch WC m8 mC),
    forall (WMC : wmono psegs m8 mC),
    forall (DJC : ∀ A0 n0 : Z, A0 + n0 <= ac_fr F + 408 ∨ ac_fr F + 408 + 32 <= A0 → A0 + n0 <= ac_s1 F - 4096 ∨ ac_s1 F - 4096 + 4096 <= A0 → A0 + n0 <= shadow_of (ac_s1 F - 4096) ∨ shadow_of (ac_s1 F - 4096) + 512 <= A0 → disjoint_from WC A0 n0),
    forall (CA0 : rw_cells psegs m8 (ac_fr F + 400) [CB 8 (firstn 8 jc)]),
    forall (CA8 : rw_cells psegs m8 (ac_fr F + 408) [CB 32 (firstn 32 (skipn 8 jc))]),
    let jc40 : list byte := firstn 8 (skipn 32 (skipn 8 jc)) in
    forall (CA0C : rw_cells psegs mC (ac_fr F + 400) [CB 8 (firstn 8 jc)]),
    forall (CZC : rw_cells psegs mC (ac_fr F + 408) [CB 32 (repeat (Z_to_bv 8 0) 32)]),
    forall (SCIC : rw_cells psegs mC AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (AFC : aframeA F T X4 hv sn st h2 fsv mC),
    forall (W488 : rw_cells psegs mC (ac_s1 F + 488) [C8 (wz AddrA.p_target_run__514)]),
    forall (W64 : rw_cells psegs mC (ac_s1 F + 64) [C8 (wz (ac_fr F + 400))]),
    forall (W80 : rw_cells psegs mC (ac_s1 F + 80) [C8 (wz (ac_fr F + 256))]),
    forall (W536 : rw_cells psegs mC (ac_s1 F + 536) [C8 (wz fnv_basis)]),
    forall (W248 : rw_cells psegs mC (ac_s1 F + 248) [C8 (wz (ax_248 X4))]),
    forall (W248b : rw_cells psegs mC (ac_s1 F + 248) [CB 8 (le8 (wz (ax_248 X4)))]),
    forall (W176 : rw_cells psegs mC (ac_s1 F + 176) [C8 (wz (ax_176 X4))]),
    forall (W176b : rw_cells psegs mC (ac_s1 F + 176) [CB 8 (le8 (wz (ax_176 X4)))]),
    forall (mD : mem),
    forall (MUD : munch [(ac_fr F + 400, ac_fr F + 400 + 16); (ac_fr F + 400 + 40, ac_fr F + 400 + 48); (ac_s1 F + 248, ac_s1 F + 256); (ac_s1 F + 176, ac_s1 F + 184); (ac_fr F + 256, ac_fr F + 256 + 12)] mC mD),
    forall (WMD : wmono psegs mC mD),
    forall (MID : mem_inv psegs mD),
    forall (CCD : rw_cells psegs mD (ac_fr F + 400) [C8 (wz (A1 + 16)); C4 (wz (zlength inb)); C4 (if Z.b2z kf =? 0 then le_bytes_to_word (firstn 4 (skipn 4 (repeat (Z_to_bv 8 0) 32))) else wz 1); CB 24 (firstn 24 (skipn 4 (skipn 4 (repeat (Z_to_bv 8 0) 32)))); C8 (wz fnv_basis)]),
    forall (FLD : rw_cells psegs mD (ac_s1 F + 248) [C8 (wz (Z.b2z kf))]),
    forall (N176D : rw_cells psegs mD (ac_s1 F + 176) [C8 (wz (zlength inb))]),
    forall (RES : res = InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d4)) (negb kf) (if kf then inb else []) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb))),
    forall (Et5 : d_t d5 = d_t d4),
    forall (Eh5 : d_h d5 = d_h d4),
    forall (Ea5 : d_arena d5 = d_arena d4),
    forall (KP8 : keepsA m7 m8 (A_hputLS.lib_fpA ZtRepA.tfpA d4 (pws c4) LA6 LBL6 HA7)),
    forall (LX8 : LIBX m8 d4 (pws c4) LA6 LBL6 HA7),
    forall (TR8 : ZtRepA.trepA m8 (d_t d4) LA6 HA7),
    forall (WIN8 : rw_cells psegs m8 (D4 + 16) [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice (zt_win (d_t d4)) 0 ZiBackStmtA.WIN_A))]),
    forall (INFK8 : In (FKB24 cfk F) (LBa F LA6 (NLI ++ LBL6))),
    forall (HPC : AHEAPa (ac_L F) RNG5 (psa_m sB5) (LBa F LA6 (NLI ++ LBL6)) mC),
    forall (HPD : AHEAPa (ac_L F) RNG5 (psa_m sB5) (LBa F LA6 (NLI ++ LBL6)) mD),
    forall (INr48 : In (to_ablock (r4, D4, 32784)) (LBa F LA6 (NLI ++ LBL6))),
    forall (DFD4 : D4 + 32784 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= D4),
    forall (WIND : rw_cells psegs mD (D4 + 16) [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice (zt_win (d_t d4)) 0 ZiBackStmtA.WIN_A))]),
    forall (INBBD : bytes_at psegs mD (A1 + 16) (to_bytes inb)),
    forall (GRS : ZRepA.grant_atA A_hookStmt.HOOK_HDR_A BM (is_self_blk ist) Sst ZiBackStmtA.ISTATE_SIZE_A),
    forall (WBN : is_window_blk ist = None),
    forall (ALEN1 : arr_len (is_lens ist) = 320),
    forall (ALEN2 : arr_len (is_work ist) = 288),
    forall (ALEN3 : arr_len (is_codes ist) = 1444),
    forall (BSZ8 : shz0 psegs m8 Sst ZiBackStmtA.ISTATE_SIZE_A),
    forall (BAM : amem_rng Sst ZiBackStmtA.ISTATE_SIZE_A),
    forall (BIM : 6529024 <= Sst),
    forall (B16 : Sst mod 16 = 0),
    forall (pS : aptrA),
    forall (AS nS : Z),
    forall (EBS : BM (is_self_blk ist) = Some (pS, AS, nS)),
    forall (ESS : Sst = AS + 32),
    forall (ESZ : Sst + 7176 <= AS + nS),
    forall (INSb : In (pS, AS, nS) (NLI ++ LBL6)),
    forall (INS8 : In (to_ablock (pS, AS, nS)) (LBa F LA6 (NLI ++ LBL6))),
    forall (SBK9 : 6529024 <= AS ∧ AS + nS <= 2147446784 ∨ 17594333495296 <= AS ∧ AS + nS <= ATOP),
    forall (SBT9 : AS + nS <= ATOP),
    forall (DFS9 : AS + nS <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= AS),
    forall (RTD : RtCellsA.rt_cellsA mD),
    forall (SHBD : shbase_ok psegs mD),
    forall (UARD : uar_on psegs mD),
    forall (ROMD : ∀ x : word, 65536 <= bv_unsigned x < AddrA.seg1_hi → mD x = None),
    forall (SHT : ∀ (P n : Z) (mm mm' : mem), 0 <= P → 0 < n → P mod 8 = 0 → n mod 8 = 0 → P + n <= ATOP → munch WC mm mm' ∨ munch [(ac_fr F + 400, ac_fr F + 400 + 16); (ac_fr F + 400 + 40, ac_fr F + 400 + 48); (ac_s1 F + 248, ac_s1 F + 256); (ac_s1 F + 176, ac_s1 F + 184); (ac_fr F + 256, ac_fr F + 256 + 12)] mm mm' → shz0 psegs mm P n → shz0 psegs mm' P n),
    forall (BSZD : shz0 psegs mD Sst ZiBackStmtA.ISTATE_SIZE_A),
    forall (ZSTD : shz0 psegs mD (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (ZCD : shz0 psegs mD (ac_fr F + 400) 48),
    forall (KSH : ∀ a' : Z, ATOP <= a' < 2 ^ 47 ∨ ABase.in_ranges CI a' → shadow_of a' + 1 <= shadow_of (ac_s1 F - 4096) ∨ shadow_of (ac_s1 F - 4096) + 512 <= shadow_of a' → mD (wa (shadow_of a')) = m7 (wa (shadow_of a')) ∧ (wview psegs m7 (wa (shadow_of a')) ≠ None → wview psegs mD (wa (shadow_of a')) ≠ None)),
    forall (GSD : glob_shzA mD),
    forall (STKD : stk psegs mD (ac_lo F) (ac_s1 F)),
    forall (S8 : ac_s1 F mod 8 = 0),
    forall (SHX : ∀ x : Z, shadow_of (ac_s1 F - 17024) <= x < shadow_of (ac_s1 F) → 0 <= 8 * (x - SHB) < 2 ^ 47 ∧ ATOP <= 8 * (x - SHB) ∧ shadow_of (8 * (x - SHB)) = x),
    forall (SZID : stk_shz0 psegs mD (ac_s1 F) ZiBackStmtA.IB_STACK_A),
    forall (SWD : stk_shw psegs mD (ac_s1 F) ZiBackStmtA.IB_STACK_A),
    forall (CTXD : rw_cells psegs mD (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (wz 0))),
    forall (BRD : ZiBackStmtA.brep_infA mD BM Sst (D4 + 16) ist),
    forall (ZTI8 : ZtInvU.ztinv d4),
    forall (WLEN0 : arr_len (zt_win (d_t d4)) = Z.of_N SC_WIN),
    forall (WBYTES : ∀ j : Z, 0 <= arr_get (zt_win (d_t d4)) j < 256),
    forall (WLEN : arr_len (zt_win (d_t d4)) = ZiBackStmtA.WIN_A),
    forall (LZ : zlength inb <= 8192),
    forall (INr18 : In (to_ablock (r1, A1, 8208)) (LBa F LA6 (NLI ++ LBL6))),
    forall (WSZ : shz psegs mD (D4 + 16) 32768),
    forall (WAW : Callee6a.asan_win mD (D4 + 16) 32768),
    forall (WAM : amem_rng (D4 + 16) 32768),
    forall (WIH : 6529024 <= D4 + 16),
    forall (WRG : ExecF.rng RNG5 (D4 + 16) 32768),
    forall (WRS : ExecF.rng RNG5 (shadow_of (D4 + 16)) (Z.of_nat (nshz (D4 + 16) 32768))),
    forall (WWS : ZiBackStmtA.win_shA RNG5 (D4 + 16) 32768),
    forall (W16 : D4 mod 16 = 0),
    forall (IBUF : 0 < zlength inb → shz psegs mD (A1 + 16) (zlength inb) ∧ Callee6a.asan_win mD (A1 + 16) (zlength inb) ∧ amem_rng (A1 + 16) (zlength inb) ∧ 6529024 <= A1 + 16 ∧ ExecF.rng RNG5 (A1 + 16) (zlength inb) ∧ ExecF.rng RNG5 (shadow_of (A1 + 16)) (Z.of_nat (nshz (A1 + 16) (zlength inb))) ∧ ZiBackStmtA.win_shA RNG5 (A1 + 16) (zlength inb) ∧ A1 mod 16 = 0),
    forall (HFW : D4 + 32784 <= ABase.al_fake (ac_L F) ∨ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= D4),
    forall (HFI : A1 + 8208 <= ABase.al_fake (ac_L F) ∨ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A1),
    forall (HFS : AS + nS <= ABase.al_fake (ac_L F) ∨ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= AS),
    forall (NDX : ∀ x y : ablk3, In x LA6 → In y (NLI ++ LBL6) → to_ablock x ≠ to_ablock y),
    forall (DWI : D4 + 32784 <= A1 ∨ A1 + 8208 <= D4),
    forall (DIF : A1 + 8208 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= A1),
    forall (SBA : ∀ a : Z, fp_blksA BM (inf_blksA ist) a → ¬ fp_strmA (ac_fr F + 256) a ∧ ¬ ac_fr F + 400 <= a < ac_fr F + 400 + ZiBackStmtA.IBC_SIZE_A ∧ ¬ D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A ∧ ¬ A1 <= a < A1 + 8208),
    forall (INX : ∀ a : Z, A1 <= a < A1 + 8208 → ¬ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a),
    forall (A1P : 6529024 <= A1 ∧ A1 + 8208 <= ATOP),
    forall (HLI : ∀ n : Z, n <= 8192 → ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (A1 + 16) n),
    forall (P29 : negb kf = true ↔ (if kf then A1 + 16 else 0) = 0),
    forall (P30 : negb kf = true → (if kf then inb else []) = []),
    forall (P31 : negb kf = false → (kf, inb).1 = true),
    forall (P32 : negb kf = false → bytes_at psegs mD (if kf then A1 + 16 else 0) (to_bytes (if kf then inb else [])) ∧ 0 < (if kf then A1 + 16 else 0)),
    forall (P33 : negb kf = false → 0 < zlength (if kf then inb else []) → shz psegs mD (if kf then A1 + 16 else 0) (zlength (if kf then inb else [])) ∧ Callee6a.asan_win mD (if kf then A1 + 16 else 0) (zlength (if kf then inb else [])) ∧ amem_rng (if kf then A1 + 16 else 0) (zlength (if kf then inb else [])) ∧ 6529024 <= (if kf then A1 + 16 else 0) ∧ ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (if kf then A1 + 16 else 0) (zlength (if kf then inb else []))),
    forall (P34 : zlength (if kf then inb else []) < 2 ^ 31),
    forall (P35 : Forall (λ b : Z, 0 <= b < 256) (if kf then inb else [])),
    forall (P36 : ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb) < 2 ^ 31),
    forall (P62 : 0 < zlength (kf, inb).2 → shz psegs mD (A1 + 16) (zlength (kf, inb).2) ∧ Callee6a.asan_win mD (A1 + 16) (zlength (kf, inb).2) ∧ amem_rng (A1 + 16) (zlength (kf, inb).2) ∧ 6529024 <= A1 + 16 ∧ ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (A1 + 16) (zlength (kf, inb).2)),
    forall (P65 : amem_rng (A1 + 16) (zlength (kf, inb).2)),
    forall (P66 : amem_rng (if kf then A1 + 16 else 0) (zlength (if kf then inb else []))),
    forall (P67 : negb kf = false → (bv_unsigned (wz (ac_s1 F)) <= (if kf then A1 + 16 else 0) ∨ (if kf then A1 + 16 else 0) + zlength (if kf then inb else []) <= ac_lo F) ∧ (if kf then A1 + 16 else 0) + zlength (if kf then inb else []) < 2 ^ 47),
    forall (P73 : ∀ a : Z, A1 + 16 <= a < A1 + 16 + zlength (kf, inb).2 → ¬ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a),
    forall (P74 : negb kf = false → ∀ a : Z, (if kf then A1 + 16 else 0) <= a < (if kf then A1 + 16 else 0) + zlength (if kf then inb else []) → ¬ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a),
    forall (P75 : zlength (kf, inb).2 = 0 → ¬ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist (A1 + 16)),
    forall (P76 : negb kf = false → (if kf then inb else []) = [] → ¬ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist (if kf then A1 + 16 else 0)),
    forall (P100 : 0 < zlength (kf, inb).2 → ExecF.rng RNG5 (A1 + 16) (zlength (kf, inb).2) ∧ ExecF.rng RNG5 (shadow_of (A1 + 16)) (Z.of_nat (nshz (A1 + 16) (zlength (kf, inb).2))) ∧ ZiBackStmtA.win_shA RNG5 (A1 + 16) (zlength (kf, inb).2)),
    forall (P101 : negb kf = false → 0 < zlength (if kf then inb else []) → ExecF.rng RNG5 (if kf then A1 + 16 else 0) (zlength (if kf then inb else [])) ∧ ExecF.rng RNG5 (shadow_of (if kf then A1 + 16 else 0)) (Z.of_nat (nshz (if kf then A1 + 16 else 0) (zlength (if kf then inb else [])))) ∧ ZiBackStmtA.win_shA RNG5 (if kf then A1 + 16 else 0) (zlength (if kf then inb else []))),
    forall (P105 : 0 < zlength (kf, inb).2 → A1 + 16 + zlength (kf, inb).2 <= ABase.al_fake (ac_L F) ∨ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= A1 + 16),
    forall (P106 : negb kf = false → 0 < zlength (if kf then inb else []) → (if kf then A1 + 16 else 0) + zlength (if kf then inb else []) <= ABase.al_fake (ac_L F) ∨ ABase.al_fake (ac_L F) + AFake_iface.FAKESZ <= (if kf then A1 + 16 else 0)),
    forall (TB1 : shz0 psegs mD ZiBackStmtA.IB_LENFIX_A 2048),
    forall (TB2 : shz0 psegs mD ZiBackStmtA.IB_DISTFIX_A 128),
    forall (TB3 : shz psegs mD ZiBackStmtA.IB_ORDER_A 38),
    forall (TB4 : shz psegs mD AddrA.d_inflate_table__lbase 62),
    forall (TB5 : shz psegs mD AddrA.d_inflate_table__lext 62),
    forall (TB6 : shz0 psegs mD AddrA.d_inflate_table__dbase 64),
    forall (TB7 : shz0 psegs mD AddrA.d_inflate_table__dext 64),
    forall (SRG : ExecF.rng RNG5 Sst 7176),
    forall (SRS : ExecF.rng RNG5 (shadow_of Sst) (Z.of_nat (nshz Sst 7176))),
    forall (SMF0L : FrameOccA.sm_free (ac_L F) (LBa F LA6 (NLI ++ LBL6)) 0),
    forall (POK : ZiBackStmtA.ibctx_okA (kf, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |}),
    forall (RPV : ExecF.rng RNG5 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (RCP : ExecF.rng RNG5 (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A),
    forall (RPVS : ExecF.rng RNG5 (shadow_of (ac_fr F + 256)) (Z.of_nat (nshz (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA))),
    forall (RCPS : ExecF.rng RNG5 (shadow_of (ac_fr F + 400)) (Z.of_nat (nshz (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A))),
    forall (INW : ∃ b : ablk3, In b (ac_lb F ++ LA6 ++ NLI ++ LBL6) ∧ ab3_addr b <= D4 + 16 ∧ D4 + 16 + ZiBackStmtA.WIN_A <= ab3_addr b + ab3_size b),
    forall (HLP : ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (HLC : ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A),
    forall (FKP24 : ZiBackStmtA.in_fake_listA (ac_fk F) (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (FKC24 : ZiBackStmtA.in_fake_listA (ac_fk F) (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A),
    forall (SBW : ∀ a : Z, fp_blksA BM (inf_blksA ist) a → ¬ fp_strmA (ac_fr F + 256) a ∧ ¬ ac_fr F + 400 <= a < ac_fr F + 400 + ZiBackStmtA.IBC_SIZE_A ∧ ¬ D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A),
    forall (BLB : ∀ (b : N) (blk : ablk3), In b (inf_blksA ist) → BM b = Some blk → In blk (ac_lb F ++ LA6 ++ NLI ++ LBL6)),
    forall (mE : mem),
    forall (j1E j2E : list byte),
    forall (RCRE : - 2 ^ 31 <= InfBack.ibr_rc res < 2 ^ 31),
    forall (HPE : AHEAPa (ac_L F) RNG5 (psa_m sB5) (map to_ablock (ac_lb F ++ LA6 ++ NLI ++ LBL6) ++ ac_fk F) mE),
    forall (MIE : mem_inv psegs mE),
    forall (RTE : RtCellsA.rt_cellsA mE),
    forall (STKE : stk psegs mE (ac_lo F) (ac_s1 F)),
    forall (SZE : stk_shz0 psegs mE (ac_s1 F) ZiBackStmtA.IB_STACK_A),
    forall (ZPE : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (map to_ablock (ac_lb F ++ LA6 ++ NLI ++ LBL6) ++ ac_fk F) (ac_s1 F) a → ¬ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a → mE (wa a) = mD (wa a) ∧ (wview psegs mD (wa a) ≠ None → wview psegs mE (wa a) ≠ None)),
    forall (STE : rw_cells psegs mE (ac_fr F + 256) (ZiBackStmtA.zstrm_back_cellsA j1E Sst j2E)),
    forall (WINE : rw_cells psegs mE (D4 + 16) [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice (InfBack.ibr_win res) 0 ZiBackStmtA.WIN_A))]),
    forall (CTXE : rw_cells psegs mE (ac_fr F + 400) (ZiBackStmtA.ibctx_cellsA (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (wz 0))),
    forall (IBOE : ZiBackStmtA.ibout_rngA (InfBack.ibr_outs res)),
    forall (WLE : arr_len (InfBack.ibr_win res) = ZiBackStmtA.WIN_A),
    forall (WBE : ∀ j : Z, 0 <= arr_get (InfBack.ibr_win res) j < 256),
    forall (Eb5 : d_blocks d5 = nbI ++ d_blocks d4),
    forall (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist),
    forall (ZSTE : shz0 psegs mE (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (rce : Z),
    forall (d9 : DS),
    forall (sB9 : PStateA),
    forall (RNG9 : footprint),
    forall (FPLE9 : fpk (ac_L F) RNG5 RNG9),
    forall (rE0 rE1 rE2 rE3 rE4 rE5 rE6 rE7 rE8 rE9 rE10 rE11 rE12 rE13 : word),
    forall (FR9 : bvmap 5 word),
    forall (fc9 : bv 32),
    forall (m9 : mem),
    forall (FRM9 : frm0 fc9),
    forall (RCE : rce = Z_OK),
    forall (ED9 : d9 = sd_blocks (sd_t d5 (zt_set_win (d_t d5) (InfBack.ibr_win res))) (blk_remove (is_self_blk (InfBack.ibr_s res)) (d_blocks (sd_t d5 (zt_set_win (d_t d5) (InfBack.ibr_win res)))))),
    forall (HP9 : AHEAPa (ac_L F) RNG9 (psa_m sB9) (map to_ablock ((ac_lb F ++ LA6) ++ lremA (is_self_blk (InfBack.ibr_s res)) (d_blocks (sd_t d5 (zt_set_win (d_t d5) (InfBack.ibr_win res)))) (NLI ++ LBL6)) ++ ac_fk F) m9),
    forall (SO9 : psa_so sB9 = psa_so sB5),
    forall (MI9 : mem_inv psegs m9),
    forall (RT9 : RtCellsA.rt_cellsA m9),
    forall (ST9 : stk psegs m9 (ac_lo F) (ac_s1 F)),
    forall (SZ9 : stk_shz0 psegs m9 (ac_s1 F) A_ibewStmt.IBEW_STACK_A),
    forall (ZP9 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (map to_ablock ((ac_lb F ++ LA6) ++ lremA (is_self_blk (InfBack.ibr_s res)) (d_blocks (sd_t d5 (zt_set_win (d_t d5) (InfBack.ibr_win res)))) (NLI ++ LBL6)) ++ ac_fk F) (ac_s1 F) a → ¬ ac_fr F + 256 + 56 <= a < ac_fr F + 256 + 64 → m9 (wa a) = mE (wa a) ∧ (wview psegs mE (wa a) ≠ None → wview psegs m9 (wa a) ≠ None)),
    forall (PV9 : rw_cells psegs m9 (ac_fr F + 256 + 56) [C8 (wz 0)]),
    forall (ZS9 : shz0 psegs m9 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    ImplA.implMDA RNG9 ((znote psa_so set_so_psa (DslBytes.s "inf_back wb=" ++ sdecZ (8 + u8_val c P mod 8) ++ DslBytes.s " in=" ++ udecZ (Z.of_nat (length inb)) ++ DslBytes.s " pre=" ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s " rc=" ++ sdecZ (InfBack.ibr_rc res) ++ DslBytes.s " end=" ++ sdecZ rce ++ nl);;; znote psa_so set_so_psa (DslBytes.s "  outn=" ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs res)) ++ DslBytes.s " calls=" ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs res)) ++ DslBytes.s " stopped=" ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) ++ DslBytes.s " h=" ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs res)) ++ nl);;; ret (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR)) d9) sB9 (λ (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 24 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms') (MS (mkR (wz A_A24_walk.A24_RET_END) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) rE0 rE1 rE2 s0 (wz (ac_s1 F)) (wz rce) rE3 rE4 rE5 rE6 rE7 rE8 rE9 (wz (8 + u8_val c P mod 8)) (wz (Z.of_N 24)) (wz (ac_fr F + 256)) (wz (InfBack.ibr_rc res)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 400)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) rE10 rE11 rE12 rE13) FR9 (ret_pc (wz A_A24_walk.A24_RET_END)) fc9 None m9 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv s0 a0 s3 m AOK ESP FP c MC FSV X4 DI ROOM PLP BOK BLE BSK NB0 RV14 LA LBL V REL WF CH SCR HP LR AEF SO P PAY CFG IB2 SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1a S1b S1c S1d FBL VLO38 ESPn d1 c1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL WF3 K3 MF3 DI3 A32 ALO ALS AAB AB47 FR32 TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB VF0 VLO VS1 S10 S1H AL AH PD1 PLP1 T1 T2 T3 T4 A1 B1K B1T RSo RIMG AFSZ T13 T23 T33 T43 PLP3 inb d4 RNG4 FPLE4 c4 K34 MF4 DI4 INB4 INBR FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE CSZS lj0 lj1 jc lj2 RST5 W56 NB6 SSH LA6 LBL6 errv6 REL6 WF6 IB16 IB26 IB36 T16 T26 T36 T46 LA06 r1 r2 r3 r4 D2 D3 D4 ELA6 INr4 R4K R4T m7 MI7 CST7 MO7 SCI7 R1T R1K INr1 DFA1 LINB INBB7 WVA PRm7 V7 REL7 WF7 CH7 SCR7 HP7 LR7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 SPC7 MI7' STK7 AUX7 RTC7 SZ07 SW7 SHZV7 GLOB7 VHU7 PEN7 HA7 LX7 LRL7 VB7 VS7 STL7 STH7 SZWI ZST7 BR1 EWBm WBM EN01 EN13 EN34 ist d5 sB5 RNG5 FPLE5 m8 nbI NLI ED5 AN5 IDS5 NDnb LRn HP8 SO8 AEF8 MI8 RT8 ST8 SZ8 ZP8 ZST8 PERMnb WS8 WN8 SN8 Sst BM BR8 SAP8 DJ67 K78 INFKB KF78 KS78 KFR78 AF7 AF8 SHO8 R08 R18 C8c R28 SCI8 res FP5 FSTK5 FSTKS5 FIMG5 FIMGS5 FAKR5 FV5 FVS5 FFR5 FFRS5 RSo5 RIMG5 C32 ZC8 MAPC SHZC AWC SZW8 MAPS8 mC FLC AGC SZC GRC MIC WC MUC WMC DJC CA0 CA8 jc40 CA0C CZC SCIC AFC W488 W64 W80 W536 W248 W248b W176 W176b mD MUD WMD MID CCD FLD N176D RES Et5 Eh5 Ea5 KP8 LX8 TR8 WIN8 INFK8 HPC HPD INr48 DFD4 WIND INBBD GRS WBN ALEN1 ALEN2 ALEN3 BSZ8 BAM BIM B16 pS AS nS EBS ESS ESZ INSb INS8 SBK9 SBT9 DFS9 RTD SHBD UARD ROMD SHT BSZD ZSTD ZCD KSH GSD STKD S8 SHX SZID SWD CTXD BRD ZTI8 WLEN0 WBYTES WLEN LZ INr18 WSZ WAW WAM WIH WRG WRS WWS W16 IBUF HFW HFI HFS NDX DWI DIF SBA INX A1P HLI P29 P30 P31 P32 P33 P34 P35 P36 P62 P65 P66 P67 P73 P74 P75 P76 P100 P101 P105 P106 TB1 TB2 TB3 TB4 TB5 TB6 TB7 SRG SRS SMF0L POK RPV RCP RPVS RCPS INW HLP HLC FKP24 FKC24 SBW BLB mE j1E j2E RCRE HPE MIE RTE STKE SZE ZPE STE WINE CTXE IBOE WLE WBE Eb5 ESB ZSTE rce d9 sB9 RNG9 FPLE9 rE0 rE1 rE2 rE3 rE4 rE5 rE6 rE7 rE8 rE9 rE10 rE11 rE12 rE13 FR9 fc9 m9 FRM9 RCE ED9 HP9 SO9 MI9 RT9 ST9 SZ9 ZP9 PV9 ZS9.
    (* ======== THE ONE CLOSE: m7 (MO7, before inflateBackInit_) -> m9 (after inflateBackEnd), at the old window
       (LIBW24), then the new window put in (minvo_setwin24); the patched l.2793-3060's plan ======== *)
    (* ---- the state's block: nbI = [(b, _)] and NLI = [its block]; inflateBackEnd took both out again ---- *)
    assert (NBS1 : exists xb, nbI = [(is_self_blk ist, xb)]).
    { pose proof PERMnb as PM. unfold LibRepA.inf_blksA in PM. rewrite WBN in PM. cbn [LibRepA.oblkA] in PM.
      apply Permutation_sym, Permutation_length_1_inv in PM. clear - PM.
      destruct nbI as [|[b0 xb] [|y nb']]; cbn in PM; try discriminate PM.
      injection PM as E0. exists xb. rewrite E0. reflexivity. }
    destruct NBS1 as ([px nx] & ->).
    assert (NLE : NLI = [(pS, AS, nS)]).
    { pose proof LRn as LR1. pose proof EBS as E. unfold BM in E. clear - LR1 E.
      destruct NLI as [|blkN NL']; [destruct LR1|]. destruct LR1 as (_ & _ & LR2).
      destruct NL' as [|yN NL'']; [|destruct LR2].
      cbn [LibRepA.bmapA app] in E. rewrite N.eqb_refl in E. injection E as E. rewrite E. reflexivity. }
    subst NLI.
    assert (ELR : LibRepA.lremA (is_self_blk (InfBack.ibr_s res))
                    (d_blocks (sd_t d5 (zt_set_win (d_t d5) (InfBack.ibr_win res)))) ([(pS, AS, nS)] ++ LBL6) = LBL6).
    { rewrite ESB. cbn [d_blocks sd_t]. rewrite Eb5. cbn [LibRepA.lremA app]. rewrite N.eqb_refl. reflexivity. }
    assert (EBR : blk_remove (is_self_blk (InfBack.ibr_s res))
                    (d_blocks (sd_t d5 (zt_set_win (d_t d5) (InfBack.ibr_win res)))) = d_blocks d4).
    { rewrite ESB. cbn [d_blocks sd_t]. rewrite Eb5. cbn [blk_remove app]. rewrite N.eqb_refl. reflexivity. }
    rewrite ELR in HP9, ZP9. rewrite EBR in ED9.
    rewrite <- app_assoc in HP9, ZP9. fold (LBa F LA6 LBL6) in HP9, ZP9.
    (* the state's block is not in LBa F LA6 LBL6 (the heap list at mD is NoDup) *)
    assert (NIN : ~ In (to_ablock (pS, AS, nS)) (LBa F LA6 LBL6)).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HPD) as N.
      replace (LBa F LA6 ([(pS, AS, nS)] ++ LBL6))
        with (map to_ablock (ac_lb F ++ LA6) ++ to_ablock (pS, AS, nS) :: (map to_ablock LBL6 ++ ac_fk F)) in N
        by (unfold LBa; rewrite !map_app, <- !app_assoc; reflexivity).
      replace (LBa F LA6 LBL6) with (map to_ablock (ac_lb F ++ LA6) ++ (map to_ablock LBL6 ++ ac_fk F))
        by (unfold LBa; rewrite !map_app, <- !app_assoc; reflexivity).
      exact (List.NoDup_remove_2 _ _ _ N). }
    (* ---- a stack address above s1, an address of a heap block: apart from what inflateBack writes ---- *)
    assert (NZBS : forall a, ac_s1 F <= a ->
                   ~ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a).
    { intros a Ha [Hs|[Hc|[Hw|(bq & blkq & Hbq & Ebq & Hr)]]].
      - unfold LibRepA.fp_strmA in Hs. clear - Hs Ha FBL S1a S1c ALO. lia.
      - unfold ZiBackStmtA.IBC_SIZE_A in Hc. clear - Hc Ha FBL S1a S1c ALO. lia.
      - unfold ZiBackStmtA.WIN_A in Hw. clear - Hw Ha R4T S1a S1c ALO. lia.
      - unfold LibRepA.inf_blksA in Hbq. rewrite WBN in Hbq. cbn in Hbq. destruct Hbq as [<-|[]].
        rewrite EBS in Ebq. injection Ebq as <-. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
        clear - Hr Ha SBT9 S1a S1c ALO. lia. }
    (* ---- what memset, a24A_s7, inflateBack and inflateBackEnd kept of m8: the window, st and c aside ---- *)
    assert (ZP89 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_sp F) a ->
              ~ (D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A) -> ~ (ac_fr F + 256 <= a < ac_fr F + 368) ->
              ~ (ac_fr F + 400 <= a < ac_fr F + 448) ->
              m9 (Mem.wa a) = m8 (Mem.wa a) /\ (wview psegs m8 (Mem.wa a) <> None -> wview psegs m9 (Mem.wa a) <> None)).
    { intros a Ha HC HW HS HCc.
      assert (HC1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a)
        by (apply (acl_mono24 (LBa F LA6 LBL6) _ (ac_sp F)); [intros x Hx; exact Hx| clear - ESPn; lia| exact HC]).
      assert (HCN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                      (map to_ablock (ac_lb F ++ LA6 ++ [(pS, AS, nS)] ++ LBL6) ++ ac_fk F) (ac_s1 F) a)
        by (apply (acl_mono24 (LBa F LA6 LBL6) _ (ac_s1 F)); [apply (lba_incl24 F LA6 LBL6 [(pS, AS, nS)])| apply Z.le_refl| exact HC1]).
      pose proof (acl_lo24 _ _ _ _ _ _ _ HP7 HC) as LOHI.
      (* m8 -> mC: memset's writes (c + 8 .. c + 40, its stack window, that window's shadow: zero at both) *)
      assert (EC : mC (Mem.wa a) = m8 (Mem.wa a)).
      { destruct (Z_lt_le_dec a ((ac_s1 F - 4096) / 8 + SHB)) as [L1|L1];
          [| destruct (Z_lt_le_dec a ((ac_s1 F - 4096) / 8 + SHB + 512)) as [L2|L2]].
        - apply MUC. rewrite Mem.wa_unsigned by exact Ha. unfold WC. cbn [outside]. rewrite SSH.
          (clear - HCc LOHI L1 S1a S1c ESPn ALO AL; Z.div_mod_to_equations; repeat split; lia).
        - unfold stk_shz0 in SZC.
          assert (R0 : shadow_of (ac_s1 F - 4096) <= a < shadow_of (ac_s1 F - 4096) + Z.of_nat (nshz (ac_s1 F - 4096) 4096)).
          { (rewrite SSH; unfold nshz; rewrite !Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8;
             rewrite Z2Nat.id by (clear - S8; Z.div_mod_to_equations; lia);
             clear - L1 L2 S8; Z.div_mod_to_equations; lia). }
          assert (IH0 : AddrA.img_hi <= a) by (clear - L1 S1a S1c ALO AL; unfold SHB in L1; Z.div_mod_to_equations; lia).
          rewrite (shz0_byte24 mC _ _ a SZC R0 IH0), (shz0_byte24 m8 _ _ a SZW8 R0 IH0). reflexivity.
        - apply MUC. rewrite Mem.wa_unsigned by exact Ha. unfold WC. cbn [outside]. rewrite SSH.
          (clear - HCc LOHI L2 S1a S1c ESPn ALO AL; Z.div_mod_to_equations; repeat split; lia). }
      (* mC -> mD: a24A_s7's writes (c's fields, 248(s1), 176(s1), st's first 12 bytes) *)
      assert (ED : mD (Mem.wa a) = mC (Mem.wa a)).
      { apply MUD. rewrite Mem.wa_unsigned by exact Ha. cbn [outside].
        (clear - HS HCc LOHI S1a S1c ESPn ALO AL; repeat split; lia). }
      (* mD -> mE: inflateBack writes st, c, the window and the state's block *)
      assert (NZB : ~ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a).
      { intros [Hs|[Hc|[Hw|(bq & blkq & Hbq & Ebq & Hr)]]].
        - unfold LibRepA.fp_strmA in Hs. apply HS. clear - Hs. lia.
        - unfold ZiBackStmtA.IBC_SIZE_A in Hc. apply HCc. clear - Hc. lia.
        - exact (HW Hw).
        - unfold LibRepA.inf_blksA in Hbq. rewrite WBN in Hbq. cbn in Hbq. destruct Hbq as [<-|[]].
          rewrite EBS in Ebq. injection Ebq as <-. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
          destruct HC as [H|[(iv & INiv & IVL & IVH)|[(b & Hb & Hr')|(a' & Ha' & Ea)]]].
          + clear - H Hr SBT9 S1a S1c ESPn ALO. lia.
          + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv INiv) as I1.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in I1. clear - IVH I1 Hr SBK9. lia.
          + assert (NE : b <> to_ablock (pS, AS, nS)) by (intros E; apply NIN; rewrite <- E; exact Hb).
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPD
                          (lba_incl24 F LA6 LBL6 [(pS, AS, nS)] _ Hb) INS8 NE) as DJ.
            cbn in DJ. clear - DJ Hr Hr'. lia.
          + assert (A'R : 0 <= a' < 2^47).
            { destruct Ha' as [H|[(iv & INiv & IVL & IVH)|(cc & Ac & nc & Hbc & Hrc)]]; [clear - H AL; lia| |].
              - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv INiv) as I1.
                pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv INiv) as I2.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in I1. clear - IVL IVH I1 I2. lia.
              - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP7 Hbc)
                  as (BB0 & _ & BB1). cbn in BB0, BB1.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BB0. clear - Hrc BB0 BB1 AH. lia. }
            rewrite Ea in Hr. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF in Hr.
            rewrite Z.shiftr_div_pow2 in Hr by (clear; lia). change (2 ^ 3) with 8 in Hr.
            clear - Hr A'R SBK9 AH. Z.div_mod_to_equations. lia. }
      destruct (ZPE a Ha HCN NZB) as [EE WE].
      (* mE -> m9: inflateBackEnd writes st's state field *)
      destruct (ZP9 a Ha HC1 ltac:(clear - HS; lia)) as [E9 W9].
      split; [rewrite E9, EE, ED, EC; reflexivity| intros X8; apply W9; apply WE; apply WMD; apply WMC; exact X8]. }
    (* ... and of m7: IBIW wrote st and the hook's counters *)
    assert (ZP79 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_sp F) a ->
              ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a
                 \/ (D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A)) ->
              ~ (ac_fr F + 256 <= a < ac_fr F + 448) ->
              m9 (Mem.wa a) = m7 (Mem.wa a) /\ (wview psegs m7 (Mem.wa a) <> None -> wview psegs m9 (Mem.wa a) <> None)).
    { intros a Ha HC HX HL.
      assert (HC1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a)
        by (apply (acl_mono24 (LBa F LA6 LBL6) _ (ac_sp F)); [intros x Hx; exact Hx| clear - ESPn; lia| exact HC]).
      destruct (ZP8 a Ha HC1 ltac:(intros [Hs|Hh]; [apply HL; unfold LibRepA.fp_strmA in Hs; clear - Hs; lia| apply HX; left; exact Hh]))
        as [E8 W8].
      destruct (ZP89 a Ha HC ltac:(intros Hw; apply HX; right; exact Hw) ltac:(clear - HL; lia) ltac:(clear - HL; lia))
        as [E9 W9].
      split; [rewrite E9; exact E8| intros X7; apply W9; apply W8; exact X7]. }
    (* ---- the facts the close reads at m9 ---- *)
    assert (WX : forall x : word, Mem.wa (bv_unsigned x) = x) by (intros x; unfold Mem.wa; apply Z_to_bv_bv_unsigned).
    assert (FKC : forall a, ac_fr F <= a < ac_fr F + 480 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a).
    { intros a Ha. right; right; left. exists (FKB24 cfk F). split; [exact INFKB| cbn; clear - Ha VSZK; lia]. }
    assert (FKCS : forall a, ac_fr F <= a < ac_fr F + 480 ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_sp F) a).
    { intros a Ha. right; right; left. exists (FKB24 cfk F). split; [exact INFKB| cbn; clear - Ha VSZK; lia]. }
    assert (WIN9 : rw_cells psegs m9 (D4 + 16)
                     [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice (InfBack.ibr_win res) 0 ZiBackStmtA.WIN_A))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact WINE|]. intros a Ha.
      cbn [cells_size csize] in Ha. rewrite Nat.add_0_r in Ha.
      rewrite Z2Nat.id in Ha by (clear; unfold ZiBackStmtA.WIN_A; lia). unfold ZiBackStmtA.WIN_A in Ha.
      refine (proj1 (ZP9 a _ _ _)).
      - clear - Ha WIH R4T AH. lia.
      - right; right; left. exists (to_ablock (r4, D4, 32784)).
        split; [apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INr4|].
        cbn. clear - Ha. lia.
      - clear - Ha DFD4 VSZK. lia. }
    assert (AEF9d : aef_cells psegs PAEF_BLOCK PAEF_EXT m9 d5).
    { pose proof HCI as (_ & (iv1 & IN1c & L1c & H1c) & (iv2 & IN2c & L2c & H2c)).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI _ IN1c) as I1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI _ IN2c) as I2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI _ IN1c) as I1'.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI _ IN2c) as I2'.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in I1, I2.
      assert (KA : forall A0 cs, rw_cells psegs m8 A0 cs ->
                   ((fst iv1 <= A0 /\ A0 + Z.of_nat (cells_size cs) <= snd iv1)
                    \/ (fst iv2 <= A0 /\ A0 + Z.of_nat (cells_size cs) <= snd iv2)) ->
                   rw_cells psegs m9 A0 cs).
      { intros A0 cs RC HR. eapply A_hsiteA.rw_cells_agreeA; [exact RC|]. intros a Ha.
        refine (proj1 (ZP89 a _ _ _ _ _)).
        - clear - Ha HR I1 I2 I1' I2'. lia.
        - right; left. destruct HR as [HR|HR]; [exists iv1| exists iv2]; split; [assumption| | assumption| ];
            clear - Ha HR; lia.
        - clear - Ha HR I1 I2 WIH. lia.
        - clear - Ha HR I1 I2 FBL. lia.
        - clear - Ha HR I1 I2 FBL. lia. }
      destruct AEF8 as (C1 & C2 & C3 & (rest & RL & C4)).
      unfold PAEF_EXT_MAX in H2c.
      split; [apply (KA _ _ C1); left; cbn [cells_size csize Nat.add]; clear - L1c H1c; lia|].
      split; [apply (KA _ _ C2); left; cbn [cells_size csize Nat.add]; clear - L1c H1c; lia|].
      split; [apply (KA _ _ C3); left; cbn [cells_size csize Nat.add]; clear - L1c H1c; lia|].
      exists rest. split; [exact RL|]. apply (KA _ _ C4). right.
      assert (CS1 : forall (n : nat) l, Z.of_nat (cells_size [CB n l]) = Z.of_nat n)
        by (intros n l; cbn [cells_size csize]; rewrite Nat.add_0_r; reflexivity).
      rewrite CS1. change (Z.of_nat 4096) with 4096. clear - L2c H2c; lia. }
    assert (AEF9 : aef_cells psegs PAEF_BLOCK PAEF_EXT m9 (sd_t d9 (d_t d4))) by (rewrite ED9; exact AEF9d).
    (* the library at m9: the new window (lrx_win_updA24), the rest of its footprint kept (libkeepWL24 over ZP79) *)
    assert (KPW : keepsA m7 m9 (fun a => A_hputLS.lib_fpA ZtRepA.tfpA d4 (pws c4) LA6 LBL6 HA7 a
                                        /\ ~ (D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A))).
    { eapply (libkeepWL24 F LA6 LBL6 (ac_sp F) m7 m9
                (fun a => (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a
                           \/ (D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A)) \/ (ac_fr F + 256 <= a < ac_fr F + 448))
                (fun a => D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A) d4 (pws c4) HA7
                (ac_L F) RNG4 (psa_m s) (ac_L F) RNG9 (psa_m sB9) _ cfk HP7 INFK);
        [ intros a Ha HC HX; apply (ZP79 a Ha HC); [intros H; apply HX; left; exact H| intros H; apply HX; right; exact H]
        | intros a [[Hh|Hw]|Hs]; [left; exact Hh| right; left; exact Hw| right; right; clear - Hs VSZK; lia]
        | exact HP9 | intros x Hx; exact Hx | exact LX7 ]. }
    pose proof (lrx_win_updA24 _ _ _ F m7 m9 d4 (pws c4) LA6 LBL6 HA7 (InfBack.ibr_win res) LA06 r4 D4 _ _ _
                  HP7 LX7 ELA6 WIN9 KPW WLE WBE) as LXW.
    assert (LR9 : LIBW24 (InfBack.ibr_win res) m9 (sd_t d9 (d_t d4)) (pws c4) LA6 ([] ++ LBL6)).
    { unfold LIBW24. cbn [app].
      apply (LR_VM m9 (sd_t d4 (zt_set_win (d_t d4) (InfBack.ibr_win res))) _ (pws c4) LA6 LBL6 (ex_intro _ HA7 LXW));
        rewrite ED9; cbn [d_h d_t d_blocks d_arena sd_t sd_blocks]; [exact Eh5| reflexivity| reflexivity| exact Ea5]. }
    (* the model's side at the close's D-state *)
    assert (WF5 : vm_wf d5).
    { rewrite ED5. pose proof (vw_alloc_n _ WF7) as WA7. destruct WF7; constructor; cbn; try assumption.
      rewrite EN34, EN13, EN01 in AN5. unfold ARM_TICKS_MAX in *. clear - AN5 RM2 WA7 EN34 EN13 EN01. lia. }
    assert (WF9 : vm_wf (sd_t d9 (d_t d4))) by (rewrite ED9; destruct WF5; constructor; cbn; assumption).
    assert (REL9 : vm_rel hp (ac_pay F) (ac_cfg F) (sd_t d9 (d_t d4)) c4) by (rewrite ED9, ED5; exact REL7).
    (* st .. c mapped at both ends *)
    assert (MPH9 : forall x : word, ac_fr F + 256 <= bv_unsigned x < ac_fr F + 448 -> m7 x <> None /\ m9 x <> None).
    { intros x Hx. pose proof (bv_unsigned_in_range 64 x) as XR. change (bv_modulus 64) with (2 ^ 64) in XR.
      split.
      - destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 368)) as [L1|L1].
        + refine (A_armexitA.cells_someA m7 _ _ CST7 _ x _); [clear - FBL; lia| cbn [cells_size csize]; clear - Hx L1; lia].
        + rewrite <- (WX x). rewrite <- (KF78 (bv_unsigned x) ltac:(clear - Hx; lia) ltac:(clear - L1; lia)). rewrite WX.
          destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 400)) as [L2|L2].
          * refine (A_armexitA.cells_someA m8 _ _ R18 _ x _); [clear - FBL; lia| cbn [cells_size csize]; clear - L1 L2; lia].
          * refine (A_armexitA.cells_someA m8 _ _ C8c _ x _); [clear - FBL; lia| cbn [cells_size csize]; clear - Hx L2; lia].
      - destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 312)) as [L1|L1];
          [| destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 320)) as [L2|L2]].
        + destruct (ZP9 (bv_unsigned x) XR (FKC (bv_unsigned x) ltac:(clear - Hx; lia)) ltac:(clear - L1; lia)) as [E _].
          rewrite !WX in E. rewrite E.
          refine (A_armexitA.cells_someA mE _ _ STE _ x _); [clear - FBL; lia|].
          unfold ZiBackStmtA.zstrm_back_cellsA. cbn [cells_size csize]. clear - Hx L1; lia.
        + refine (A_armexitA.cells_someA m9 _ _ PV9 _ x _); [clear - FBL; lia| cbn [cells_size csize]; clear - L1 L2; lia].
        + destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 368)) as [L3|L3].
          * destruct (ZP9 (bv_unsigned x) XR (FKC (bv_unsigned x) ltac:(clear - Hx; lia)) ltac:(clear - L2; lia)) as [E _].
            rewrite !WX in E. rewrite E.
            refine (A_armexitA.cells_someA mE _ _ STE _ x _); [clear - FBL; lia|].
            unfold ZiBackStmtA.zstrm_back_cellsA. cbn [cells_size csize]. clear - L2 L3; lia.
          * destruct (Z_lt_le_dec (bv_unsigned x) (ac_fr F + 400)) as [L4|L4].
            -- destruct (ZP89 (bv_unsigned x) XR (FKCS (bv_unsigned x) ltac:(clear - Hx; lia))
                           ltac:(clear - Hx DFD4 VSZK; unfold ZiBackStmtA.WIN_A; lia)
                           ltac:(clear - L3; lia) ltac:(clear - L4; lia)) as [E _].
               rewrite !WX in E. rewrite E.
               refine (A_armexitA.cells_someA m8 _ _ R18 _ x _); [clear - FBL; lia| cbn [cells_size csize]; clear - L3 L4; lia].
            -- destruct (ZP9 (bv_unsigned x) XR (FKC (bv_unsigned x) ltac:(clear - Hx; lia)) ltac:(clear - L3; lia)) as [E _].
               rewrite !WX in E. rewrite E.
               refine (A_armexitA.cells_someA mE _ _ CTXE _ x _); [clear - FBL; lia|].
               unfold ZiBackStmtA.ibctx_cellsA. cbn [cells_size csize]. clear - Hx L4; lia. }
    (* the stack from lo to the arm's sp at m9 (s1 .. sp: target_run's frame, kept writable by every step) *)
    assert (STK9 : stk psegs m9 (ac_lo F) (ac_sp F)).
    { apply (stk_merge psegs m9 (ac_lo F) (ac_s1 F) (ac_sp F)); [exact ST9| | clear - S1a ESPn; lia].
      apply stk_wv24; [clear - S1a S1c ALO AL; lia| clear - S1b ESPn; lia|].
      intros a Ha. pose proof STH7 as (_ & _ & SH7). destruct (SH7 a Ha) as [Wv7 _].
      assert (HA0 : 0 <= a < 2^64) by (clear - Ha S1b S1d ESPn; lia).
      assert (HCa : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a)
        by (left; clear - Ha S1b ESPn; lia).
      assert (HCaN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                       (map to_ablock (ac_lb F ++ LA6 ++ [(pS, AS, nS)] ++ LBL6) ++ ac_fk F) (ac_s1 F) a)
        by (left; clear - Ha S1b ESPn; lia).
      destruct (ZP8 a HA0 HCa
                  ltac:(intros [Hs|Hh]; [unfold LibRepA.fp_strmA in Hs; clear - Hs Ha FBL S1a S1c ALO; lia
                                        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh;
                                          clear - Hh Ha S1a S1c ALO AL; lia]))
        as [_ W8].
      apply W8 in Wv7. apply WMC in Wv7. apply WMD in Wv7.
      destruct (ZPE a HA0 HCaN (NZBS a ltac:(clear - Ha; lia))) as [_ WE].
      apply WE in Wv7.
      destruct (ZP9 a HA0 HCa ltac:(clear - Ha FBL S1a S1c ALO; lia)) as [_ W9].
      exact (W9 Wv7). }
    (* ---- the close at LIBW24 (old window in the D-state), then the new window put in (minvo_setwin24) ---- *)
    destruct (close_callL24 (LIBW24 (InfBack.ibr_win res)) F RNG4 RNG9 d4 (sd_t d9 (d_t d4)) s sB9 m7 m9 c4 LA6 LBL6 []
                errv6 (ac_sp F)
                (fun a => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a
                          \/ (D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A))
                (ac_fr F + 256) (ac_fr F + 448)) as (MO9W & PR79).
    { exact AOKS. }
    { exact MO7. }
    { clear - S1a ESPn; lia. }
    { apply Z.le_refl. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_l; [exact FPLE5| exact FPLE9]. }
    { unfold A_FK_LOC; clear; lia. }
    { clear; lia. }
    { rewrite VE; clear; lia. }
    { exact MPH9. }
    { intros a Ha HC HX HL. exact (ZP79 a Ha HC HX HL). }
    { intros a [Hh|Hw]; [right; left; exact Hh|].
      left. exists (r4, D4, 32784). split; [rewrite ELA6; apply lib_arena_app4L24|].
      unfold ab3_addr, ab3_size, ZiBackStmtA.WIN_A in *. cbn [fst snd]. clear - Hw; lia. }
    { intros a [Hh|Hw]; [right; exact Hh|].
      left. exists (r4, D4, 32784). split; [exact INr4|].
      unfold ab3_addr, ab3_size, ZiBackStmtA.WIN_A in *. cbn [fst snd]. clear - Hw; lia. }
    { exact HP9. }
    { rewrite SO9; exact SO8. }
    { exact AEF9. }
    { exact MI9. }
    { exact RT9. }
    { exact STK9. }
    { exact REL9. }
    { exact WF9. }
    { rewrite ED9; cbn [d_arena sd_t sd_blocks]; exact Ea5. }
    { reflexivity. }
    { rewrite ED9, ED5; reflexivity. }
    { rewrite ED9, ED5; reflexivity. }
    { exact LR9. }
    pose proof (minvo_setwin24 _ _ _ _ _ _ _ _ _ _ MO9W) as MO9.
    assert (ED9' : sd_t (sd_t d9 (d_t d4)) (zt_set_win (d_t (sd_t d9 (d_t d4))) (InfBack.ibr_win res)) = d9).
    { rewrite ED9. cbn [sd_t sd_blocks d_t]. rewrite Et5. reflexivity. }
    rewrite ED9' in MO9. cbn [app] in MO9.
    subst rce.
    assert (MC9 : MemInvAc LIB hp AI glob_shzA F RNG9 d9 sB9 m9 c4)
      by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG9 d9 sB9 m9 c4)); exists LA6, LBL6, errv6; exact MO9).
    (* ======== after the close: the first note (a24A_s9, NOTE), the second (a24A_s10, NOTE), a24A_fin, the exit ======== *)
    assert (FPK9 : fpk (ac_L F) RNG RNG9).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_l; [exact FPLE4|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_l; [exact FPLE5| exact FPLE9]. }
    assert (FP9 : fpA F RNG9)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG9 RNG _ _ m AOKS HP FPK9 FP).
    pose proof FP9 as (FSTK9 & FSTKS9 & FIMG9 & FIMGS9 & FAKR9 & FV9 & FVS9 & FFR9 & FFRS9).
    destruct (A38_kitA.frame_rngs38A F RNG9 AOK ESP FP9) as (RSo9 & RIMG9).
    (* ---- target_run's frame (s1 .. s1 + 704), mD -> m9 ---- *)
    assert (KSD9 : forall a, ac_s1 F <= a < ac_s1 F + 704 -> m9 (Mem.wa a) = mD (Mem.wa a)).
    { intros a Ha.
      assert (HA0 : 0 <= a < 2^64) by (clear - Ha S1b S1d; lia).
      assert (HCa : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a)
        by (left; clear - Ha S1b; lia).
      assert (HCaN : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI
                       (map to_ablock (ac_lb F ++ LA6 ++ [(pS, AS, nS)] ++ LBL6) ++ ac_fk F) (ac_s1 F) a)
        by (left; clear - Ha S1b; lia).
      rewrite (proj1 (ZP9 a HA0 HCa ltac:(clear - Ha FBL S1a S1c ALO; lia))).
      exact (proj1 (ZPE a HA0 HCaN (NZBS a ltac:(clear - Ha; lia)))). }
    assert (AFD : aframeA F T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv mD).
    { eapply (AFrameWA.aframe_setsA F T X4 _ hv sn st h2 fsv _ mC mD [(31%nat, Z.b2z kf); (22%nat, zlength inb)] FSV AFC MUD WMD).
      - constructor; [cbn; intros [E|[]]; discriminate E| constructor; [intros []| constructor]].
      - constructor; [cbv beta; split; [cbn [fst]; clear; lia| exact FLD]|].
        constructor; [cbv beta; split; [cbn [fst]; clear; lia| exact N176D]| constructor].
      - intros i Hi NI. assert (I31 : i <> 31%nat) by (intros ->; apply NI; cbn; left; reflexivity).
        assert (I22 : i <> 22%nat) by (intros ->; apply NI; cbn; right; left; reflexivity).
        cbn [disjoint_from]. clear - Hi I31 I22 FBL S1a S1c ALO. repeat split; try exact I; lia.
      - cbn [disjoint_from]. clear - FBL S1a S1c ALO. repeat split; try exact I; lia.
      - reflexivity. }
    assert (AF9 : aframeA F T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv m9).
    { pose proof AFD as AFDc. unfold aframeA in AFDc |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AFDc|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv FSV) in Ha.
      exact (KSD9 a Ha). }
    assert (FL9 : rw_cells psegs m9 (ac_s1 F + 248) [C8 (wz (Z.b2z kf))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact FLD|]. intros a Ha. cbn [cells_size csize] in Ha.
      apply KSD9. clear - Ha. lia. }
    assert (N9 : rw_cells psegs m9 (ac_s1 F + 176) [C8 (wz (zlength inb))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact N176D|]. intros a Ha. cbn [cells_size csize] in Ha.
      apply KSD9. clear - Ha. lia. }
    (* ---- the locals and their open shadow, m8 -> m9 (ZP89: client fake-frame addresses off st and c) ---- *)
    assert (KF89 : forall a, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ (ac_fr F + 256 <= a < ac_fr F + 368) ->
                   ~ (ac_fr F + 400 <= a < ac_fr F + 448) -> m9 (Mem.wa a) = m8 (Mem.wa a)).
    { intros a Ha HS HCc. refine (proj1 (ZP89 a _ (FKCS a ltac:(clear - Ha; lia)) _ HS HCc)).
      - clear - Ha FBL AH. lia.
      - clear - Ha DFD4 VSZK. unfold ZiBackStmtA.WIN_A. lia. }
    assert (KS89 : forall a, shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 -> m9 (Mem.wa a) = m8 (Mem.wa a)).
    { intros a Ha. rewrite SHF in Ha. unfold SHB in Ha. refine (proj1 (ZP89 a _ _ _ _ _)).
      - clear - Ha FKK VSZK AH. Z.div_mod_to_equations. lia.
      - right; right; right. exists (ac_fr F + 8 * (a - (ac_fr F / 8 + 2147450880))). split.
        + right; right. exists cfk, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk).
          split; [exact INFKB|]. clear - Ha VSZK FR32. Z.div_mod_to_equations. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite Z.shiftr_div_pow2 by (clear - Ha FKK FR32; Z.div_mod_to_equations; lia). change (2 ^ 3) with 8.
          clear - Ha FR32. Z.div_mod_to_equations. lia.
      - unfold amem_rng, HIGHMEM_LO, SHB in WAM. unfold ZiBackStmtA.WIN_A. clear - Ha WAM FBL AH. Z.div_mod_to_equations. lia.
      - clear - Ha FKK VSZK. Z.div_mod_to_equations. lia.
      - clear - Ha FKK VSZK. Z.div_mod_to_equations. lia. }
    assert (R09 : rw_cells psegs m9 (ac_fr F + 32) [CB 224 lj0]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact R08|]. intros a Ha. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r in Ha.
      apply KF89; clear - Ha; lia. }
    assert (R19 : rw_cells psegs m9 (ac_fr F + 368) [CB 32 lj1]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact R18|]. intros a Ha. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r in Ha.
      apply KF89; clear - Ha; lia. }
    assert (R29 : rw_cells psegs m9 (ac_fr F + 448) [CB 32 lj2]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact R28|]. intros a Ha. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r in Ha.
      apply KF89; clear - Ha; lia. }
    assert (SHO9 : rw_cells psegs m9 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SHO8|]. intros a Ha. rewrite CSZS in Ha. apply KS89. clear - Ha. lia. }
    (* ---- st (inflateBackEnd's state field 0) and c (inflateBack's ctx) at m9 ---- *)
    assert (STP9 : rw_cells psegs m9 (ac_fr F + 256)
                     ([CB 56 j1E] ++ [C8 (wz 0)]
                      ++ [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 j2E])).
    { pose proof STE as STE'. unfold ZiBackStmtA.zstrm_back_cellsA in STE'.
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mE (ac_fr F + 256)
                    [CB 56 j1E] _) STE') as (STa & STr).
      change (ac_fr F + 256 + Z.of_nat (cells_size [CB 56 j1E])) with (ac_fr F + 256 + 56) in STr.
      pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mE (ac_fr F + 256 + 56)
                    [C8 (wz Sst)] _) STr) as (_ & STc).
      change (ac_fr F + 256 + 56 + Z.of_nat (cells_size [C8 (wz Sst)])) with (ac_fr F + 256 + 56 + 8) in STc.
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m9 (ac_fr F + 256)
                      [CB 56 j1E] _)).
      change (ac_fr F + 256 + Z.of_nat (cells_size [CB 56 j1E])) with (ac_fr F + 256 + 56). split.
      - eapply A_hsiteA.rw_cells_agreeA; [exact STa|]. intros a Ha. cbn [cells_size csize] in Ha.
        refine (proj1 (ZP9 a _ (FKC a _) _)); clear - Ha FBL AH; lia.
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m9 (ac_fr F + 256 + 56)
                        [C8 (wz 0)] _)).
        change (ac_fr F + 256 + 56 + Z.of_nat (cells_size [C8 (wz 0)])) with (ac_fr F + 256 + 56 + 8). split; [exact PV9|].
        eapply A_hsiteA.rw_cells_agreeA; [exact STc|]. intros a Ha. cbn [cells_size csize] in Ha.
        refine (proj1 (ZP9 a _ (FKC a _) _)); clear - Ha FBL AH; lia. }
    assert (CCF9 : rw_cells psegs m9 (ac_fr F + 400)
                     (ZiBackStmtA.ibctx_cellsA (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (wz 0))).
    { eapply A_hsiteA.rw_cells_agreeA; [exact CTXE|]. intros a Ha.
      unfold ZiBackStmtA.ibctx_cellsA in Ha. cbn [cells_size csize Nat.add] in Ha.
      refine (proj1 (ZP9 a _ (FKC a _) _)); clear - Ha FBL AH; lia. }
    (* ==== a24A_s9 + NOTE: dsl_note(V, .str.69, wb, n, the flag, rc, the end's result) ==== *)
    pose proof K1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO01 & _).
    pose proof K3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO13 & _).
    pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO34 & _).
    assert (Eob9 : d_out_bytes d9 = d_out_bytes d4) by (rewrite ED9, ED5; reflexivity).
    assert (OB9 : d_out_bytes d9 + 239 + 239 < 2^63).
    { rewrite Eob9, EO34, EO13, EO01. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. clear - RM3. lia. }
    assert (KB01 : 0 <= Z.b2z kf <= 1) by (clear; destruct kf; cbn; lia).
    assert (ZN : 0 <= zlength inb) by (unfold zlength; clear; lia).
    assert (ZB : 0 <= Z.of_nat (length inb) <= 8192)
      by (clear - LZ; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
          try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *; lia).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A24_walk.a24A_s9 FR9 fc9 (ac_s1 F) (V_A F) _ RNG9 m9 (wz Z_OK) (wz (8 + u8_val c P mod 8)) (wz (zlength inb))
              (wz (InfBack.ibr_rc res)) (wz (Z.b2z kf)));
      [ exact S1d | exact S1b | exact N9 | exact FL9
      | exact (RSo9 176 ltac:(clear; lia) ltac:(clear; lia)) | exact (RSo9 248 ltac:(clear; lia) ltac:(clear; lia)) | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE F RNG9 d9 sB9 m9 c4 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_back_wb _
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (8 + u8_val c P mod 8);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (zlength inb);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (Z.b2z kf);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (InfBack.ibr_rc res);
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i Z_OK]
                A_A24_walk.A24_FMT68 (ac_s1 F) []);
        [ exact AOKS | exact FP9 | exact MC9 | exact SMF0 | exact SMF3
        | (unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia)
        | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia)
        | (clear - A32 ESPn; Z.div_mod_to_equations; lia)
        | (cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1b S1d; lia)
        | (vm_compute; reflexivity)
        | (cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]; rewrite !Z_to_bv_unsigned;
           change (bv_modulus 64) with (2^64); rewrite !A_copyTA.mod64_mod32CT;
           repeat split;
           first [ exact I | reflexivity
                 | (apply Z.mod_small; try change (bv_modulus 64) with (2^64); clear - ZB; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; lia)
                 | (clear - WBM KB01 RCRE ZB; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; try unfold Z_OK; lia) ])
        | (unfold DslZlib.nl;
           first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines_IB.zline_ib_wb ];
           first [ exact RCRE | (clear - WBM; lia) | (clear - ZB; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; lia) | (clear - KB01; destruct kf; cbn; lia)
                 | (unfold Z_OK; clear; lia) ])
        | (vm_compute; reflexivity)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_wb_line_len (8 + u8_val c P mod 8) (zlength inb)
                   (Z.b2z kf) (InfBack.ibr_rc res) Z_OK)
        | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_wb_line_bytes (8 + u8_val c P mod 8) (zlength inb)
                   (Z.b2z kf) (InfBack.ibr_rc res) Z_OK)
        | (clear - OB9; lia) | exact FRM9 ]. }
    cbv beta. intros [[] d10] sN10 RNG10 ms10 (FPLE10 & PO10).
    destruct PO10 as (n10a & n10b & n10c & c10a & c10b & c10c & c10d & c10e & c10f & c10g & c10h & n10d & n10e & n10f & n10g
                      & FR10 & fc10 & m10 & -> & FRM10 & Ed10 & MC10 & PR910 & MU910 & WM910 & KP10).
    cbn [fst snd] in Ed10, MC10 |- *. subst d10. cbv beta.
    match type of MC10 with context [A_nsiteS.vnote_dA true ?l _] => set (l1 := l) in * end.
    change (A_nsiteS.vnote_dA true l1 d9) with (vnote_d true l1 d9) in *.
    assert (LL1 : 1 <= zlength l1 <= 239)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_wb_line_len (8 + u8_val c P mod 8) (zlength inb)
                  (Z.b2z kf) (InfBack.ibr_rc res) Z_OK).
    assert (FPK10 : fpk (ac_L F) RNG RNG10)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK9 FPLE10).
    assert (FP10 : fpA F RNG10)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG10 RNG _ _ m AOKS HP FPK10 FP).
    pose proof FP10 as (FSTK10 & FSTKS10 & FIMG10 & FIMGS10 & FAKR10 & FV10 & FVS10 & FFR10 & FFRS10).
    destruct (A38_kitA.frame_rngs38A F RNG10 AOK ESP FP10) as (RSo10 & RIMG10).
    (* ---- the locals, their shadow and the frame across the first note ---- *)
    assert (RL910 : forall A0 cs, ac_fr F + 32 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_fr F + 480 ->
                      rw_cells psegs m9 A0 cs -> rw_cells psegs m10 A0 cs).
    { intros A0 cs H1 H2 C. apply (A_inllwA.lw_keepVA AI F m9 m10 _ _ AOKS PR910 C). left. unfold A_FK_LOC. rewrite VE.
      clear - H1 H2. lia. }
    assert (SHO10 : rw_cells psegs m10 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { apply (A_inllwA.lw_keepVA AI F m9 m10 _ _ AOKS PR910 SHO9). right. rewrite CSZS. unfold A_FK_LSH_LO, A_FK_LSH_HI.
      clear. lia. }
    assert (AF10 : aframeA F T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv m10).
    { pose proof AF9 as AF9c. unfold aframeA in AF9c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF9c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv FSV) in Ha.
      apply KP10. clear - Ha S1b. lia. }
    (* c's out-state at m10, its pad word as four bytes (a24A_s10's form) *)
    assert (CC10 : rw_cells psegs m10 (ac_fr F + 400 + 16)
                     [C8 (wz (ZArmsGen.ibo_total (InfBack.ibr_outs res))); C8 (wz (ZArmsGen.ibo_calls (InfBack.ibr_outs res)));
                      C4 (wz (ZArmsGen.ibo_stopped (InfBack.ibr_outs res))); CB 4 (Mem.le4 (wz 0));
                      C8 (wz (ZArmsGen.ibo_h (InfBack.ibr_outs res)))]).
    { apply RL910; [clear; lia| cbn [cells_size csize Nat.add]; clear; lia|].
      pose proof CCF9 as CCF9'. unfold ZiBackStmtA.ibctx_cellsA in CCF9'.
      pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m9 (ac_fr F + 400)
                    [C8 _; C4 _; C4 _] _) CCF9')) as CCb.
      match type of CCb with rw_cells _ _ ?a0 _ => replace a0 with (ac_fr F + 400 + 16) in CCb by (cbn; clear; lia) end.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.InitMem.rw_cells_recast; [exact CCb| | |].
      - cbn. repeat split; try reflexivity; try exact I; try apply Mem.length_le4.
      - cbn [cells_bytes cbytes app]. reflexivity.
      - reflexivity. }
    (* ==== a24A_s10 + NOTE: dsl_note(V, .str.70, c's total, calls, stopped, h) ==== *)
    pose proof IBOE as (OT & OC & OS & OH). unfold IB_OUT_MAX, ZiBackStmtA.WIN_A in OT.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A24_walk.a24A_s10 FR10 fc10 (ac_s1 F) (V_A F) _ RNG10 m10 (ac_fr F + 400)
              (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) (wz (ZArmsGen.ibo_total (InfBack.ibr_outs res)))
              (wz (ZArmsGen.ibo_calls (InfBack.ibr_outs res))) (wz (ZArmsGen.ibo_h (InfBack.ibr_outs res))) (Mem.le4 (wz 0)));
      [ clear - OS; lia | clear - FBL; lia | clear - FBL AH; lia | exact CC10
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR10| clear; lia| clear; lia] | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    assert (PC4 : d_pc d4 <= d_fe d4).
    { pose proof (mf_pc _ _ _ (A_libfullA.mf_of_mfA8 _ _ _ MF4)) as X1.
      pose proof (mf_fe _ _ _ (A_libfullA.mf_of_mfA8 _ _ _ MF4)) as X2. clear - X1 X2. lia. }
    assert (PC9 : d_pc d9 <= d_fe d9) by (rewrite ED9, ED5; exact PC4).
    pose proof (vnote_d_mf true l1 d9 (proj2 LL1) PC9) as MF9n.
    assert (OB10 : d_out_bytes (vnote_d true l1 d9) + 239 < 2^63)
      by (pose proof (mf_out_bytes _ _ _ MF9n) as XO; clear - XO OB9 LL1; lia).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NOTE F RNG10 _ sN10 m10 _ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_outn _
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (ZArmsGen.ibo_total (InfBack.ibr_outs res));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (ZArmsGen.ibo_calls (InfBack.ibr_outs res));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (ZArmsGen.ibo_stopped (InfBack.ibr_outs res));
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_lu (ZArmsGen.ibo_h (InfBack.ibr_outs res))]
                A_A24_walk.A24_FMT69 (ac_s1 F) []);
        [ exact AOKS | exact FP10 | exact MC10 | exact SMF0 | exact SMF3
        | (unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia)
        | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia)
        | (clear - A32 ESPn; Z.div_mod_to_equations; lia)
        | (cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1b S1d; lia)
        | (vm_compute; reflexivity)
        | (cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]; rewrite !Z_to_bv_unsigned;
           change (bv_modulus 64) with (2^64); rewrite !A_copyTA.mod64_mod32CT;
           repeat split;
           first [ exact I | reflexivity
                 | (apply Z.mod_small; try change (bv_modulus 64) with (2^64); clear - OT OC OH; lia)
                 | (clear - OT OC OS OH; lia) ])
        | (unfold DslZlib.nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines_IB.zline_ib_outn;
           clear - OT OC OS OH; lia)
        | (vm_compute; reflexivity)
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_outn_line_len
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_outn_line_bytes
        | exact OB10 | exact FRM10 ]. }
    cbv beta. intros [[] d11] sN11 RNG11 ms11 (FPLE11 & PO11).
    destruct PO11 as (n11a & n11b & n11c & c11a & c11b & c11c & c11d & c11e & c11f & c11g & c11h & n11d & n11e & n11f & n11g
                      & FR11 & fc11 & m11 & -> & FRM11 & Ed11 & MC11 & PR1011 & MU1011 & WM1011 & KP11).
    cbn [fst snd] in Ed11, MC11 |- *. subst d11. cbv beta.
    match type of MC11 with context [A_nsiteS.vnote_dA true ?l (vnote_d true l1 d9)] => set (l2 := l) in * end.
    change (A_nsiteS.vnote_dA true l2 (vnote_d true l1 d9)) with (vnote_d true l2 (vnote_d true l1 d9)) in *.
    assert (LL2 : 1 <= zlength l2 <= 239)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_outn_line_len
                  (ZArmsGen.ibo_total (InfBack.ibr_outs res)) (ZArmsGen.ibo_calls (InfBack.ibr_outs res))
                  (ZArmsGen.ibo_stopped (InfBack.ibr_outs res)) (ZArmsGen.ibo_h (InfBack.ibr_outs res))).
    assert (FPK11 : fpk (ac_L F) RNG RNG11)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK10 FPLE11).
    assert (FP11 : fpA F RNG11)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG11 RNG _ _ m AOKS HP FPK11 FP).
    pose proof FP11 as (FSTK11 & FSTKS11 & FIMG11 & FIMGS11 & FAKR11 & FV11 & FVS11 & FFR11 & FFRS11).
    destruct (A38_kitA.frame_rngs38A F RNG11 AOK ESP FP11) as (RSo11 & RIMG11).
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG11 _ sN11 m11 _) MC11) as (LA11 & LBL11 & errv11 & MO11).
    pose proof MO11 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI11 & _).
    assert (SHO11 : rw_cells psegs m11 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { apply (A_inllwA.lw_keepVA AI F m10 m11 _ _ AOKS PR1011 SHO10). right. rewrite CSZS. unfold A_FK_LSH_LO, A_FK_LSH_HI.
      clear. lia. }
    assert (AF11 : aframeA F T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv m11).
    { pose proof AF10 as AF10c. unfold aframeA in AF10c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF10c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv FSV) in Ha.
      apply KP11. clear - Ha S1b. lia. }
    (* r2: no op index in the frame (a24A_fin: s4 := s3) *)
    (* ==== the last note's return: a24A_fin (st's and c's shadow f8 again), the clamp exit ==== *)
    apply A_hsiteA.implMDA_retD'.
    eapply (A_A24_sh.a24A_fin FR11 fc11 (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG11 m11 (InfBack.ibr_rc res) (wz 24));
      [ exact RCRE
      | (rewrite SHF; unfold SHB; clear - FKK; Z.div_mod_to_equations; lia)
      | (rewrite SHF; unfold SHB; clear - FKK VSZK AH; Z.div_mod_to_equations; lia)
      | exact MI11 | exact SHO11
      | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS11| clear; lia| clear; lia])
      | ].
    intros m12 MU1112 WM1112 MI12 SHF12 y10' y21'.
    (* ---- the invariant across the re-poison (a local-shadow write: A_inllwA.minvc_lwA) ---- *)
    destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG11 _ sN11 m11 m12 _ LA11 LBL11
                errv11 [(shadow_of (ac_fr F) + 32, shadow_of (ac_fr F) + 56)] AOKS MO11 MU1112 WM1112 MI12
                ltac:(unfold A_inllwA.lw_piecesA; constructor;
                      [cbn [fst snd]; right; unfold A_FK_LSH_LO, A_FK_LSH_HI; clear; lia| constructor]))
      as (MC12 & PR1112).
    assert (AF12 : aframeA F T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv m12).
    { apply (AFrameWA.aframe_keepA F T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv _ m11 m12 FSV AF11 MU1112 WM1112).
      cbn [disjoint_from]. split; [| exact I]. right. rewrite SHF. unfold SHB.
      clear - FKK VSZK S1a S1c AL AH. Z.div_mod_to_equations. lia. }
    assert (RLE : forall A0 cs, ac_fr F + 32 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_fr F + 480 ->
                    rw_cells psegs m9 A0 cs -> rw_cells psegs m12 A0 cs).
    { intros A0 cs H1 H2 C.
      assert (C11 : rw_cells psegs m11 A0 cs).
      { apply (A_inllwA.lw_keepVA AI F m10 m11 _ _ AOKS PR1011 (RL910 A0 cs H1 H2 C)). left. unfold A_FK_LOC. rewrite VE.
        clear - H1 H2. lia. }
      eapply rw_cells_transport; [exact C11| exact MU1112| exact WM1112|].
      cbn [disjoint_from]. split; [| exact I]. rewrite SHF. unfold SHB. clear - H1 H2 FKK VSZK. Z.div_mod_to_equations. lia. }
    assert (AK12 : afkA F m12).
    { split; [| exact SHF12].
      apply (loc_join24 m12 (ac_fr F) lj0 lj1 lj2
               ([CB 56 j1E] ++ [C8 (wz 0)]
                ++ [C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 j2E])
               (ZiBackStmtA.ibctx_cellsA (A1 + 16) (InfBack.ibr_ins res) (InfBack.ibr_outs res) (wz 0))).
      - apply RLE; [clear; lia| change (Z.of_nat (cells_size [CB 224 lj0])) with 224; clear; lia| exact R09].
      - apply RLE; [clear; lia| cbn [cells_size csize app Nat.add]; clear; lia| exact STP9].
      - reflexivity.
      - apply RLE; [clear; lia| change (Z.of_nat (cells_size [CB 32 lj1])) with 32; clear; lia| exact R19].
      - apply RLE; [clear; lia| unfold ZiBackStmtA.ibctx_cellsA; cbn [cells_size csize Nat.add]; clear; lia| exact CCF9].
      - reflexivity.
      - apply RLE; [clear; lia| change (Z.of_nat (cells_size [CB 32 lj2])) with 32; clear; lia| exact R29]. }
    assert (PRm12 : presFA AI F (winArmA F) m m12).
    { eapply ASpPres.presFA_trans; [| exact PR1112].
      eapply ASpPres.presFA_trans; [| exact (ASpPres.presFA_weaken AI F _ _ _ _ PR1011 WVA)].
      eapply ASpPres.presFA_trans; [| exact (ASpPres.presFA_weaken AI F _ _ _ _ PR910 WVA)].
      eapply ASpPres.presFA_trans; [exact PRm7| exact PR79]. }
    (* ---- the model's side: dinv and the frame count ---- *)
    assert (DI5 : dinv d5).
    { rewrite ED5. apply A_wisiteA.dinv_allocW; [exact DI4| |].
      - pose proof (vw_alloc_n _ WF7) as WA7. rewrite EN34, EN13, EN01 in AN5. unfold ARM_TICKS_MAX in *.
        clear - AN5 RM2 WA7 EN34 EN13 EN01. lia.
      - exact (A_wisiteA.ids_ok_growW _ (d_blocks d4) (d_alloc_n d4) (d_alloc_n d5) (di_ids _ DI4) IDS5 NDnb (proj1 AN5)). }
    assert (DI9 : dinv d9).
    { rewrite ED9. destruct DI5 as [W5 L5 Ar5 H05 BY5 ID5]. pose proof (di_ids _ DI4) as (DFI & DND).
      constructor; cbn; try assumption.
      - destruct W5; constructor; cbn; assumption.
      - split; [| exact DND]. eapply Forall_impl; [| exact DFI]. cbn. intros x Hx. clear - Hx AN5. lia. }
    assert (MF49 : mf 1 d4 d9)
      by (rewrite ED9, ED5; constructor; cbn; first [reflexivity | (exists []; reflexivity) | (clear - AN5 PC4; lia)]).
    assert (PC10 : d_pc (vnote_d true l1 d9) <= d_fe (vnote_d true l1 d9))
      by (pose proof (mf_pc _ _ _ MF9n) as X1; pose proof (mf_fe _ _ _ MF9n) as X2; clear - X1 X2 PC9; lia).
    assert (MF012 : mf 3 d (vnote_d true l2 (vnote_d true l1 d9))).
    { replace 3 with (0 + 0 + 0 + 1 + 1 + 1) by reflexivity.
      eapply mf_trans;
        [ eapply mf_trans;
            [ eapply mf_trans;
                [ eapply mf_trans;
                    [ eapply mf_trans; [exact MF1| exact MF3| clear; lia| clear; lia]
                    | exact (A_libfullA.mf_of_mfA8 _ _ _ MF4)| clear; lia| clear; lia]
                | exact MF49| clear; lia| clear; lia]
            | exact MF9n| clear; lia| clear; lia]
        | apply vnote_d_mf; [exact (proj2 LL2)| exact PC10]| clear; lia| clear; lia]. }
    (* ==== at the clamp entry: arm_clampQ_introA, then A38_kitA.endR38 ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG11 24%N
              (if InfBack.ibr_rc res =? Z_STREAM_END then DSL_OK else DSL_LIBERR) d (vnote_d true l2 (vnote_d true l1 d9)) sN11
              T (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv m m12);
      [ (destruct (InfBack.ibr_rc res =? Z_STREAM_END); unfold DSL_OK, DSL_LIBERR; clear; lia) | ].
    eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG11 d (vnote_d true l2 (vnote_d true l1 d9)) sN11 m m12 _ T
              (AFrameWA.ascr_set176 (AFrameWA.ascr_set248 X4 (Z.b2z kf)) (zlength inb)) hv sn st h2 fsv 3);
      [ exact FPK11 | exact FP11 | exact ESP | exact AOK | exact MC12 | exact AF12 | exact AK12 | exact PRm12
      | apply vnote_d_dinv; [exact (proj2 LL2)| exact OB10| apply vnote_d_dinv; [exact (proj2 LL1)| clear - OB9; lia| exact DI9]]
      | exact MF012 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia)
      | exact FRM11 ].
  Qed.

  Lemma inf_back_A_s :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (hv sn st h2 : word),
    forall (fsv : list cell),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (FSV : cells_size fsv = 104%nat),
    let X4 : ascrA := X in
    forall (LBS : list byte),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < Z.of_nat (length (d_prog d))),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (RV14 : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (FRM : frm0 fc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (pb : aptrA),
    forall (Ab nb : Z),
    forall (EBUF : ac_buf F = (pb, Ab, nb)),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + Z.of_nat (length (d_cfg d)) <= ac_pay F),
    forall (IB3 : ac_pay F + Z.of_nat (length (d_prog d)) <= Ab + nb),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (AOKS : actx_siteA F),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (FIMGS : ExecF.rng RNG (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = Z.of_nat (length (d_prog d))),
    forall (E3 : mv_pc c = d_pc d),
    forall (E4 : mv_op_off c = d_op_off d),
    forall (E5 : mv_frame_end c = d_fe d),
    forall (Erest : mv_cfg c = ac_cfg F ∧ mv_cfg_len c = Z.of_nat (length (d_cfg d)) ∧ mv_repeats c = d_repeats d ∧ mv_terse c = zb (d_terse d) ∧ mv_step_max c = d_step_max d ∧ mv_budget c = d_budget d ∧ mv_steps c = d_steps d ∧ mv_n_ok c = d_n_ok d ∧ mv_n_liberr c = d_n_liberr d ∧ mv_n_skip c = d_n_skip d ∧ mv_saw_liberr c = zb (d_saw_liberr d) ∧ mv_last_rc c = d_last_rc d ∧ mv_n_chk c = d_n_chk d ∧ mv_n_fail c = d_n_fail d ∧ mv_failed c = zb (d_failed d) ∧ mv_alloc_base c = d_alloc_base d ∧ mv_out_bytes c = d_out_bytes d ∧ mv_out_written c = d_out_written d ∧ mv_digest c = d_digest d ∧ mv_rng c = d_rng d ∧ mv_live c = d_live d ∧ hs_rel hp (d_h d) (mv_h c) ∧ mv_bits c = d_bits d ∧ mv_nbits c = d_nbits d),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (S1a : ac_lo F + (131072 - 704) <= ac_s1 F),
    forall (S1b : ac_s1 F + 704 <= 2 ^ 47),
    forall (S1c : ATOP + 4096 <= ac_lo F),
    forall (S1d : 0 <= ac_s1 F),
    forall (FBL : 6529024 <= ac_fr F ∧ ac_fr F + 1128 <= ATOP),
    forall (VLO38 : V_A F + 648 <= ac_lo F),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (b1 : Z),
    forall (d1 : DS),
    forall (EU1 : u8DA d = (b1, d1)),
    forall (UB1 : b1 = u8_val c (to_bytes (d_prog d))),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeepA d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (PC1 : d_pc d1 <= d_fe d1),
    forall (kf : bool),
    forall (d3 : DS),
    forall (EFL : flagD d1 = (kf, d3)),
    forall (KFV : Z.b2z kf = flag_val c1 P),
    let c3 : vmc := flag_vmc c1 P in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (K3 : dkeepA d1 d3),
    forall (MF3 : mf 0 d1 d3),
    forall (DI3 : dinv d3),
    forall (m1 : mem),
    forall (MI1 : mem_inv psegs m1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (pb, Ab, nb) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (cfk : Z),
    forall (INFK : In (FKB24 cfk F) (ac_fk F)),
    forall (VSZK : 480 + 648 <= AFake_iface.fk_fsize cfk),
    forall (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : amem_rng (V_A F) A_V_SIZE),
    forall (VIM : 6529024 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (BK : ABase.ablk Ab (Ab + nb)),
    forall (BS : 1 <= nb),
    forall (BT : Ab + nb <= ATOP),
    forall (INBL : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := Ab; ABase.ab_size := nb |} (LBa F LA LBL)),
    forall (RPG : Ab <= ac_pay F → ac_pay F + Z.of_nat (length (d_prog d)) <= Ab + nb → 0 < Z.of_nat (length (d_prog d)) → ExecF.rng RNG (ac_pay F) (Z.of_nat (length (d_prog d))) ∧ ExecF.rng RNG (shadow_of (ac_pay F)) (Z.of_nat (nshz (ac_pay F) (Z.of_nat (length (d_prog d)))))),
    forall (VF0 : 0 <= ac_fr F),
    forall (VLO : V_A F + 648 <= ac_lo F),
    forall (VS1 : V_A F + 648 <= ac_s1 F),
    forall (S10 : 0 <= ac_s1 F),
    forall (S1H : ac_s1 F + 704 <= 2 ^ 64),
    forall (m2 : mem),
    forall (y10 y12 y13 : word),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (PD1 : to_bytes (d_prog d1) = P),
    forall (PLP1 : 0 < zlength (d_prog d1)),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (T1 : zt_in_ok (d_t d1) = true),
    forall (T2 : zt_out_ok (d_t d1) = true),
    forall (T3 : zt_dict_ok (d_t d1) = true),
    forall (T4 : zt_win_ok (d_t d1) = true),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 j3 : list byte),
    forall (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SCO : rw_cells psegs m2 AddrA.d_sc_out [C8 (wz (A2 + 16))]),
    forall (SCD : rw_cells psegs m2 AddrA.d_sc_dict [C8 (wz (A3 + 16))]),
    forall (SCW : rw_cells psegs m2 AddrA.d_sc_win [C8 (wz (A4 + 16))]),
    forall (J1 : rw_cells psegs m2 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
    forall (J2 : rw_cells psegs m2 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
    forall (J3 : rw_cells psegs m2 (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
    forall (IN1 : In (p1, A1, 8208) LA2),
    forall (B1K : 6529024 <= A1 ∧ A1 + 8208 <= 2147446784 ∨ 17594333495296 <= A1 ∧ A1 + 8208 <= ATOP),
    forall (B1T : A1 + 8208 <= ATOP),
    forall (RSo : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG (ac_s1 F + o) 8),
    forall (RIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (AFSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 hv sn st h2 fsv)) = 704),
    forall (AFLO2 : rw_cells psegs m2 (ac_s1 F) (map (λ z : Z, C8 (wz z)) [at_j0 T; at_j8 T; at_j16 T; ac_fr F + 576; ac_fr F + 408; shadow_of (ac_fr F) + 60; ac_fr F; ac_fr F; ac_fr F + 400; ac_fr F + 96; ac_fr F + 256; ac_fr F + 224; ac_fr F + 208; ac_fr F + 64; ax_112 X4; ax_120 X4; ax_128 X4; ax_136 X4; ax_144 X4; ax_152 X4; ax_160 X4; ax_168 X4; ax_176 X4; AddrA.p_target_run__394; ac_fr F + A_V_OFF + 208; ac_fr F + 192; ac_fr F + 32; ac_fr F + 240; ac_fr F + 144; ac_fr F + 128; ac_fr F + 176; ax_248 X4; at_f256 T; 18446744073709551616 - 4194177; ac_fr F + A_V_OFF + 16; at_repeats T; 18446744073709551616 - 4177905; 18446744073709551616 - 4186097; 16400; at_step_max T; at_terse T; at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T; AddrA.d_ihdr; ac_fr F + 568; 8208; ac_fr F + 1264; 32784; ac_fr F + 584; ax_424 X4; AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c; SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c; at_rep T; AddrA.p_target_run__514; ac_fr F + A_V_OFF + 176; ac_fr F + 560; 18446744073709551616 - 4194305; ac_fr F + 160; fnv_prime; fnv_basis; at_j544 T; at_j552 T; ac_fr F])),
    forall (NB1 : mv_nbits c1 = 0),
    forall (m3 : mem),
    forall (y12' : word),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (T13 : zt_in_ok (d_t d3) = true),
    forall (T23 : zt_out_ok (d_t d3) = true),
    forall (T33 : zt_dict_ok (d_t d3) = true),
    forall (T43 : zt_win_ok (d_t d3) = true),
    forall (LA03 : list ablk3),
    forall (q1 q2 q3 q4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (k1 k2 k3 : list byte),
    forall (ELA3 : LA3 = LA03 ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, B2, 16400); (q1, B1, 8208)]),
    forall (SCO3 : rw_cells psegs m3 AddrA.d_sc_out [C8 (wz (B2 + 16))]),
    forall (SCD3 : rw_cells psegs m3 AddrA.d_sc_dict [C8 (wz (B3 + 16))]),
    forall (SCW3 : rw_cells psegs m3 AddrA.d_sc_win [C8 (wz (B4 + 16))]),
    forall (K13 : rw_cells psegs m3 (B1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) k1]),
    forall (K23 : rw_cells psegs m3 (B2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) k2]),
    forall (K33 : rw_cells psegs m3 (B3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) k3]),
    forall (INq1 : In (q1, B1, 8208) LA3),
    forall (INq4 : In (q4, B4, 32784) LA3),
    forall (Q1K : 6529024 <= B1 ∧ B1 + 8208 <= 2147446784 ∨ 17594333495296 <= B1 ∧ B1 + 8208 <= ATOP),
    forall (Q1T : B1 + 8208 <= ATOP),
    forall (Q4K : 6529024 <= B4 ∧ B4 + 32784 <= 2147446784 ∨ 17594333495296 <= B4 ∧ B4 + 32784 <= ATOP),
    forall (Q4T : B4 + 32784 <= ATOP),
    forall (AFLO3 : rw_cells psegs m3 (ac_s1 F) (map (λ z : Z, C8 (wz z)) [at_j0 T; at_j8 T; at_j16 T; ac_fr F + 576; ac_fr F + 408; shadow_of (ac_fr F) + 60; ac_fr F; ac_fr F; ac_fr F + 400; ac_fr F + 96; ac_fr F + 256; ac_fr F + 224; ac_fr F + 208; ac_fr F + 64; ax_112 X4; ax_120 X4; ax_128 X4; ax_136 X4; ax_144 X4; ax_152 X4; ax_160 X4; ax_168 X4; ax_176 X4; AddrA.p_target_run__394; ac_fr F + A_V_OFF + 208; ac_fr F + 192; ac_fr F + 32; ac_fr F + 240; ac_fr F + 144; ac_fr F + 128; ac_fr F + 176; ax_248 X4; at_f256 T; 18446744073709551616 - 4194177; ac_fr F + A_V_OFF + 16; at_repeats T; 18446744073709551616 - 4177905; 18446744073709551616 - 4186097; 16400; at_step_max T; at_terse T; at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T; AddrA.d_ihdr; ac_fr F + 568; 8208; ac_fr F + 1264; 32784; ac_fr F + 584; ax_424 X4; AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c; SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c; at_rep T; AddrA.p_target_run__514; ac_fr F + A_V_OFF + 176; ac_fr F + 560; 18446744073709551616 - 4194305; ac_fr F + 160; fnv_prime; fnv_basis; at_j544 T; at_j552 T; ac_fr F])),
    let m4 : mem := m3 in
    forall (SCB : AddrA.d_sc_in + 8 <= 6529024),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (PLP3 : 0 < zlength (d_prog d3)),
    forall (inb : list Z),
    forall (d4 : DS),
    forall (RNG4 : footprint),
    forall (FPLE4 : ITreeAU2.fp_le RNG RNG4),
    forall (u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 : word),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m5 : mem),
    forall (c4 : vmc),
    forall (FRM4 : frm0 fc4),
    forall (EH4 : mv_h c4 = mv_h c3),
    forall (EA4 : mv_arena c4 = mv_arena c3),
    forall (K34 : dkeepA d3 d4),
    forall (MF4 : A_ksiteS.mfA 0 d3 d4),
    forall (DI4 : dinv d4),
    forall (INB4 : zlength inb <= Z.of_N (A_stageSo.scr_capA 0)),
    forall (INBR : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (INBB : bytes_at psegs m5 (A1 + 16) (to_bytes inb)),
    forall (FP4 : fpA F RNG4),
    forall (FSTK4 : ExecF.rng RNG4 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS4 : ExecF.rng RNG4 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FIMGS4 : ExecF.rng RNG4 (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR4 : AFake_iface.afake_rng (ac_L F) RNG4),
    forall (FV4 : ExecF.rng RNG4 (V_A F) A_V_SIZE),
    forall (FVS4 : ExecF.rng RNG4 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR4 : ExecF.rng RNG4 (ac_fr F) 2048),
    forall (FFRS4 : ExecF.rng RNG4 (shadow_of (ac_fr F)) 256),
    forall (RSo4 : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG4 (ac_s1 F + o) 8),
    forall (RIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FKK : 6529024 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= 2147446784 ∨ 17594333495296 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= ATOP),
    forall (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB),
    forall (VE : V_A F = ac_fr F + 480),
    forall (CSZL : Z.of_nat (cells_size [CB A_FK_LOCSZ LBS]) = 448),
    forall (CSZS : Z.of_nat (cells_size A_A24_sh.ib24_shcells_open) = 56),
    forall (lj0 jst lj1 jc lj2 : list byte),
    forall (ZC5 : shz0 psegs m5 (ac_fr F + 400) 48),
    forall (RST5 : ExecF.rng RNG4 (ac_fr F + 256) 112),
    forall (w0 w1 w2 b1' b2' b3' b4' b5' b6' b7' w3 w4 w5 w6 : word),
    forall (m6 : mem),
    forall (SZ6 : stk_shz0 psegs m6 (ac_s1 F) 4096),
    forall (MI6 : mem_inv psegs m6),
    let W56 : list (Z * Z) := [(ac_fr F + 256, ac_fr F + 256 + 112); (ac_s1 F - 4096, ac_s1 F - 4096 + 4096); (shadow_of (ac_s1 F - 4096), shadow_of (ac_s1 F - 4096) + 512)] in
    forall (NB6 : Z.of_nat (nshz (ac_s1 F - 4096) 4096) = 512),
    forall (SSH : shadow_of (ac_s1 F - 4096) = (ac_s1 F - 4096) / 8 + SHB),
    forall (DJ56 : ∀ A n : Z, A + n <= ac_fr F + 256 ∨ ac_fr F + 256 + 112 <= A → A + n <= ac_s1 F - 4096 ∨ ac_s1 F - 4096 + 4096 <= A → A + n <= shadow_of (ac_s1 F - 4096) ∨ shadow_of (ac_s1 F - 4096) + 512 <= A → disjoint_from W56 A n),
    forall (WA56 : warmLA F W56 []),
    forall (BF5 : ∀ b : ablk3, In b (ac_lb F ++ LA4 ++ LBL4) → (ab3_addr b + ab3_size b <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= ab3_addr b) ∧ (6529024 <= ab3_addr b ∧ ab3_addr b + ab3_size b <= 2147446784 ∨ 17594333495296 <= ab3_addr b ∧ ab3_addr b + ab3_size b <= ATOP) ∧ 1 <= ab3_size b),
    forall (ST6F : stk psegs m6 (ac_lo F) (ac_sp F)),
    forall (SO6 : stdout_file m6 (psa_so s)),
    forall (SZ6F : stk_shz0 psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SCR6 : scratch_okA m6 d4 LA4),
    forall (V6 : VAT psegs m6 (V_A F) c4),
    forall (MC6 : MemInvAc LIB hp AI glob_shzA F RNG4 d4 s m6 c4),
    forall (R06 : rw_cells psegs m6 (ac_fr F + 32) [CB 224 lj0]),
    forall (R16 : rw_cells psegs m6 (ac_fr F + 368) [CB 32 lj1]),
    forall (C6c : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]),
    forall (R26 : rw_cells psegs m6 (ac_fr F + 448) [CB 32 lj2]),
    forall (SHO6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (ZST6 : shz0 psegs m6 (ac_fr F + 256) 112),
    forall (AF6 : aframeA F T X4 hv sn st h2 fsv m6),
    forall (LA6 LBL6 : list ablk3),
    forall (errv6 : word),
    forall (MO6 : MemInvAo LIB hp AI glob_shzA F RNG4 d4 s m6 c4 LA6 LBL6 errv6),
    forall (V6' : VAT psegs m6 (V_A F) c4),
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF6 : vm_wf d4),
    forall (CH6 : arena_chain psegs m6 (mv_arena c4) (d_arena d4) LA6),
    forall (SCR6' : scratch_okA m6 d4 LA6),
    forall (HP6 : AHEAPa (ac_L F) RNG4 (psa_m s) (LBa F LA6 LBL6) m6),
    forall (LR6 : LIB m6 d4 (pws c4) LA6 LBL6),
    forall (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 d4),
    forall (SO6' : stdout_file m6 (psa_so s)),
    forall (PAY6 : bytes_at psegs m6 (ac_pay F) (to_bytes (d_prog d4))),
    forall (CFG6 : bytes_at psegs m6 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB36 : ac_pay F + zlength (d_prog d4) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO_A [C4 errv6]),
    forall (SPC6 : astdout_ptr_cells m6),
    forall (MI6' : mem_inv psegs m6),
    forall (STK6 : stk psegs m6 (ac_lo F) (ac_sp F)),
    forall (AUX6 : rauxv_okA m6 (ac_ab F)),
    forall (RTC6 : RtCellsA.rt_cellsA m6),
    forall (SZ06 : stk_shz0 psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SW6 : stk_shw psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SHZV6 : shz0 psegs m6 (V_A F) A_V_SIZE),
    forall (GLOB6 : glob_shzA m6),
    forall (VHU6 : vhull_okA RNG4 m6 (V_A F)),
    forall (PEN6 : PenvA.penvA RNG4 m6),
    forall (FAR6 : rw_cells psegs m6 AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]),
    forall (T16 : zt_in_ok (d_t d4) = true),
    forall (T26 : zt_out_ok (d_t d4) = true),
    forall (T36 : zt_dict_ok (d_t d4) = true),
    forall (T46 : zt_win_ok (d_t d4) = true),
    forall (LA06 : list ablk3),
    forall (r1 r2 r3 r4 : aptrA),
    forall (D1 D2 D3 D4 : Z),
    forall (n1 n2 n3 : list byte),
    forall (ELA6 : LA6 = LA06 ++ [(r4, D4, 32784); (r3, D3, 32784); (r2, D2, 16400); (r1, D1, 8208)]),
    forall (SCO6 : rw_cells psegs m6 AddrA.d_sc_out [C8 (wz (D2 + 16))]),
    forall (SCD6 : rw_cells psegs m6 AddrA.d_sc_dict [C8 (wz (D3 + 16))]),
    forall (SCW6 : rw_cells psegs m6 AddrA.d_sc_win [C8 (wz (D4 + 16))]),
    forall (N16 : rw_cells psegs m6 (D1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) n1]),
    forall (N26 : rw_cells psegs m6 (D2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) n2]),
    forall (N36 : rw_cells psegs m6 (D3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) n3]),
    forall (INr4 : In (r4, D4, 32784) LA6),
    forall (R4K : 6529024 <= D4 ∧ D4 + 32784 <= 2147446784 ∨ 17594333495296 <= D4 ∧ D4 + 32784 <= ATOP),
    forall (R4T : D4 + 32784 <= ATOP),
    forall (C184 : rw_cells psegs m6 (ac_s1 F + 184) [C8 (wz AddrA.p_target_run__394)]),
    forall (C448' : rw_cells psegs m6 (ac_s1 F + 448) [C8 (wz AddrA.p_target_run__52c)]),
    forall (CST6 : rw_cells psegs m6 (ac_fr F + 256) [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (m7 : mem),
    forall (MU67 : munch [(ac_fr F + 256 + 64, ac_fr F + 256 + 80)] m6 m7),
    forall (WM67 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (CST7 : rw_cells psegs m7 (ac_fr F + 256) [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (MO7 : MemInvAo LIB hp AI glob_shzA F RNG4 d4 s m7 c4 LA6 LBL6 errv6),
    forall (PR67 : presFA AI F (winArmA F) m6 m7),
    forall (SCI7 : rw_cells psegs m7 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (INr1 : In (r1, D1, 8208) LA6),
    forall (R1K : ABase.ablk D1 (D1 + 8208)),
    forall (R1T : D1 + 8208 <= ATOP),
    forall (ED1 : D1 = A1),
    forall (DFA1 : A1 + 8208 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= A1),
    forall (LINB : Z.of_nat (length (to_bytes inb)) <= 8192),
    forall (INBB7 : bytes_at psegs m7 (A1 + 16) (to_bytes inb)),
    forall (WVA : ∀ a : Z, winVA F a → winArmA F a),
    forall (PRm7 : presFA AI F (winArmA F) m m7),
    forall (V7 : VAT psegs m7 (V_A F) c4),
    forall (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF7 : vm_wf d4),
    forall (CH7 : arena_chain psegs m7 (mv_arena c4) (d_arena d4) LA6),
    forall (SCR7 : scratch_okA m7 d4 LA6),
    forall (HP7 : AHEAPa (ac_L F) RNG4 (psa_m s) (LBa F LA6 LBL6) m7),
    forall (LR7 : LIB m7 d4 (pws c4) LA6 LBL6),
    forall (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 d4),
    forall (SO7 : stdout_file m7 (psa_so s)),
    forall (PAY7 : bytes_at psegs m7 (ac_pay F) (to_bytes (d_prog d4))),
    forall (CFG7 : bytes_at psegs m7 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog d4) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR7 : rw_cells psegs m7 RERRNO_A [C4 errv6]),
    forall (SPC7 : astdout_ptr_cells m7),
    forall (MI7' : mem_inv psegs m7),
    forall (STK7 : stk psegs m7 (ac_lo F) (ac_sp F)),
    forall (AUX7 : rauxv_okA m7 (ac_ab F)),
    forall (RTC7 : RtCellsA.rt_cellsA m7),
    forall (SZ07 : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SW7 : stk_shw psegs m7 (ac_sp F) ARM_STACK_A),
    forall (SHZV7 : shz0 psegs m7 (V_A F) A_V_SIZE),
    forall (GLOB7 : glob_shzA m7),
    forall (VHU7 : vhull_okA RNG4 m7 (V_A F)),
    forall (PEN7 : PenvA.penvA RNG4 m7),
    forall (HA7 : Z → option Z),
    forall (LX7 : LIBX m7 d4 (pws c4) LA6 LBL6 HA7),
    forall (LRL7 : lbl_relA (d_blocks d4) LBL6),
    forall (VB7 : bytes_at psegs m7 A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]),
    forall (VS7 : ∃ vk : Z, u8ro psegs m7 (shadow_of A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk] ∧ addr_ok A_i2wStmt.A_ZLIB_VERSION_A vk ∧ 0 <= vk < 256),
    forall (STL7 : stk psegs m7 (ac_lo F) (ac_s1 F)),
    forall (STH7 : stk psegs m7 (ac_s1 F) (ac_sp F)),
    forall (SZWI : stk_shz0 psegs m7 (ac_s1 F) A_ibiwStmt.IBIW_STACK_A),
    forall (ZST7 : shz0 psegs m7 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (BR1 : 0 <= u8_val c P < 256),
    forall (EWB : 8 + Z.of_N (Z.to_N b1 mod 8) = 8 + u8_val c P mod 8),
    forall (EWBm : Z.land (u8_val c P) 7 + 8 = 8 + u8_val c P mod 8),
    forall (WBM : 0 <= u8_val c P mod 8 < 8),
    forall (EN01 : d_alloc_n d1 = d_alloc_n d),
    forall (EN13 : d_alloc_n d3 = d_alloc_n d1),
    forall (EN34 : d_alloc_n d4 = d_alloc_n d3),
    forall (ist : inflate_state),
    forall (zr : zstrm),
    forall (rcv : Z),
    forall (d5 : DS),
    forall (sB5 : PStateA),
    forall (RNG5 : footprint),
    forall (FPLE5 : ITreeAU2.fp_le RNG4 RNG5),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR5 : bvmap 5 word),
    forall (fc5 : bv 32),
    forall (m8 : mem),
    forall (nbI : list (N * (aptrA * Z))),
    forall (NLI : list ablk3),
    forall (FRM5 : frm0 fc5),
    forall (ED5 : d5 = sd_alloc_n (sd_blocks d4 (nbI ++ d_blocks d4)) (d_alloc_n d5)),
    forall (AN5 : d_alloc_n d4 <= d_alloc_n d5 <= d_alloc_n d4 + 1),
    forall (IDS5 : ∀ b : N, In b (map fst nbI) → d_alloc_n d4 <= Z.of_N b < d_alloc_n d5),
    forall (NDnb : List.NoDup (map fst nbI)),
    forall (LRn : lbl_relA nbI NLI),
    forall (HP8 : AHEAPa (ac_L F) RNG5 (psa_m sB5) (map to_ablock ((ac_lb F ++ LA6) ++ NLI ++ LBL6) ++ ac_fk F) m8),
    forall (SO8 : psa_so sB5 = psa_so s),
    forall (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 d5),
    forall (MI8 : mem_inv psegs m8),
    forall (RT8 : RtCellsA.rt_cellsA m8),
    forall (ST8 : stk psegs m8 (ac_lo F) (ac_s1 F)),
    forall (SZ8 : stk_shz0 psegs m8 (ac_s1 F) A_ibiwStmt.IBIW_STACK_A),
    forall (ZP8 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a → ¬ A_ibiwStmt.ibiwX (ac_fr F + 256) a → m8 (wa a) = m7 (wa a) ∧ (wview psegs m7 (wa a) ≠ None → wview psegs m8 (wa a) ≠ None)),
    forall (ZST8 : shz0 psegs m8 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA),
    forall (RCR : - 2 ^ 31 <= rcv < 2 ^ 31),
    forall (OS : rcv = Z_OK ∧ Permutation (map fst nbI) (inf_blksA ist) ∧ 0 < is_wsize ist <= ZiBackStmtA.WIN_A ∧ is_wnext ist = 0 ∧ is_sane ist = 1 ∧ ∃ (S : Z) (j1 j2 : list byte), ZiBackStmtA.brep_infA m8 (bmapA (nbI ++ d_blocks d4) (NLI ++ LBL6)) S (D4 + 16) ist ∧ rw_cells psegs m8 (ac_fr F + 256) (ZiBackStmtA.zstrm_back_cellsA j1 S j2) ∧ (S + ZiBackStmtA.ISTATE_SIZE_A <= ac_fr F + 256 ∨ ac_fr F + 256 + ZiBackStmtA.ZSTRM_SIZE_BA <= S)),
    forall (DJ67 : ∀ A0 n0 : Z, A0 + n0 <= ac_fr F + 256 + 64 ∨ ac_fr F + 256 + 80 <= A0 → disjoint_from [(ac_fr F + 256 + 64, ac_fr F + 256 + 80)] A0 n0),
    forall (K78 : ∀ a : Z, 0 <= a < 2 ^ 64 → AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a → ¬ ac_fr F + 256 <= a < ac_fr F + 368 → ¬ A_hookStmt.hook_XA a → m8 (wa a) = m7 (wa a)),
    forall (INFKB : In (FKB24 cfk F) (LBa F LA6 LBL6)),
    forall (KF78 : ∀ a : Z, ac_fr F <= a < ac_fr F + 480 → ¬ ac_fr F + 256 <= a < ac_fr F + 368 → m8 (wa a) = m7 (wa a)),
    forall (KS78 : ∀ a : Z, shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 → m8 (wa a) = m7 (wa a)),
    forall (KFR78 : ∀ a : Z, ac_s1 F <= a < ac_s1 F + 704 → m8 (wa a) = m7 (wa a)),
    forall (AF7 : aframeA F T X4 hv sn st h2 fsv m7),
    forall (AF8 : aframeA F T X4 hv sn st h2 fsv m8),
    forall (SHO8 : rw_cells psegs m8 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (RL8 : ∀ (A0 : Z) (n0 : nat) (j : list byte), ac_fr F + 32 <= A0 → A0 + Z.of_nat n0 <= ac_fr F + 480 → A0 + Z.of_nat n0 <= ac_fr F + 256 ∨ ac_fr F + 368 <= A0 → rw_cells psegs m6 A0 [CB n0 j] → rw_cells psegs m8 A0 [CB n0 j]),
    forall (R08 : rw_cells psegs m8 (ac_fr F + 32) [CB 224 lj0]),
    forall (R18 : rw_cells psegs m8 (ac_fr F + 368) [CB 32 lj1]),
    forall (C8c : rw_cells psegs m8 (ac_fr F + 400) [CB 48 jc]),
    forall (R28 : rw_cells psegs m8 (ac_fr F + 448) [CB 32 lj2]),
    forall (SCI8 : rw_cells psegs m8 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    ImplA.implMDA RNG5 ((if negb (rcv =? Z_OK) then znote psa_so set_so_psa (DslBytes.s "inf_back init wb=" ++ sdecZ (8 + u8_val c P mod 8) ++ DslBytes.s " rc=" ++ sdecZ rcv ++ nl);;; ret DSL_LIBERR else t7 <- tget;; tput (zt_set_win t7 (InfBack.ibr_win (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)))));;; ' (_, rce) <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)))) zr);; znote psa_so set_so_psa (DslBytes.s "inf_back wb=" ++ sdecZ (8 + u8_val c P mod 8) ++ DslBytes.s " in=" ++ udecZ (Z.of_nat (length inb)) ++ DslBytes.s " pre=" ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s " rc=" ++ sdecZ (InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)))) ++ DslBytes.s " end=" ++ sdecZ rce ++ nl);;; znote psa_so set_so_psa (DslBytes.s "  outn=" ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb))))) ++ DslBytes.s " calls=" ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb))))) ++ DslBytes.s " stopped=" ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb))))) ++ DslBytes.s " h=" ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb))))) ++ nl);;; ret (if InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) false inb (true, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win t7) true [] (false, inb) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length inb))) =? Z_STREAM_END then DSL_OK else DSL_LIBERR)) d5) sB5 (λ (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 24 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms') (MS (mkR (wz A_A24_walk.A24_RET_INIT) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) t0' t1' t2' s0 (wz (ac_s1 F)) (wz rcv) a1' a2' a3' a4' a5' a6' a7' (wz (8 + u8_val c P mod 8)) (wz (Z.of_N 24)) (wz (u8_val c1 P)) (wz (ac_fr F + 256)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (zlength inb)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) t3' t4' t5' t6') FR5 (ret_pc (wz A_A24_walk.A24_RET_INIT)) fc5 None m8 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV X4 LBS DI ROOM PLP BOK BLE BSK NB0 RV14 FRM LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG pb Ab nb EBUF IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1a S1b S1c S1d FBL VLO38 ESPn b1 d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL KFV c3 REL3 WF3 K3 MF3 DI3 m1 MI1 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB BK BS BT INBL RPG VF0 VLO VS1 S10 S1H m2 y10 y12 y13 AL AH PD1 PLP1 LA2 LBL2 errv2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCO SCD SCW J1 J2 J3 IN1 B1K B1T RSo RIMG AFSZ AFLO2 NB1 m3 y12' LA3 LBL3 errv3 T13 T23 T33 T43 LA03 q1 q2 q3 q4 B1 B2 B3 B4 k1 k2 k3 ELA3 SCO3 SCD3 SCW3 K13 K23 K33 INq1 INq4 Q1K Q1T Q4K Q4T AFLO3 m4 SCB LA4 LBL4 errv4 PLP3 inb d4 RNG4 FPLE4 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR4 fc4 m5 c4 FRM4 EH4 EA4 K34 MF4 DI4 INB4 INBR INBB FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE CSZL CSZS lj0 jst lj1 jc lj2 ZC5 RST5 w0 w1 w2 b1' b2' b3' b4' b5' b6' b7' w3 w4 w5 w6 m6 SZ6 MI6 W56 NB6 SSH DJ56 WA56 BF5 ST6F SO6 SZ6F SCR6 V6 MC6 R06 R16 C6c R26 SHO6 ZST6 AF6 LA6 LBL6 errv6 MO6 V6' REL6 WF6 CH6 SCR6' HP6 LR6 AEF6 SO6' PAY6 CFG6 IB16 IB26 IB36 ERR6 SPC6 MI6' STK6 AUX6 RTC6 SZ06 SW6 SHZV6 GLOB6 VHU6 PEN6 FAR6 T16 T26 T36 T46 LA06 r1 r2 r3 r4 D1 D2 D3 D4 n1 n2 n3 ELA6 SCO6 SCD6 SCW6 N16 N26 N36 INr4 R4K R4T C184 C448' CST6 m7 MU67 WM67 MI7 CST7 MO7 PR67 SCI7 INr1 R1K R1T ED1 DFA1 LINB INBB7 WVA PRm7 V7 REL7 WF7 CH7 SCR7 HP7 LR7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 SPC7 MI7' STK7 AUX7 RTC7 SZ07 SW7 SHZV7 GLOB7 VHU7 PEN7 HA7 LX7 LRL7 VB7 VS7 STL7 STH7 SZWI ZST7 BR1 EWB EWBm WBM EN01 EN13 EN34 ist zr rcv d5 sB5 RNG5 FPLE5 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR5 fc5 m8 nbI NLI FRM5 ED5 AN5 IDS5 NDnb LRn HP8 SO8 AEF8 MI8 RT8 ST8 SZ8 ZP8 ZST8 RCR OS DJ67 K78 INFKB KF78 KS78 KFR78 AF7 AF8 SHO8 RL8 R08 R18 C8c R28 SCI8.
    (* ======== os = Some ist: rc = Z_OK; c's set-up, inflateBack, inflateBackEnd, the two notes ======== *)
    destruct OS as (RZ & PERMnb & WS8 & WN8 & SN8 & Sst & jz1 & jz2 & BR8 & ZS8 & SAP8).
    rewrite RZ, Z.eqb_refl. cbn [negb]. cbv beta iota.
    rewrite <- app_assoc in HP8. fold (LBa F LA6 (NLI ++ LBL6)) in HP8.
    (* ---- t7 <- tget ; tput (zt_set_win t7 (ibr_win res)) ---- *)
    apply (A_hsiteA.implMDA_run_bind RNG5 _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|]. cbn [fst snd].
    match goal with |- context [tput (zt_set_win _ (InfBack.ibr_win ?r))] => set (res := r) in * end.
    apply (A_hsiteA.implMDA_run_bind RNG5 _ (fun d0 => (tt, sd_t d0 (zt_set_win (d_t d5) (InfBack.ibr_win res)))));
      [intros s0'; reflexivity|].
    cbn [fst snd].
    (* ==== a24A_s6, rc = 0: s4 = the flag's low bit ; __asan_memset(c + 8, 0, 32) ==== *)
    assert (FP5 : fpA F RNG5) by (eapply ArmFrameA.fpA_mono; [exact FPLE5| exact FP4]).
    pose proof FP5 as (FSTK5 & FSTKS5 & FIMG5 & FIMGS5 & FAKR5 & FV5 & FVS5 & FFR5 & FFRS5).
    destruct (A38_kitA.frame_rngs38A F RNG5 AOK ESP FP5) as (RSo5 & RIMG5).
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv m8 4 ltac:(lia) AF8) as C32.
    cbn [nth AFrameWA.aflo_wordsS] in C32. change (8 * Z.of_nat 4) with 32 in C32.
    pose proof (u8_val_range c1 P) as BR2.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A24_walk.a24A_s6 FR5 fc5 (ac_s1 F) (V_A F) _ RNG5 m8 Z_OK (u8_val c1 P) (wz (8 + u8_val c P mod 8))
              (wz (ac_fr F + 408)));
      [ (unfold Z_OK; clear; lia) | exact BR2 | exact S1d | exact S1b
      | (exact C32)
      | exact (RSo5 32 ltac:(lia) ltac:(lia))
      | intros HRC; exfalso; apply HRC; reflexivity | intros _ ].
    (* ---- memset(c + 8, 0, 32)'s premises at m8 ---- *)
    destruct (shz_open24 m8 (ac_fr F) SHO8 ltac:(lia) FR32) as (_ & ZC8).
    assert (MAPC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m8 (ac_fr F + 408) 32).
    { intros x Hx. refine (A_armexitA.cells_someA m8 _ _ C8c _ x _); [lia| cbn [cells_size csize]; lia]. }
    assert (SHZC : shz psegs m8 (ac_fr F + 408) 32).
    { apply shz0_shz; [lia| lia|].
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact ZC8];
        clear - FBL AH; lia. }
    assert (AWC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m8 (ac_fr F + 408) 32).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
      split; [unfold amem_rng, HIGHMEM_LO, SHB; (clear - FKK VSZK; lia)|].
      split; [lia|]. exists (64 * ((ac_fr F + 408) / 64)), (64 * ((ac_fr F + 440 + 63) / 64)).
      split; [rewrite Z.mul_comm, Z_mod_mult; reflexivity|]. split; [rewrite Z.mul_comm, Z_mod_mult; reflexivity|].
      split; [clear - FR32 FBL; Z.div_mod_to_equations; lia|]. split; [clear - FR32 FBL; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold shw.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_s0kit.wr_at_subS;
        [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_wr_at psegs m8 _ _ 56 SHO8 ltac:(rewrite CSZS; lia))| |].
      - (rewrite !shadow_of_div; clear - FR32 FBL; Z.div_mod_to_equations; lia).
      - (unfold nshz; rewrite !Z.shiftr_div_pow2 by (clear - FR32 FBL; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8;
         rewrite Z2Nat.id by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
         rewrite !shadow_of_div; clear - FR32 FBL; Z.div_mod_to_equations; lia). }
    assert (SZW8 : shz0 psegs m8 (ac_s1 F - 4096) 4096).
    { unfold stk_shz0 in SZ8. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs);
        [| | | | | exact SZ8]; unfold A_ibiwStmt.IBIW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; clear - S1a S1b S1c S1d AL; lia. }
    assert (MAPS8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m8 (ac_s1 F - 4096) 4096).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.stk_mapped m8 (ac_lo F) (ac_s1 F) _ _ ST8);
        clear - S1a S1c AL; lia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR5 fc5 _ (ac_fr F + 408) 0 32);
        rewrite ?unsigned_lit by (clear - S1a S1b S1c S1d AL; lia);
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, stk_shz0.
      all: first [ assumption | reflexivity | (f_equal; clear; lia) | (intros _; split; assumption) | (intros _; assumption)
                 | (unfold HIGHMEM_LO; clear - S1a S1c AL; lia)
                 | (left; clear - S1a S1c FBL AL; lia)
                 | (clear - FBL AH S1a S1b S1c S1d AL; lia)
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK5| |];
                    unfold ARM_STACK_A in *; clear - S1a S1b S1c TOP ESPn; lia)
                 | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR5| clear; lia| clear; lia])
                 | (intros _; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng;
                    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS5| |];
                    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF;
                    rewrite shadow_of_div; rewrite !Z.shiftr_div_pow2 by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
                    change (2 ^ 3) with 8; unfold SHB; clear - FR32 FBL; Z.div_mod_to_equations; lia) ]. }
    intros msC POSTC.
    destruct POSTC as (wc0 & wc1 & wc2 & bc1 & bc2 & bc3 & bc4 & bc5 & bc6 & bc7 & wc3 & wc4 & wc5 & wc6 & mC & EMSC & FLC & AGC
                       & SZC & GRC & MIC).
    subst msC.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZC, MIC.
    rewrite unsigned_lit in AGC, SZC by (clear - S1a S1b S1c S1d AL; lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in AGC, SZC.
    (* ---- memset's write set, and what a24A_s7 reads at mC ---- *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.agree_out_munch _ _ _ AGC) as MUC.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.fr_ivs stk_out] in MUC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GRC) as WMC.
    rewrite NB6 in MUC.
    match type of MUC with munch ?W _ _ => set (WC := W) in MUC end.
    assert (DJC : forall A0 n0, (A0 + n0 <= ac_fr F + 408 \/ ac_fr F + 408 + 32 <= A0) ->
                    (A0 + n0 <= ac_s1 F - 4096 \/ ac_s1 F - 4096 + 4096 <= A0) ->
                    (A0 + n0 <= shadow_of (ac_s1 F - 4096) \/ shadow_of (ac_s1 F - 4096) + 512 <= A0) ->
                    disjoint_from WC A0 n0).
    { intros A0 n0 H1 H2 H3. subst WC. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    (* c (FB + 400, 48 bytes): its first 8 and last 8 bytes kept, the 32 between zeroed *)
    pose proof (rw_cells_split_CB psegs m8 (ac_fr F + 400) [] 48 jc [] [8%nat; 32%nat; 8%nat] C8c eq_refl) as CS3.
    cbn [app mk_CB_cells] in CS3.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m8 _ [_] _)) in CS3.
    destruct CS3 as [CA0 CS3].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m8 _ [_] _)) in CS3.
    destruct CS3 as [CA8 CA40].
    match type of CA8 with rw_cells _ _ ?a _ => replace a with (ac_fr F + 408) in CA8 by (cbn; lia) end.
    match type of CA40 with rw_cells _ _ ?a _ => replace a with (ac_fr F + 440) in CA40 by (cbn; lia) end.
    assert (CA0C : rw_cells psegs mC (ac_fr F + 400) [CB 8 (firstn 8 jc)]).
    { eapply rw_cells_transport; [exact CA0| exact MUC| exact WMC|]. change (Z.of_nat (cells_size [CB 8 (firstn 8 jc)])) with 8.
      (apply DJC; [clear; lia| clear - FBL S1a S1c AL; lia| rewrite SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH;
                   Z.div_mod_to_equations; lia]). }
    match type of CA40 with rw_cells _ _ _ [CB 8 ?j] => set (jc40 := j) in CA40 end.
    assert (CA40C : rw_cells psegs mC (ac_fr F + 440) [CB 8 jc40]).
    { eapply rw_cells_transport; [exact CA40| exact MUC| exact WMC|]. change (Z.of_nat (cells_size [CB 8 jc40])) with 8.
      (apply DJC; [clear; lia| clear - FBL S1a S1c AL; lia| rewrite SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH;
                   Z.div_mod_to_equations; lia]). }
    assert (CZC : rw_cells psegs mC (ac_fr F + 408) [CB 32 (repeat (Z_to_bv 8 0) 32)]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.filled_cells mC (ac_fr F + 408) 32 FLC);
        [ eapply wr_at_transport;
            [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_wr_at psegs m8 _ _ 32 CA8 ltac:(cbn; lia))
            | exact WMC]
        | first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK FR32; lia) | lia ] | first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK FR32; lia) | lia ]
        | first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK FR32; lia) | lia ] ]. }
    assert (CCC : rw_cells psegs mC (ac_fr F + 400)
                    [CB 8 (firstn 8 jc); CB 32 (repeat (Z_to_bv 8 0) 32); CB 8 jc40]).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mC _ [_] _)).
      split; [exact CA0C|]. replace (ac_fr F + 400 + Z.of_nat (cells_size [CB 8 (firstn 8 jc)])) with (ac_fr F + 408) by (cbn; lia).
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs mC _ [_] _)).
      split; [exact CZC|].
      replace (ac_fr F + 408 + Z.of_nat (cells_size [CB 32 (repeat (Z_to_bv 8 0) 32)])) with (ac_fr F + 440) by (cbn; lia).
      exact CA40C. }
    pose proof (rw_cells_split_CB psegs mC (ac_fr F + 400) [CB 8 (firstn 8 jc)] 32 (repeat (Z_to_bv 8 0) 32) [CB 8 jc40]
                  [4%nat; 4%nat; 24%nat] CCC eq_refl) as CC5.
    cbn [app mk_CB_cells] in CC5.
    apply (A_isyncKitA.cb8_c8_inI mC (ac_fr F + 400) [] _ _) in CC5. cbn [app] in CC5.
    apply (cb4_c4_in24 mC (ac_fr F + 400) [_] _ _) in CC5. cbn [app] in CC5.
    apply (cb4_c4_in24 mC (ac_fr F + 400) [_; _] _ _) in CC5. cbn [app] in CC5.
    apply (A_isyncKitA.cb8_c8_inI mC (ac_fr F + 400) [_; _; _; _] [] _) in CC5. cbn [app] in CC5.
    (* st (FB + 256): the z_stream as inflateBackInit_ left it; next_in and avail_in as two words *)
    assert (ZSC : rw_cells psegs mC (ac_fr F + 256) (ZiBackStmtA.zstrm_back_cellsA jz1 Sst jz2)).
    { eapply rw_cells_transport; [exact ZS8| exact MUC| exact WMC|].
      change (Z.of_nat (cells_size (ZiBackStmtA.zstrm_back_cellsA jz1 Sst jz2))) with 112.
      (apply DJC; [clear; lia| clear - FBL S1a S1c AL; lia| rewrite SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH;
                   Z.div_mod_to_equations; lia]). }
    unfold ZiBackStmtA.zstrm_back_cellsA in ZSC.
    pose proof (rw_cells_split_CB psegs mC (ac_fr F + 256) [] 56 jz1 _ [8%nat; 4%nat; 44%nat] ZSC eq_refl) as ST3.
    cbn [app mk_CB_cells] in ST3.
    apply (A_isyncKitA.cb8_c8_inI mC (ac_fr F + 256) [] _ _) in ST3. cbn [app] in ST3.
    apply (cb4_c4_in24 mC (ac_fr F + 256) [_] _ _) in ST3. cbn [app] in ST3.
    pose proof (rw_cells_merge psegs mC (ac_fr F + 256) [_; _] _ [] ltac:(rewrite app_nil_r; exact ST3)) as STM.
    cbn [app] in STM.
    (* sc_in's cell and the frame at mC *)
    assert (SCIC : rw_cells psegs mC AddrA.d_sc_in [C8 (wz (A1 + 16))]).
    { eapply rw_cells_transport; [exact SCI8| exact MUC| exact WMC|].
      change (Z.of_nat (cells_size [C8 (wz (A1 + 16))])) with 8.
      apply DJC; [clear - FBL; lia| clear - FBL S1a S1c AL; lia| rewrite SSH; unfold SHB; clear - S1a S1c AL; Z.div_mod_to_equations; lia]. }
    assert (AFC : aframeA F T X4 hv sn st h2 fsv mC).
    { apply (AFrameWA.aframe_keepA F T X4 hv sn st h2 fsv WC m8 mC FSV AF8 MUC WMC).
      apply DJC; [right; clear - FBL S1a S1c AL; lia| right; clear; lia|
                  right; rewrite SSH; unfold SHB; clear - S1a S1b S1c S1d AL AH; Z.div_mod_to_equations; lia]. }
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv mC 61 ltac:(lia) AFC) as W488.
    cbn [nth AFrameWA.aflo_wordsS] in W488. change (8 * Z.of_nat 61) with 488 in W488.
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv mC 8 ltac:(lia) AFC) as W64.
    cbn [nth AFrameWA.aflo_wordsS] in W64. change (8 * Z.of_nat 8) with 64 in W64.
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv mC 10 ltac:(lia) AFC) as W80.
    cbn [nth AFrameWA.aflo_wordsS] in W80. change (8 * Z.of_nat 10) with 80 in W80.
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv mC 67 ltac:(lia) AFC) as W536.
    cbn [nth AFrameWA.aflo_wordsS] in W536. change (8 * Z.of_nat 67) with 536 in W536.
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv mC 31 ltac:(lia) AFC) as W248.
    cbn [nth AFrameWA.aflo_wordsS] in W248. change (8 * Z.of_nat 31) with 248 in W248.
    pose proof (ASegKitA.c8_cb8S psegs mC _ _ W248) as W248b.
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv mC 22 ltac:(lia) AFC) as W176.
    cbn [nth AFrameWA.aflo_wordsS] in W176. change (8 * Z.of_nat 22) with 176 in W176.
    pose proof (ASegKitA.c8_cb8S psegs mC _ _ W176) as W176b.
    (* ==== a24A_s7: c's fields, st's next_in / avail_in by the flag, 248(s1) := the flag, 176(s1) := n (r2); inflateBack's entry ==== *)
    eapply (A_A24_walk.a24A_s7 FR5 fc5 (ac_s1 F) (V_A F) _ RNG5 mC (ac_fr F + 400) (ac_fr F + 256) (A1 + 16)
              (Z.land (u8_val c1 P) 1));
      [ exact MIC
      | (clear - B1K B1T AH; lia)
      | (pose proof (Z.land_ones (u8_val c1 P) 1 ltac:(lia)) as LO; change (Z.ones 1) with 1 in LO; rewrite LO;
         pose proof (Z.mod_pos_bound (u8_val c1 P) (2 ^ 1) ltac:(lia)) as LB; clear - LB; lia)
      | clear - FBL; lia | clear - FBL AH; lia | clear - FBL; lia | clear - FBL AH; lia
      | clear - S1a S1c AL; lia | exact S1b
      | left; clear - FBL S1a S1c; lia | left; clear - FBL S1a S1c; lia | right; clear; lia
      | (exact W488)
      | exact SCIC
      | (exact W64)
      | (exact W80)
      | (exact W536)
      | (exact W248b)
      | (exact W176b)
      | (exact CC5)
      | (exact STM)
      | exact RIMG5
      | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR5| clear; lia| clear; lia])
      | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR5| clear; lia| clear; lia])
      | exact (RSo5 488 ltac:(lia) ltac:(lia)) | exact (RSo5 64 ltac:(lia) ltac:(lia))
      | exact (RSo5 80 ltac:(lia) ltac:(lia)) | exact (RSo5 536 ltac:(lia) ltac:(lia))
      | exact (RSo5 248 ltac:(lia) ltac:(lia)) | exact (RSo5 176 ltac:(lia) ltac:(lia))
      | ].
    intros mD MUD WMD MID CCD STD FLD N176D.
    (* ---- the prefeed flag as the model's kf; the model's inflateBack in inflateBack_stmtA's one form ---- *)
    assert (EKF : Z.land (u8_val c1 P) 1 = Z.b2z kf).
    { rewrite KFV. symmetry. apply ASegKitA.flag_val_nb0S. exact NB1. }
    rewrite EKF in CCD, STD, FLD.
    assert (RES : res = InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist (zt_win (d_t d5)) (negb kf)
                          (if kf then inb else []) (kf, inb)
                          {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0;
                             ZArmsGen.ibo_h := fnv_basis |}
                          (ZiBackStmtA.ib_in_nA (if kf then inb else []) (kf, inb))).
    { subst res. unfold ZiBackStmtA.ib_in_nA. destruct kf; cbn [negb fst snd]; [rewrite Z.add_0_r| ]; reflexivity. }
    assert (EQ5s : d_t d5 = d_t d4 /\ d_h d5 = d_h d4 /\ d_arena d5 = d_arena d4) by (rewrite ED5; repeat split; reflexivity).
    destruct EQ5s as (Et5 & Eh5 & Ea5).
    (* ---- the library's footprint at m8 (libkeepL24: st and the counters are outside it); the window there ---- *)
    assert (KP8 : keepsA m7 m8 (A_hputLS.lib_fpA ZtRepA.tfpA d4 (pws c4) LA6 LBL6 HA7)).
    { eapply (libkeepL24 F LA6 LBL6 (ac_s1 F) m7 m8 (A_ibiwStmt.ibiwX (ac_fr F + 256)) d4 (pws c4) HA7
                (ac_L F) RNG4 (psa_m s) (ac_L F) RNG5 (psa_m sB5) _ cfk HP7 INFK ZP8);
        [ intros a [Hs|Hh]; [right; unfold LibRepA.fp_strmA in Hs; first [ (clear - Hs S1a S1b S1c S1d AL AH FBL FKK VSZK; lia) | lia ]| left; exact Hh]
        | exact HP8
        | exact (lba_incl24 F LA6 LBL6 NLI)
        | exact LX7 ]. }
    assert (LX8 : LIBX m8 d4 (pws c4) LA6 LBL6 HA7).
    { eapply (A_pendCloseA.librepAx_keepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
      all: first [ exact (proj1 LibRepFullA.rep_lawsA_full) | exact (proj1 (proj2 LibRepFullA.rep_lawsA_full))
                 | exact (proj1 (proj2 (proj2 (proj2 (proj2 LibRepFullA.rep_lawsA_full)))))
                 | exact LX7 | exact KP8 | idtac ]. }
    pose proof LX8 as (_ & (TR8 & _) & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZtWinPfA.trepA_win_get_ok m8 (d_t d4) LA6 HA7 LA06 r4 D4
                  (r3, D3, 32784) (r2, D2, 16400) (r1, D1, 8208) TR8 ELA6) as WIN8.
    (* ---- the heap at mC and mD (AI_frame: memset's and a24A_s7's writes are client ranges) ---- *)
    assert (INFK8 : In (FKB24 cfk F) (LBa F LA6 (NLI ++ LBL6))) by (apply In_LBa_fk; exact INFK).
    assert (HPC : AHEAPa (ac_L F) RNG5 (psa_m sB5) (LBa F LA6 (NLI ++ LBL6)) mC).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m8 mC WC HP8 MUC WMC).
      subst WC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; cbn [fst snd].
      - right; left. exists (FKB24 cfk F). split; [exact INFK8| cbn; clear - VSZK; lia].
      - left; left. clear - S1a S1b S1c AL. lia.
      - right; right; left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF. rewrite SSH. unfold SHB.
        clear - S1a S1b S1c AL A32 ESPn. Z.div_mod_to_equations. lia. }
    assert (HPD : AHEAPa (ac_L F) RNG5 (psa_m sB5) (LBa F LA6 (NLI ++ LBL6)) mD).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ mC mD _ HPC MUD WMD).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_app_range.
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]]];
        cbn [fst snd].
      - right; left. exists (FKB24 cfk F). split; [exact INFK8| cbn; clear - VSZK; lia].
      - right; left. exists (FKB24 cfk F). split; [exact INFK8| cbn; clear - VSZK; lia].
      - left; left. clear - S1a S1b S1c AL. lia.
      - left; left. clear - S1a S1b S1c AL. lia.
      - right; left. exists (FKB24 cfk F). split; [exact INFK8| cbn; clear - VSZK; lia]. }
    (* ---- the window (sc_win's payload, D4 + 16) at mD ---- *)
    assert (INr48 : In (to_ablock (r4, D4, 32784)) (LBa F LA6 (NLI ++ LBL6)))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INr4).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP8 INr48 INFK8
                  ltac:(discriminate)) as DFD4.
    cbn in DFD4.
    assert (WIND : rw_cells psegs mD (D4 + 16)
                     [CB (Z.to_nat ZiBackStmtA.WIN_A) (to_bytes (arr_slice (zt_win (d_t d4)) 0 ZiBackStmtA.WIN_A))]).
    { assert (CSW : forall bs, Z.of_nat (cells_size [CB (Z.to_nat ZiBackStmtA.WIN_A) bs]) = 32768) by (intros bs; reflexivity).
      eapply rw_cells_transport; [| exact MUD| exact WMD| rewrite CSW; cbn [disjoint_from];
                                     (clear - DFD4 VSZK FBL S1a S1c AL R4T; repeat split; try exact I; lia)].
      eapply rw_cells_transport; [exact WIN8| exact MUC| exact WMC|]. rewrite CSW.
      (apply DJC; [clear - DFD4 VSZK; lia| clear - R4T S1a S1c AL; lia|
                   rewrite SSH; unfold SHB; clear - R4K R4T S1a S1b S1c AL AH; Z.div_mod_to_equations; lia]). }
    (* ---- the staged input at mD ---- *)
    assert (INBBD : bytes_at psegs mD (A1 + 16) (to_bytes inb)).
    { assert (INBB8 : bytes_at psegs m8 (A1 + 16) (to_bytes inb)).
      { eapply LibRepAP.bytes_at_agreeL; [exact INBB7|]. intros x Hx. apply K78.
        - clear - Hx LINB B1K B1T AH; lia.
        - right; right; left. exists (to_ablock (r1, D1, 8208)). split.
          + apply In_LBa_l. apply in_or_app; right; apply in_or_app; left; exact INr1.
          + cbn. rewrite ED1. clear - Hx LINB; lia.
        - clear - Hx LINB DFA1 VSZK; lia.
        - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K.
          clear - Hx B1K; lia. }
      assert (INBBC : bytes_at psegs mC (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact INBB8| exact MUC|].
        (apply DJC; [clear - DFA1 VSZK LINB; lia| clear - LINB B1T S1a S1c AL; lia|
                     rewrite SSH; unfold SHB;
                     unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K;
                     clear - LINB B1K B1T S1a S1b S1c AL AH; Z.div_mod_to_equations; lia]). }
      eapply bytes_at_transport; [exact INBBC| exact MUD|]. cbn [disjoint_from].
      (clear - DFA1 VSZK LINB B1T S1a S1c AL; repeat split; try exact I; lia). }
    (* ---- the state (inflateBackInit_'s grant at Sst): its block, its cells and shadow at mD ---- *)
    pose proof BR8 as (GRS & WBN & (bj0 & bj1 & bjp & bj3 & bj3' & bj4 & BSC8) & ALEN1 & ALEN2 & ALEN3 & BSZ8 & BAM & BIM
                       & B16).
    pose proof GRS as (blkS & EBS & ESS & ESZ).
    pose proof (LibRepAP.bmapA_In _ _ _ _ EBS) as INSb.
    assert (INS8 : In (to_ablock blkS) (LBa F LA6 (NLI ++ LBL6)))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact INSb).
    pose proof (blkA_range AI _ _ _ F LA6 (NLI ++ LBL6) m8 blkS HP8
                  ltac:(apply in_or_app; right; apply in_or_app; right; exact INSb)) as (SBK9 & _ & SBT9).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP8 INS8 INFK8
                  ltac:(destruct blkS as [[??]?]; discriminate)) as DFS9.
    destruct blkS as [[pS AS] nS]. unfold ab3_addr, ab3_size in SBK9, SBT9. cbn [fst snd] in SBK9, SBT9, ESS, ESZ. cbn in DFS9.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in SBK9.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_HDR_A, ZiBackStmtA.ISTATE_SIZE_A in ESS, ESZ.
    (* ---- the runtime cells, the rom, the state's cells and shadow, st's and c's shadow at mD ---- *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m8 _ _ _ _ mD HP8 HPD RT8)
      as RTD.
    pose proof RTD as (SHBD & UARD & _).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SHBD, UARD.
    assert (ROMD : forall x : word, AddrA.seg0_lo <= bv_unsigned x < AddrA.seg1_hi -> mD x = None).
    { intros x Hx. destruct (mD x) as [b|] eqn:E; [| reflexivity]. exfalso.
      pose proof (MID x b E) as R. rewrite p_ro_addr in R.
      destruct (Z.leb_spec0 AddrA.img_lo (bv_unsigned x)) as [L1|L1];
        destruct (Z.ltb_spec0 (bv_unsigned x) AddrA.seg2_lo) as [L2|L2];
        cbn in R; try discriminate R; clear - Hx L1 L2; lia. }
    assert (BSCD : rw_cells psegs mD Sst (ZiBackStmtA.bstate_cellsA bj0 bj1 bjp bj3 bj3' bj4 (D4 + 16) ist)).
    { assert (CSS : Z.of_nat (cells_size (ZiBackStmtA.bstate_cellsA bj0 bj1 bjp bj3 bj3' bj4 (D4 + 16) ist)) = 7176)
        by reflexivity.
      eapply rw_cells_transport; [| exact MUD| exact WMD| rewrite CSS; cbn [disjoint_from];
                                     (clear - ESS ESZ DFS9 VSZK SBT9 S1a S1c AL; repeat split; try exact I; lia)].
      eapply rw_cells_transport; [exact BSC8| exact MUC| exact WMC|]. rewrite CSS.
      (apply DJC; [clear - ESS ESZ DFS9 VSZK; lia| clear - ESS ESZ SBT9 S1a S1c AL; lia|
                   rewrite SSH; unfold SHB; clear - ESS ESZ SBK9 SBT9 S1a S1b S1c AL AH; Z.div_mod_to_equations; lia]). }
    (* a shadow run of an address below ATOP misses memset's window (WC) and a24A_s7's window (MUD) *)
    assert (SHT : forall P n (mm mm' : mem), 0 <= P -> 0 < n -> P mod 8 = 0 -> n mod 8 = 0 -> P + n <= ATOP ->
                  (munch WC mm mm' \/ munch [(ac_fr F + 400, ac_fr F + 400 + 16); (ac_fr F + 400 + 40, ac_fr F + 400 + 48);
                                             (ac_s1 F + 248, ac_s1 F + 256); (ac_s1 F + 176, ac_s1 F + 184); (ac_fr F + 256, ac_fr F + 256 + 12)] mm mm') ->
                  shz0 psegs mm P n -> shz0 psegs mm' P n).
    { intros Pa na mm mm' P0 N0 P8 N8 PT MUx Z0. unfold shz0, u8ro in Z0 |- *.
      assert (NS : Z.of_nat (nshz Pa na) = na / 8).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - P0 N0 P8 N8; Z.div_mod_to_equations; lia). clear - P0 N0 P8 N8. Z.div_mod_to_equations. lia. }
      assert (SP : shadow_of Pa = Pa / 8 + SHB) by apply shadow_of_div.
      destruct MUx as [MUx|MUx]; (eapply bytes_at_transport; [exact Z0| exact MUx|]); rewrite repeat_length, NS, SP.
      - (apply DJC; rewrite ?SSH; unfold SHB; clear - P0 N0 P8 N8 PT S1a S1b S1c AL AH FKK VSZK; Z.div_mod_to_equations; lia).
      - (cbn [disjoint_from]; unfold SHB; clear - P0 N0 P8 N8 PT S1a S1b S1c AL AH FKK VSZK; Z.div_mod_to_equations;
         repeat split; try exact I; lia). }
    assert (BSZD : shz0 psegs mD Sst ZiBackStmtA.ISTATE_SIZE_A).
    { unfold ZiBackStmtA.ISTATE_SIZE_A in *.
      apply (SHT Sst 7176 mC mD); [clear - ESS SBK9; lia| clear; lia| clear - B16; Z.div_mod_to_equations; lia| reflexivity|
                                    clear - ESS ESZ SBT9; lia| right; exact MUD|].
      apply (SHT Sst 7176 m8 mC); [clear - ESS SBK9; lia| clear; lia| clear - B16; Z.div_mod_to_equations; lia| reflexivity|
                                    clear - ESS ESZ SBT9; lia| left; exact MUC| exact BSZ8]. }
    assert (ZSTD : shz0 psegs mD (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA).
    { unfold ZiBackStmtA.ZSTRM_SIZE_BA in *.
      apply (SHT (ac_fr F + 256) 112 mC mD); [clear - FBL; lia| clear; lia| clear - FR32; Z.div_mod_to_equations; lia| reflexivity|
                                               clear - FBL; lia| right; exact MUD|].
      apply (SHT (ac_fr F + 256) 112 m8 mC); [clear - FBL; lia| clear; lia| clear - FR32; Z.div_mod_to_equations; lia| reflexivity|
                                               clear - FBL; lia| left; exact MUC| exact ZST8]. }
    assert (ZCD : shz0 psegs mD (ac_fr F + 400) 48).
    { apply (SHT (ac_fr F + 400) 48 mC mD); [clear - FBL; lia| clear; lia| clear - FR32; Z.div_mod_to_equations; lia| reflexivity|
                                              clear - FBL; lia| right; exact MUD|].
      apply (SHT (ac_fr F + 400) 48 m8 mC); [clear - FBL; lia| clear; lia| clear - FR32; Z.div_mod_to_equations; lia| reflexivity|
                                              clear - FBL; lia| left; exact MUC| exact ZC8]. }
    (* ---- a shadow byte of the image or of the stack above ATOP: m8 = m7 (ZP8), and m7 -> mD kept outside WC / MUD ---- *)
    assert (KSH : forall a', ((ATOP <= a' < 2^47) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a') ->
              (shadow_of a' + 1 <= shadow_of (ac_s1 F - 4096) \/ shadow_of (ac_s1 F - 4096) + 512 <= shadow_of a') ->
              mD (Mem.wa (shadow_of a')) = m7 (Mem.wa (shadow_of a'))
              /\ (wview psegs m7 (Mem.wa (shadow_of a')) <> None -> wview psegs mD (Mem.wa (shadow_of a')) <> None)).
    { intros a' Ha' HW.
      assert (A'R : 0 <= a' < 2^47).
      { destruct Ha' as [H|(iv & INiv & IVL & IVH)]; [clear - H AL; lia|].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv INiv) as I1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv INiv) as I2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in I1. clear - IVL IVH I1 I2 AH. lia. }
      assert (SR : SHB <= shadow_of a' < SHB + 2^44)
        by (rewrite shadow_of_div; clear - A'R; unfold SHB; Z.div_mod_to_equations; lia).
      assert (OUTS : 0 <= shadow_of a' < 2^64) by (unfold SHB in SR; clear - SR; lia).
      destruct (ZP8 (shadow_of a') OUTS) as (E8 & W8).
      - right; right; right. exists a'. split; [destruct Ha' as [H|H]; [left; exact H| right; left; exact H]|].
        unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB. clear. lia.
      - intros [Hs|Hh].
        + unfold LibRepA.fp_strmA in Hs. unfold SHB in SR. clear - Hs SR FKK VSZK. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh. unfold SHB in SR.
          clear - Hh SR. lia.
      - assert (OC : outside WC (bv_unsigned (Mem.wa (shadow_of a')))).
        { rewrite Mem.wa_unsigned by exact OUTS. subst WC. cbn [outside]. unfold SHB in SR.
          clear - SR HW FKK VSZK S1a S1b S1c AL AH. repeat split; try exact I; lia. }
        assert (OD : outside [(ac_fr F + 400, ac_fr F + 400 + 16); (ac_fr F + 400 + 40, ac_fr F + 400 + 48);
                              (ac_s1 F + 248, ac_s1 F + 256); (ac_s1 F + 176, ac_s1 F + 184); (ac_fr F + 256, ac_fr F + 256 + 12)]
                             (bv_unsigned (Mem.wa (shadow_of a')))).
        { rewrite Mem.wa_unsigned by exact OUTS. cbn [outside]. unfold SHB in SR.
          clear - SR FKK VSZK S1a S1b S1c AL AH. repeat split; try exact I; lia. }
        rewrite (MUD _ OD), (MUC _ OC). split; [exact E8|]. intros X0. apply WMD, WMC, W8, X0. }
    assert (GSD : glob_shzA mD).
    { apply (GS_ACI m7 mD GLOB7). intros a Ha. apply KSH; [right; exact Ha|].
      assert (AR : 0 <= a < AddrA.img_hi).
      { destruct Ha as (iv & INiv & IVL & IVH).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv INiv) as I1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv INiv) as I2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in I1. clear - IVL IVH I1 I2. lia. }
      left. rewrite !shadow_of_div. unfold SHB. clear - AR S1a S1c AL. Z.div_mod_to_equations. lia. }
    assert (STKD : stk psegs mD (ac_lo F) (ac_s1 F)).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitW.stk_wmono_hi mC mD _ _); [| exact WMD| clear - S1c AL; lia].
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitW.stk_wmono_hi m8 mC _ _ ST8 WMC). clear - S1c AL. lia. }
    (* ---- inflateBack's stack (IB_STACK_A = 17024 below s1): its shadow zero and writable at mD ---- *)
    assert (S8 : ac_s1 F mod 8 = 0) by (clear - A32 ESPn; Z.div_mod_to_equations; lia).
    assert (SHX : forall x, shadow_of (ac_s1 F - 17024) <= x < shadow_of (ac_s1 F) ->
                  0 <= 8 * (x - SHB) < 2^47 /\ ATOP <= 8 * (x - SHB) /\ shadow_of (8 * (x - SHB)) = x).
    { intros x Hx. rewrite !shadow_of_div in Hx. rewrite shadow_of_div. unfold SHB in *.
      clear - Hx S8 S1a S1b S1c AL. Z.div_mod_to_equations. lia. }
    assert (SZID : stk_shz0 psegs mD (ac_s1 F) ZiBackStmtA.IB_STACK_A).
    { unfold stk_shz0, ZiBackStmtA.IB_STACK_A in *. change (640 + 16384) with 17024.
      assert (LOWD : shz0 psegs mD (ac_s1 F - 17024) 12848).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m7 (ac_sp F - ARM_STACK_A) ARM_STACK_A
                      (ac_s1 F - 17024) 12848 ltac:(unfold ARM_STACK_A; clear - S1a S1c AL ESPn; lia)
                      ltac:(unfold ARM_STACK_A; clear - ESPn; lia) ltac:(clear; lia)
                      ltac:(unfold ARM_STACK_A; clear - ESPn; lia) ltac:(unfold ARM_STACK_A; clear - ESPn S1b; lia) SZ07) as W0.
        unfold shz0, u8ro in W0 |- *. eapply LibRepAP.bytes_at_agreeL; [exact W0|]. intros x Hx. rewrite repeat_length in Hx.
        assert (NSx : Z.of_nat (nshz (ac_s1 F - 17024) 12848) = 1606).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - S1a S1c AL; lia). change (2 ^ 3) with 8.
          rewrite Z2Nat.id by (clear - S8 S1a S1c AL; Z.div_mod_to_equations; lia). clear - S8 S1a S1c AL. Z.div_mod_to_equations. lia. }
        rewrite NSx in Hx.
        assert (HX0 : shadow_of (ac_s1 F - 17024) <= x < shadow_of (ac_s1 F))
          by (rewrite !shadow_of_div in *; clear - Hx S8 S1a S1c AL; Z.div_mod_to_equations; lia).
        destruct (SHX x HX0) as (X0 & X1 & X2).
        rewrite <- X2. apply KSH; [left; clear - X0 X1; lia|]. left. rewrite X2.
        rewrite !shadow_of_div in *. clear - Hx S8 S1a S1c AL. Z.div_mod_to_equations. lia. }
      assert (MIDD : shz0 psegs mD (ac_s1 F - 17024 + 12848) 80).
      { replace (ac_s1 F - 17024 + 12848) with (ac_s1 F - 4176) by (clear; lia).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m8 (ac_s1 F - A_ibiwStmt.IBIW_STACK_A)
                      A_ibiwStmt.IBIW_STACK_A (ac_s1 F - 4176) 80
                      ltac:(unfold A_ibiwStmt.IBIW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; clear - S1a S1c AL; lia)
                      ltac:(unfold A_ibiwStmt.IBIW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; clear; lia)
                      ltac:(clear; lia)
                      ltac:(unfold A_ibiwStmt.IBIW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; clear; lia)
                      ltac:(unfold A_ibiwStmt.IBIW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; clear - S1b; lia) SZ8) as W0.
        assert (NSx : Z.of_nat (nshz (ac_s1 F - 4176) 80) = 10).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - S1a S1c AL; lia). change (2 ^ 3) with 8.
          rewrite Z2Nat.id by (clear - S8 S1a S1c AL; Z.div_mod_to_equations; lia). clear - S8 S1a S1c AL. Z.div_mod_to_equations. lia. }
        unfold shz0, u8ro in W0 |- *.
        eapply bytes_at_transport; [| exact MUD| rewrite repeat_length, NSx; cbn [disjoint_from];
                                       rewrite shadow_of_div; unfold SHB;
                                       (clear - FKK VSZK S8 S1a S1b S1c AL AH; Z.div_mod_to_equations; repeat split; try exact I; lia)].
        eapply bytes_at_transport; [exact W0| exact MUC|]. rewrite repeat_length, NSx.
        (apply DJC; rewrite ?SSH, ?shadow_of_div; unfold SHB; clear - FKK VSZK S8 S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
      assert (HIGHD : shz0 psegs mD (ac_s1 F - 17024 + (12848 + 80)) 4096).
      { replace (ac_s1 F - 17024 + (12848 + 80)) with (ac_s1 F - 4096) by (clear; lia).
        unfold shz0, u8ro in SZC |- *. eapply bytes_at_transport; [exact SZC| exact MUD|]. rewrite repeat_length.
        cbn [disjoint_from]. unfold nshz. rewrite !shadow_of_div. rewrite ?Z.shiftr_div_pow2 by (clear - S1a S1c AL; lia).
        change (2 ^ 3) with 8. rewrite Z2Nat.id by (clear - S8 S1a S1c AL; Z.div_mod_to_equations; lia). unfold SHB.
        (clear - FKK VSZK S8 S1a S1b S1c AL AH; Z.div_mod_to_equations; repeat split; try exact I; lia). }
      replace 17024 with (12848 + 80 + 4096) by (clear; lia).
      replace (ac_s1 F - (12848 + 80 + 4096)) with (ac_s1 F - 17024) by (clear; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
        [clear - S1a S1c AL; lia| clear; lia| clear; lia| clear - S8; Z.div_mod_to_equations; lia
        | clear - S8; Z.div_mod_to_equations; lia| clear - S1b; lia| |exact HIGHD].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
        [clear - S1a S1c AL; lia| clear; lia| clear; lia| clear - S8; Z.div_mod_to_equations; lia
        | clear - S8; Z.div_mod_to_equations; lia| clear - S1b; lia| exact LOWD| exact MIDD]. }
    assert (SWD : stk_shw psegs mD (ac_s1 F) ZiBackStmtA.IB_STACK_A).
    { unfold stk_shw, shw in SW7 |- *. unfold ZiBackStmtA.IB_STACK_A. change (640 + 16384) with 17024.
      destruct SW7 as (W0 & W1 & WW).
      assert (NS1 : Z.of_nat (nshz (ac_s1 F - 17024) 17024) = 2128).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - S1a S1c AL; lia). change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - S8 S1a S1c AL; Z.div_mod_to_equations; lia). clear - S8 S1a S1c AL. Z.div_mod_to_equations. lia. }
      assert (NS0 : Z.of_nat (nshz (ac_sp F - ARM_STACK_A) ARM_STACK_A) = 16384).
      { unfold nshz, ARM_STACK_A. rewrite !Z.shiftr_div_pow2 by (clear - S1a S1c AL ESPn; lia). change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - A32 S1a S1c AL ESPn; Z.div_mod_to_equations; lia).
        clear - A32 S1a S1c AL ESPn. Z.div_mod_to_equations. lia. }
      rewrite NS1. rewrite NS0 in W1, WW.
      split; [rewrite shadow_of_div; unfold SHB; clear - S1a S1c AL; Z.div_mod_to_equations; lia|].
      split; [rewrite shadow_of_div; unfold SHB; clear - S1a S1b S1c AL; Z.div_mod_to_equations; lia|].
      intros i Hi.
      assert (HX0 : shadow_of (ac_s1 F - 17024) <= shadow_of (ac_s1 F - 17024) + i < shadow_of (ac_s1 F))
        by (rewrite !shadow_of_div; clear - Hi S8 S1a S1c AL; Z.div_mod_to_equations; lia).
      destruct (SHX _ HX0) as (X0 & X1 & X2).
      set (x := shadow_of (ac_s1 F - 17024) + i) in *.
      assert (I7 : wview psegs m7 (Mem.wa x) <> None).
      { replace x with (shadow_of (ac_sp F - ARM_STACK_A) + (x - shadow_of (ac_sp F - ARM_STACK_A))) by (clear; lia).
        apply WW. subst x. rewrite !shadow_of_div. unfold ARM_STACK_A.
        clear - Hi S8 ESPn A32 S1a S1c AL. Z.div_mod_to_equations. lia. }
      assert (XR : 0 <= x < 2^64)
        by (clear - HX0 S1a S1b S1c AL; rewrite !shadow_of_div in HX0; unfold SHB in HX0; Z.div_mod_to_equations; lia).
      destruct (ZP8 x XR) as (_ & W8).
      - right; right; right. exists (8 * (x - SHB)). split; [left; clear - X0 X1; lia|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
        rewrite Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8. unfold SHB.
        rewrite Z.mul_comm, Z.div_mul by (clear; lia). clear. lia.
      - intros [Hs|Hh].
        + unfold LibRepA.fp_strmA in Hs. clear - Hs HX0 FKK VSZK S1a S1b S1c AL AH.
          rewrite !shadow_of_div in HX0. unfold SHB in HX0. Z.div_mod_to_equations. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in Hh.
          clear - Hh HX0 S1a S1c AL. rewrite !shadow_of_div in HX0. unfold SHB in HX0. Z.div_mod_to_equations. lia.
      - apply WMD, WMC, W8, I7. }
    (* ---- the ctx (c) and the z_stream (st) in inflateBack_stmtA's cell forms ---- *)
    assert (CTXD : rw_cells psegs mD (ac_fr F + 400)
                     (ZiBackStmtA.ibctx_cellsA (A1 + 16) (kf, inb)
                        {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0;
                           ZArmsGen.ibo_h := fnv_basis |} (wz 0))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.rw_cells_recast; [exact CCD| | |].
      - unfold ZiBackStmtA.ibctx_cellsA. cbn. repeat split; exact I.
      - (unfold ZiBackStmtA.ibctx_cellsA; cbn [cells_bytes fst snd]; do 2 f_equal; destruct kf; vm_compute; reflexivity).
      - reflexivity. }
    pose proof ZS8 as [[WZS _] _]. cbn in WZS. destruct WZS as (LJ1 & _ & _ & _ & _ & LJ2 & _).
    assert (STND : rw_cells psegs mD (ac_fr F + 256)
                     (ZiBackStmtA.zstrm_back_in_cellsA (if kf then A1 + 16 else 0) (zlength (if kf then inb else []))
                        (firstn 44 (skipn 4 (skipn 8 jz1))) Sst jz2)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.rw_cells_recast; [exact STD| | |].
      - unfold ZiBackStmtA.zstrm_back_in_cellsA. cbn.
        (repeat split; try exact I; [rewrite !length_firstn, !length_skipn; clear - LJ1; lia| exact LJ2]).
      - (unfold ZiBackStmtA.zstrm_back_in_cellsA; cbn [cells_bytes]; rewrite ?app_nil_r; destruct kf; reflexivity).
      - reflexivity. }
    (* ---- the state's representation at mD; the window's length and bytes (the library's WIN_BYTES) ---- *)
    assert (BRD : ZiBackStmtA.brep_infA mD (LibRepA.bmapA (nbI ++ d_blocks d4) (NLI ++ LBL6)) Sst (D4 + 16) ist).
    { split; [exact GRS|]. split; [exact WBN|]. split; [exists bj0, bj1, bjp, bj3, bj3', bj4; exact BSCD|].
      split; [exact ALEN1|]. split; [exact ALEN2|]. split; [exact ALEN3|]. split; [exact BSZD|].
      split; [exact BAM|]. split; [exact BIM| exact B16]. }
    pose proof LX8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZTI8 & _).
    pose proof ZTI8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (WLEN0 & WBYTES) & _).
    assert (WLEN : arr_len (zt_win (d_t d4)) = ZiBackStmtA.WIN_A) by (rewrite WLEN0; reflexivity).
    (* ---- the blocks inflateBack reads: the window (r4, D4), the input (r1, D1 = A1), the state's (in NLI ++ LBL6) ---- *)
    subst D1.
    assert (LZ : zlength inb <= 8192)
      by (pose proof INB4 as XI; change (Z.of_N (A_stageSo.scr_capA 0)) with 8192 in XI; exact XI).
    assert (INr18 : In (to_ablock (r1, A1, 8208)) (LBa F LA6 (NLI ++ LBL6)))
      by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact INr1).
    destruct (blk_all24 _ _ _ _ mD r4 D4 32784 (D4 + 16) 32768 HPD INr48 ltac:(clear; lia) ltac:(clear; lia) ltac:(clear; lia))
      as (WSZ & WAW & WAM & WIH & WRG & WRS & WWS & W16).
    assert (IBUF : 0 < zlength inb ->
                   shz psegs mD (A1 + 16) (zlength inb)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win mD (A1 + 16) (zlength inb)
                   /\ amem_rng (A1 + 16) (zlength inb) /\ AddrA.img_hi <= A1 + 16
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (A1 + 16) (zlength inb)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (shadow_of (A1 + 16)) (Z.of_nat (nshz (A1 + 16) (zlength inb)))
                   /\ ZiBackStmtA.win_shA RNG5 (A1 + 16) (zlength inb) /\ A1 mod 16 = 0)
      by (intros LP; exact (blk_all24 _ _ _ _ mD r1 A1 8208 (A1 + 16) (zlength inb) HPD INr18
                              ltac:(clear; lia) LP ltac:(clear - LZ; lia))).
    pose proof (HEAPFK _ _ _ _ _ r4 D4 32784 HPD INr48) as HFW.
    pose proof (HEAPFK _ _ _ _ _ r1 A1 8208 HPD INr18) as HFI.
    pose proof (HEAPFK _ _ _ _ _ pS AS nS HPD INS8) as HFS.
    assert (NDX : forall x y, In x LA6 -> In y (NLI ++ LBL6) -> to_ablock x <> to_ablock y).
    { intros x y Hx Hy. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HPD) as ND.
      unfold LBa in ND. apply NoDup_app_remove_r in ND. rewrite map_app in ND. apply NoDup_app_remove_l in ND.
      rewrite map_app in ND.
      apply (nodup_app_neq (map to_ablock LA6) (map to_ablock (NLI ++ LBL6))); [exact ND| apply in_map; exact Hx| apply in_map; exact Hy]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPD INr48 INr18
                  ltac:(intros HE; injection HE; clear; lia)) as DWI.
    cbn in DWI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPD INr18 INFK8
                  ltac:(discriminate)) as DIF.
    cbn in DIF.
    (* the state's blocks: apart from st, c, the window and the input's block *)
    assert (SBA : forall a, LibRepA.fp_blksA (LibRepA.bmapA (nbI ++ d_blocks d4) (NLI ++ LBL6)) (LibRepA.inf_blksA ist) a ->
                  ~ LibRepA.fp_strmA (ac_fr F + 256) a /\ ~ (ac_fr F + 400 <= a < ac_fr F + 400 + ZiBackStmtA.IBC_SIZE_A)
                  /\ ~ (D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A) /\ ~ (A1 <= a < A1 + 8208)).
    { intros a (b & blk & Hb & EB & Hr). pose proof (LibRepAP.bmapA_In _ _ _ _ EB) as INB'.
      assert (INBK : In (to_ablock blk) (LBa F LA6 (NLI ++ LBL6)))
        by (apply In_LBa_l; apply in_or_app; right; apply in_or_app; right; exact INB').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPD INBK INFK8
                    ltac:(destruct blk as [[??]?]; discriminate)) as DB1.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPD INBK INr48
                    (fun HE => NDX _ _ INr4 INB' (eq_sym HE))) as DB2.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HPD INBK INr18
                    (fun HE => NDX _ _ INr1 INB' (eq_sym HE))) as DB3.
      destruct blk as [[pbq Abq] nbq]. unfold ab3_addr, ab3_size in Hr. cbn in DB1, DB2, DB3, Hr.
      unfold LibRepA.fp_strmA, ZiBackStmtA.IBC_SIZE_A, ZiBackStmtA.WIN_A.
      (clear - Hr DB1 DB2 DB3 VSZK; lia). }
    (* the input's block: apart from st, c, the window, the state's blocks *)
    assert (INX : forall a, A1 <= a < A1 + 8208 ->
                  ~ ZiBackStmtA.zbXA (LibRepA.bmapA (nbI ++ d_blocks d4) (NLI ++ LBL6)) (ac_fr F + 256) (ac_fr F + 400)
                      (D4 + 16) ist a).
    { intros a Ha [Hs|[Hc|[Hw|Hb]]].
      - unfold LibRepA.fp_strmA in Hs. clear - Ha Hs DIF VSZK. lia.
      - unfold ZiBackStmtA.IBC_SIZE_A in Hc. clear - Ha Hc DIF VSZK. lia.
      - unfold ZiBackStmtA.WIN_A in Hw. clear - Ha Hw DWI. lia.
      - exact (proj2 (proj2 (proj2 (SBA a Hb))) Ha). }
    (* ---- inflateBack_stmtA's premises that depend on the prefeed flag kf, stated in its own forms ---- *)
    set (BM := LibRepA.bmapA (nbI ++ d_blocks d4) (NLI ++ LBL6)) in *.
    set (nin := if kf then A1 + 16 else 0).
    set (bys := if kf then inb else []).
    assert (A1P : AddrA.img_hi <= A1 /\ A1 + 8208 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K. clear - B1K B1T. lia. }
    assert (HLI : forall n, n <= 8192 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiBackStmtA.in_heap_listA
                                                (LBa F LA6 (NLI ++ LBL6)) (A1 + 16) n)
      by (intros n Hn; exists (to_ablock (r1, A1, 8208)); split; [exact INr18| cbn; clear - Hn; lia]).
    assert (P29 : negb kf = true <-> nin = 0)
      by (subst nin; destruct kf; cbn; split; intros H; [discriminate H| clear - H A1P; lia| reflexivity| reflexivity]).
    assert (P30 : negb kf = true -> bys = []) by (subst bys; destruct kf; cbn; intros H; [discriminate H| reflexivity]).
    assert (P31 : negb kf = false -> fst (kf, inb) = true) by (destruct kf; cbn; intros H; [reflexivity| discriminate H]).
    assert (P32 : negb kf = false -> bytes_at psegs mD nin (to_bytes bys) /\ 0 < nin)
      by (subst nin bys; destruct kf; cbn; intros H; [split; [exact INBBD| clear - A1P; lia]| discriminate H]).
    assert (P33 : negb kf = false -> 0 < zlength bys ->
                  shz psegs mD nin (zlength bys) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win mD nin (zlength bys)
                  /\ amem_rng nin (zlength bys) /\ AddrA.img_hi <= nin
                  /\ ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) nin (zlength bys)).
    { subst nin bys. destruct kf; cbn; intros H LP; [| discriminate H].
      destruct (IBUF LP) as (U1 & U2 & U3 & U4 & _).
      split; [exact U1| split; [exact U2| split; [exact U3| split; [exact U4| apply HLI; clear - LZ; lia]]]]. }
    assert (P34 : zlength bys < 2^31) by (subst bys; destruct kf; [clear - LZ; lia| vm_compute; reflexivity]).
    assert (P35 : Forall (fun b => 0 <= b < 256) bys) by (subst bys; destruct kf; [exact INBR| constructor]).
    assert (P36 : ZiBackStmtA.ib_in_nA bys (kf, inb) < 2^31).
    { unfold ZiBackStmtA.ib_in_nA. subst bys. assert (ZN : 0 <= zlength inb) by (unfold zlength; clear; lia).
      destruct kf; cbn [fst snd]; clear - LZ ZN;
        try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
        try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *; cbn [length Z.of_nat] in *; lia. }
    assert (P62 : 0 < zlength (snd (kf, inb)) ->
                  shz psegs mD (A1 + 16) (zlength (snd (kf, inb)))
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win mD (A1 + 16) (zlength (snd (kf, inb)))
                  /\ amem_rng (A1 + 16) (zlength (snd (kf, inb))) /\ AddrA.img_hi <= A1 + 16
                  /\ ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (A1 + 16) (zlength (snd (kf, inb)))).
    { cbn [snd]. intros LP. destruct (IBUF LP) as (U1 & U2 & U3 & U4 & _).
      split; [exact U1| split; [exact U2| split; [exact U3| split; [exact U4| apply HLI; clear - LZ; lia]]]]. }
    assert (P65 : amem_rng (A1 + 16) (zlength (snd (kf, inb)))).
    { cbn [snd]. assert (ZN : 0 <= zlength inb) by (unfold zlength; clear; lia).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K.
      unfold amem_rng, HIGHMEM_LO, SHB. clear - B1K LZ ZN AH. lia. }
    assert (P66 : amem_rng nin (zlength bys)).
    { subst nin bys. destruct kf; [exact P65| unfold amem_rng, SHB; vm_compute; left; split; [discriminate| discriminate]]. }
    assert (P67 : negb kf = false -> (bv_unsigned (wz (ac_s1 F)) <= nin \/ nin + zlength bys <= ac_lo F)
                                     /\ nin + zlength bys < 2^47).
    { subst nin bys. destruct kf; cbn; intros H; [| discriminate H]. assert (ZN : 0 <= zlength inb) by (unfold zlength; clear; lia).
      split; [right; clear - A1P LZ ZN S1c; lia| clear - A1P LZ ZN AH; lia]. }
    assert (P73 : forall a, A1 + 16 <= a < A1 + 16 + zlength (snd (kf, inb)) ->
                  ~ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a)
      by (cbn [snd]; intros a Ha; apply INX; clear - Ha LZ; lia).
    assert (P74 : negb kf = false -> forall a, nin <= a < nin + zlength bys ->
                  ~ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist a)
      by (subst nin bys; destruct kf; cbn; intros H; [intros a Ha; apply INX; clear - Ha LZ; lia| discriminate H]).
    assert (P75 : zlength (snd (kf, inb)) = 0 -> ~ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist (A1 + 16))
      by (intros _; apply INX; clear; lia).
    assert (P76 : negb kf = false -> bys = [] -> ~ ZiBackStmtA.zbXA BM (ac_fr F + 256) (ac_fr F + 400) (D4 + 16) ist nin)
      by (subst nin bys; destruct kf; cbn; intros H _; [apply INX; clear; lia| discriminate H]).
    assert (P100 : 0 < zlength (snd (kf, inb)) ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (A1 + 16) (zlength (snd (kf, inb)))
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (shadow_of (A1 + 16)) (Z.of_nat (nshz (A1 + 16) (zlength (snd (kf, inb)))))
                   /\ ZiBackStmtA.win_shA RNG5 (A1 + 16) (zlength (snd (kf, inb))))
      by (cbn [snd]; intros LP; destruct (IBUF LP) as (_ & _ & _ & _ & U5 & U6 & U7 & _); exact (conj U5 (conj U6 U7))).
    assert (P101 : negb kf = false -> 0 < zlength bys ->
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 nin (zlength bys)
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (shadow_of nin) (Z.of_nat (nshz nin (zlength bys)))
                   /\ ZiBackStmtA.win_shA RNG5 nin (zlength bys)).
    { subst nin bys. destruct kf; cbn; intros H LP; [| discriminate H].
      destruct (IBUF LP) as (_ & _ & _ & _ & U5 & U6 & U7 & _). exact (conj U5 (conj U6 U7)). }
    assert (P105 : 0 < zlength (snd (kf, inb)) ->
                   A1 + 16 + zlength (snd (kf, inb)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F)
                   \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F)
                      + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= A1 + 16)
      by (cbn [snd]; intros _; clear - HFI LZ; lia).
    assert (P106 : negb kf = false -> 0 < zlength bys ->
                   nin + zlength bys <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F)
                   \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F)
                      + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ <= nin)
      by (subst nin bys; destruct kf; cbn; intros H LP; [clear - HFI LZ; lia| discriminate H]).
    (* ---- the rest of what inflateBack reads ---- *)
    pose proof (IBTAB_A mD MID GSD) as (TB1 & TB2 & TB3 & TB4 & TB5 & TB6 & TB7).
    destruct (blk_all24 _ _ _ _ mD pS AS nS Sst 7176 HPD INS8 ltac:(clear - ESS; lia) ltac:(clear; lia) ltac:(clear - ESZ; lia))
      as (_ & _ & _ & _ & SRG & SRS & _ & _).
    assert (SMF0L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (LBa F LA6 (NLI ++ LBL6)) 0)
      by exact (ArmFrameA.sm_free_LBa F LA6 (NLI ++ LBL6) 0 SMF0).
    assert (POK : ZiBackStmtA.ibctx_okA (kf, inb)
                    {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |}).
    { unfold ZiBackStmtA.ibctx_okA. cbn [fst snd ZArmsGen.ibo_total ZArmsGen.ibo_calls ZArmsGen.ibo_stopped ZArmsGen.ibo_h].
      split; [clear - LZ; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
              try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *; lia|].
      split; [exact INBR|].
      split; [split; [clear; lia| vm_compute; intros HC; discriminate HC]|].
      split; [clear; lia|]. split; [left; reflexivity|]. vm_compute. split; [intros HC; discriminate HC| reflexivity]. }
    assert (RPV : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR5| clear; lia| unfold ZiBackStmtA.ZSTRM_SIZE_BA; clear; lia]).
    assert (RCP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR5| clear; lia| unfold ZiBackStmtA.IBC_SIZE_A; clear; lia]).
    assert (RPVS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (shadow_of (ac_fr F + 256))
                     (Z.of_nat (nshz (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS5| |];
        unfold ZiBackStmtA.ZSTRM_SIZE_BA, nshz; rewrite !shadow_of_div; rewrite ?Z.shiftr_div_pow2 by (clear - FBL; lia);
        change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
        clear - FR32 FBL; Z.div_mod_to_equations; lia. }
    assert (RCPS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG5 (shadow_of (ac_fr F + 400))
                     (Z.of_nat (nshz (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS5| |];
        unfold ZiBackStmtA.IBC_SIZE_A, nshz; rewrite !shadow_of_div; rewrite ?Z.shiftr_div_pow2 by (clear - FBL; lia);
        change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
        clear - FR32 FBL; Z.div_mod_to_equations; lia. }
    assert (INW : exists b, In b (ac_lb F ++ LA6 ++ NLI ++ LBL6) /\ ab3_addr b <= D4 + 16
                            /\ D4 + 16 + ZiBackStmtA.WIN_A <= ab3_addr b + ab3_size b).
    { exists (r4, D4, 32784). split; [apply in_or_app; right; apply in_or_app; left; exact INr4|].
      unfold ab3_addr, ab3_size, ZiBackStmtA.WIN_A. cbn [fst snd]. clear. lia. }
    assert (HLP : ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA)
      by (exists (FKB24 cfk F); split; [exact INFK8| cbn; unfold ZiBackStmtA.ZSTRM_SIZE_BA; clear - VSZK; lia]).
    assert (HLC : ZiBackStmtA.in_heap_listA (LBa F LA6 (NLI ++ LBL6)) (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A)
      by (exists (FKB24 cfk F); split; [exact INFK8| cbn; unfold ZiBackStmtA.IBC_SIZE_A; clear - VSZK; lia]).
    assert (FKP24 : ZiBackStmtA.in_fake_listA (ac_fk F) (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA)
      by (exists cfk, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk);
          split; [exact INFK| unfold ZiBackStmtA.ZSTRM_SIZE_BA; clear - VSZK; lia]).
    assert (FKC24 : ZiBackStmtA.in_fake_listA (ac_fk F) (ac_fr F + 400) ZiBackStmtA.IBC_SIZE_A)
      by (exists cfk, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk);
          split; [exact INFK| unfold ZiBackStmtA.IBC_SIZE_A; clear - VSZK; lia]).
    assert (SBW : forall a, LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a ->
                  ~ LibRepA.fp_strmA (ac_fr F + 256) a /\ ~ (ac_fr F + 400 <= a < ac_fr F + 400 + ZiBackStmtA.IBC_SIZE_A)
                  /\ ~ (D4 + 16 <= a < D4 + 16 + ZiBackStmtA.WIN_A))
      by (intros a Ha; destruct (SBA a Ha) as (Q1 & Q2 & Q3 & _); exact (conj Q1 (conj Q2 Q3))).
    assert (BLB : forall b blk, In b (LibRepA.inf_blksA ist) -> BM b = Some blk -> In blk (ac_lb F ++ LA6 ++ NLI ++ LBL6))
      by (intros b blk Hb E; apply in_or_app; right; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ E)).
    assert (RAE : bv_unsigned (wz A_A24_walk.A24_RET_BACK) mod 2 = 0)
      by (unfold A_A24_walk.A24_RET_BACK; vm_compute; reflexivity).
    (* ==== inflateBack (ZIB) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (ZIB (ac_L F) RNG5 (psa_m sB5) (ac_lb F ++ LA6 ++ NLI ++ LBL6) (ac_fk F) BM mD)
        with (lo := ac_lo F) (pv := ac_fr F + 256) (S := Sst) (w := D4 + 16) (cp := ac_fr F + 400) (inp := A1 + 16)
             (nin := nin) (j1 := firstn 44 (skipn 4 (skipn 8 jz1))) (j2 := jz2) (pad := wz 0) (win := zt_win (d_t d4))
             (in_null := negb kf) (bytes := bys) (ic := (kf, inb))
             (oc := {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0;
                       ZArmsGen.ibo_h := fnv_basis |});
        rewrite ?unsigned_lit by (clear - S1a S1b S1c S1d AL; lia).
      79-106: first [ match goal with H : ?T |- ?G => constr_eq T G; exact H end | exact BRD | exact BLB | exact HPD | exact UARD | exact SHBD | exact SMF0L | exact MID | exact RTD
                 | exact ROMD | exact STKD | exact SZID | exact SWD | exact FRM5 | exact STND | exact ZSTD | exact HLP
                 | exact P29 | exact P30 | exact P31 | exact P32 | exact P33 | exact P34 | exact P35 | exact P36
                 | exact WIND | exact INW | exact WSZ | exact WAW | exact WAM | exact WIH | exact WS8 | exact WLEN
                 | exact WBYTES | exact WN8 | exact SN8 | exact CTXD | exact ZCD | exact HLC | exact POK | exact INBBD
                 | exact P62 | exact P65 | exact P66 | exact P67 | exact SBW | exact P73 | exact P74 | exact P75 | exact P76
                 | exact TB1 | exact TB2 | exact TB3 | exact TB4 | exact TB5 | exact TB6 | exact TB7
                 | exact FSTK5 | exact FSTKS5 | exact FIMG5 | exact FIMGS5 | exact FAKR5 | exact FKR
                 | exact RPV | exact RPVS | exact RCP | exact RCPS | exact SRG | exact SRS | exact WRG | exact WRS | exact WWS
                 | exact P100 | exact P101 | exact FKP24 | exact FKC24 | exact P105 | exact P106 | exact RAE
                 | exact eq_refl
                 | (intros HK; subst nin bys; destruct kf; [| discriminate HK]; cbn [snd];
                    clear - A1P LZ S1c S1b AH; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *; split; [right|]; lia)
                 | (cbn [snd ZArmsGen.ibo_calls ZArmsGen.ibo_total];
                    unfold amem_rng, ZiBackStmtA.ZSTRM_SIZE_BA, ZiBackStmtA.IBC_SIZE_A, ZiBackStmtA.WIN_A,
                      ZiBackStmtA.IB_STACK_A, ZiBackStmtA.ISTATE_SIZE_A, HIGHMEM_LO, SHB;
                    clear - FBL FR32 A32 ESPn S1a S1b S1c S1d AL AH TOP W16 B16 A1P LZ DFD4 HFW HFS ESS ESZ VSZK FKK ALO R4K R4T;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *;
                    Z.div_mod_to_equations; lia) ].
      53-78: first [ match goal with H : ?T |- ?G => constr_eq T G; exact H end | exact BRD | exact BLB | exact HPD | exact UARD | exact SHBD | exact SMF0L | exact MID | exact RTD
                 | exact ROMD | exact STKD | exact SZID | exact SWD | exact FRM5 | exact STND | exact ZSTD | exact HLP
                 | exact P29 | exact P30 | exact P31 | exact P32 | exact P33 | exact P34 | exact P35 | exact P36
                 | exact WIND | exact INW | exact WSZ | exact WAW | exact WAM | exact WIH | exact WS8 | exact WLEN
                 | exact WBYTES | exact WN8 | exact SN8 | exact CTXD | exact ZCD | exact HLC | exact POK | exact INBBD
                 | exact P62 | exact P65 | exact P66 | exact P67 | exact SBW | exact P73 | exact P74 | exact P75 | exact P76
                 | exact TB1 | exact TB2 | exact TB3 | exact TB4 | exact TB5 | exact TB6 | exact TB7
                 | exact FSTK5 | exact FSTKS5 | exact FIMG5 | exact FIMGS5 | exact FAKR5 | exact FKR
                 | exact RPV | exact RPVS | exact RCP | exact RCPS | exact SRG | exact SRS | exact WRG | exact WRS | exact WWS
                 | exact P100 | exact P101 | exact FKP24 | exact FKC24 | exact P105 | exact P106 | exact RAE
                 | exact eq_refl
                 | (intros HK; subst nin bys; destruct kf; [| discriminate HK]; cbn [snd];
                    clear - A1P LZ S1c S1b AH; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *; split; [right|]; lia)
                 | (cbn [snd ZArmsGen.ibo_calls ZArmsGen.ibo_total];
                    unfold amem_rng, ZiBackStmtA.ZSTRM_SIZE_BA, ZiBackStmtA.IBC_SIZE_A, ZiBackStmtA.WIN_A,
                      ZiBackStmtA.IB_STACK_A, ZiBackStmtA.ISTATE_SIZE_A, HIGHMEM_LO, SHB;
                    clear - FBL FR32 A32 ESPn S1a S1b S1c S1d AL AH TOP W16 B16 A1P LZ DFD4 HFW HFS ESS ESZ VSZK FKK ALO R4K R4T;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *;
                    Z.div_mod_to_equations; lia) ].
      27-52: first [ match goal with H : ?T |- ?G => constr_eq T G; exact H end | exact BRD | exact BLB | exact HPD | exact UARD | exact SHBD | exact SMF0L | exact MID | exact RTD
                 | exact ROMD | exact STKD | exact SZID | exact SWD | exact FRM5 | exact STND | exact ZSTD | exact HLP
                 | exact P29 | exact P30 | exact P31 | exact P32 | exact P33 | exact P34 | exact P35 | exact P36
                 | exact WIND | exact INW | exact WSZ | exact WAW | exact WAM | exact WIH | exact WS8 | exact WLEN
                 | exact WBYTES | exact WN8 | exact SN8 | exact CTXD | exact ZCD | exact HLC | exact POK | exact INBBD
                 | exact P62 | exact P65 | exact P66 | exact P67 | exact SBW | exact P73 | exact P74 | exact P75 | exact P76
                 | exact TB1 | exact TB2 | exact TB3 | exact TB4 | exact TB5 | exact TB6 | exact TB7
                 | exact FSTK5 | exact FSTKS5 | exact FIMG5 | exact FIMGS5 | exact FAKR5 | exact FKR
                 | exact RPV | exact RPVS | exact RCP | exact RCPS | exact SRG | exact SRS | exact WRG | exact WRS | exact WWS
                 | exact P100 | exact P101 | exact FKP24 | exact FKC24 | exact P105 | exact P106 | exact RAE
                 | exact eq_refl
                 | (intros HK; subst nin bys; destruct kf; [| discriminate HK]; cbn [snd];
                    clear - A1P LZ S1c S1b AH; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *; split; [right|]; lia)
                 | (cbn [snd ZArmsGen.ibo_calls ZArmsGen.ibo_total];
                    unfold amem_rng, ZiBackStmtA.ZSTRM_SIZE_BA, ZiBackStmtA.IBC_SIZE_A, ZiBackStmtA.WIN_A,
                      ZiBackStmtA.IB_STACK_A, ZiBackStmtA.ISTATE_SIZE_A, HIGHMEM_LO, SHB;
                    clear - FBL FR32 A32 ESPn S1a S1b S1c S1d AL AH TOP W16 B16 A1P LZ DFD4 HFW HFS ESS ESZ VSZK FKK ALO R4K R4T;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *;
                    Z.div_mod_to_equations; lia) ].
      1-26: first [ match goal with H : ?T |- ?G => constr_eq T G; exact H end | exact BRD | exact BLB | exact HPD | exact UARD | exact SHBD | exact SMF0L | exact MID | exact RTD
                 | exact ROMD | exact STKD | exact SZID | exact SWD | exact FRM5 | exact STND | exact ZSTD | exact HLP
                 | exact P29 | exact P30 | exact P31 | exact P32 | exact P33 | exact P34 | exact P35 | exact P36
                 | exact WIND | exact INW | exact WSZ | exact WAW | exact WAM | exact WIH | exact WS8 | exact WLEN
                 | exact WBYTES | exact WN8 | exact SN8 | exact CTXD | exact ZCD | exact HLC | exact POK | exact INBBD
                 | exact P62 | exact P65 | exact P66 | exact P67 | exact SBW | exact P73 | exact P74 | exact P75 | exact P76
                 | exact TB1 | exact TB2 | exact TB3 | exact TB4 | exact TB5 | exact TB6 | exact TB7
                 | exact FSTK5 | exact FSTKS5 | exact FIMG5 | exact FIMGS5 | exact FAKR5 | exact FKR
                 | exact RPV | exact RPVS | exact RCP | exact RCPS | exact SRG | exact SRS | exact WRG | exact WRS | exact WWS
                 | exact P100 | exact P101 | exact FKP24 | exact FKC24 | exact P105 | exact P106 | exact RAE
                 | exact eq_refl
                 | (intros HK; subst nin bys; destruct kf; [| discriminate HK]; cbn [snd];
                    clear - A1P LZ S1c S1b AH; try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *; split; [right|]; lia)
                 | (cbn [snd ZArmsGen.ibo_calls ZArmsGen.ibo_total];
                    unfold amem_rng, ZiBackStmtA.ZSTRM_SIZE_BA, ZiBackStmtA.IBC_SIZE_A, ZiBackStmtA.WIN_A,
                      ZiBackStmtA.IB_STACK_A, ZiBackStmtA.ISTATE_SIZE_A, HIGHMEM_LO, SHB;
                    clear - FBL FR32 A32 ESPn S1a S1b S1c S1d AL AH TOP W16 B16 A1P LZ DFD4 HFW HFS ESS ESZ VSZK FKK ALO R4K R4T;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *;
                    try unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength in *;
                    Z.div_mod_to_equations; lia) ]. }
    (* ---- back from inflateBack: its post ---- *)
    intros msE POSTE.
    destruct POSTE as (t0b & t1b & t2b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & FRE & fcE & mE
                       & j1E & j2E & EMSE & FRME & RCRE & HPE & MIE & RTE & STKE & SZE & ZPE & STE & WINE & CTXE & IBOE
                       & WLE & WBE).
    subst msE. subst nin bys. rewrite Et5 in RES. rewrite <- RES in *.
    (* ==== a24A_s8: s5 = rc ; inflateBackEnd(&st) ==== *)
    eapply (A_A24_walk.a24A_s8 FRE fcE (ac_s1 F) (V_A F) _ RNG5 mE (wz (InfBack.ibr_rc res)) (wz (ac_fr F + 256))).
    rewrite unsigned_lit in STKE, SZE, ZPE by (clear - S1a S1b S1c S1d AL; lia).
    (* ---- what inflateBackEnd reads at mE: the state's block (inflateBack keeps it), st's zero shadow ---- *)
    assert (Eb5 : d_blocks d5 = nbI ++ d_blocks d4) by (rewrite ED5; reflexivity).
    assert (ESB : is_self_blk (InfBack.ibr_s res) = is_self_blk ist) by (rewrite RES; reflexivity).
    assert (ZSTE : shz0 psegs mE (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA).
    { unfold shz0, u8ro in ZSTD |- *. eapply LibRepAP.bytes_at_agreeL; [exact ZSTD|]. intros x Hx.
      rewrite repeat_length in Hx.
      assert (XR : ac_fr F / 8 + SHB + 32 <= x < ac_fr F / 8 + SHB + 46).
      { clear - Hx FR32 FBL. rewrite shadow_of_div in Hx. unfold nshz, ZiBackStmtA.ZSTRM_SIZE_BA in Hx.
        rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
        rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
      refine (proj1 (ZPE x _ _ _)).
      - clear - XR FBL AH. unfold SHB in *. Z.div_mod_to_equations. lia.
      - right; right; right. exists (ac_fr F + 8 * (x - (ac_fr F / 8 + SHB))). split.
        + right; right. exists cfk, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk).
          split; [exact INFK8|]. clear - XR VSZK FR32. Z.div_mod_to_equations. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite Z.shiftr_div_pow2 by (clear - XR FBL FR32; unfold SHB in *; Z.div_mod_to_equations; lia).
          change (2 ^ 3) with 8. clear - XR FR32. unfold SHB in *. Z.div_mod_to_equations. lia.
      - intros [Hs|[Hc|[Hw|(bq & blkq & Hbq & Ebq & Hr)]]].
        + unfold LibRepA.fp_strmA in Hs. clear - Hs XR FKK VSZK AH. unfold SHB in *. Z.div_mod_to_equations. lia.
        + unfold ZiBackStmtA.IBC_SIZE_A in Hc. clear - Hc XR FKK VSZK AH. unfold SHB in *. Z.div_mod_to_equations. lia.
        + unfold ZiBackStmtA.WIN_A in Hw. unfold amem_rng, HIGHMEM_LO in WAM. clear - Hw XR WAM FBL AH.
          unfold SHB in *. Z.div_mod_to_equations. lia.
        + pose proof (LibRepAP.bmapA_In _ _ _ _ Ebq) as INBq.
          pose proof (blkA_range AI _ _ _ F LA6 (NLI ++ LBL6) mD blkq HPD
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact INBq)) as (BKq & _ & BTq).
          destruct blkq as [[pbq Abq] nbq]. unfold ab3_addr, ab3_size in Hr, BKq, BTq. cbn [fst snd] in Hr, BKq, BTq.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKq.
          clear - Hr BKq BTq XR FBL AH. unfold SHB in *. Z.div_mod_to_equations. lia. }
    assert (RAE2 : bv_unsigned (wz A_A24_walk.A24_RET_END) mod 2 = 0)
      by (unfold A_A24_walk.A24_RET_END; vm_compute; reflexivity).
    (* ==== inflateBackEnd (IBEW), the whole call ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (IBEW (ac_L F) RNG5 _ sB5 (ac_lb F ++ LA6) (NLI ++ LBL6) (ac_fk F) mE
                   _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FRE fcE (ac_lo F) (ac_fr F + 256) Sst j1E j2E
                   (InfBack.ibr_s res) zr);
        rewrite ?unsigned_lit by (clear - S1a S1b S1c S1d AL; lia);
        lazymatch goal with
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HPE
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact RV14
        | |- LibRepA.lbl_relA _ _ =>
            cbn [d_blocks sd_t]; rewrite Eb5; exact (LibRepAP.lbl_relA_app _ _ _ _ LRn LRL7)
        | |- ZRepA.grant_atA _ _ _ _ _ => cbn [d_blocks sd_t]; rewrite Eb5, ESB; exact GRS
        | |- mem_inv _ _ => exact MIE
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTE
        | |- stk _ _ _ _ => exact STKE
        | |- stk_shz0 _ _ _ _ =>
            unfold stk_shz0 in SZE |- *;
            eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZE];
            unfold ZiBackStmtA.IB_STACK_A, A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK;
            clear - S1a S1b S1c S1d AL AH; lia
        | |- _ = Z_to_bv 64 RATP_A => reflexivity
        | |- bv_unsigned (Z_to_bv 64 _) mod 2 = 0 => exact RAE2
        | |- frm0 _ => exact FRME
        | |- In _ _ =>
            apply atraces_inA; [exact (proj2 VAB)|]; unfold ATRACES_A;
            repeat (first [solve [left; reflexivity] | right])
        | |- rw_cells _ _ _ _ => exact STE
        | |- shz0 _ _ _ _ => exact ZSTE
        | |- amem_rng _ _ => unfold amem_rng, HIGHMEM_LO, SHB, ZiBackStmtA.ZSTRM_SIZE_BA; clear - FKK VSZK; lia
        | |- ZiBackStmtA.in_fake_listA _ _ _ => exact FKP24
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (ac_lo F) _ => exact FSTK5
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (shadow_of (ac_lo F)) _ => exact FSTKS5
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (shadow_of (ac_fr F + 256)) _ => exact RPVS
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (shadow_of _) _ => exact FIMGS5
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (ac_fr F + 256) _ => exact RPV
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ => exact FIMG5
        | |- ?g =>
            first [ solve [ unfold HIGHMEM_LO, A_ibewStmt.IBEW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_STACK,
                              ZiBackStmtA.ZSTRM_SIZE_BA;
                            clear - FBL FR32 A32 ESPn S1a S1b S1c S1d AL AH TOP ALO FKK VSZK;
                            Z.div_mod_to_equations; lia ] ]
        end. }
    cbv beta. intros [[zr9 rce] d9] sB9 RNG9 ms9 PO9.
    cbv beta iota delta [A_ibewStmt.ibew_postA] in PO9.
    destruct PO9 as (FPLE9 & rE0 & rE1 & rE2 & rE3 & rE4 & rE5 & rE6 & rE7 & rE8 & rE9 & rE10 & rE11 & rE12 & rE13 & FR9
                     & fc9 & m9 & -> & FRM9 & RCE & ED9 & HP9 & SO9 & MI9 & RT9 & ST9 & SZ9 & ZP9 & PV9 & ZS9).
    cbn [fst snd]. cbv beta iota.
    rewrite unsigned_lit in ST9, SZ9, ZP9 by (clear - S1a S1b S1c S1d AL; lia).
    exact (inf_back_A_cl F RNG d s T X hv sn st h2 fsv s0 a0 s3 m AOK ESP FP c MC FSV DI ROOM PLP BOK BLE BSK NB0 RV14 LA LBL V REL WF CH SCR HP LR AEF SO PAY CFG IB2 SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1a S1b S1c S1d FBL VLO38 ESPn d1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL WF3 K3 MF3 DI3 A32 ALO ALS AAB AB47 FR32 TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB VF0 VLO VS1 S10 S1H AL AH PD1 PLP1 T1 T2 T3 T4 A1 B1K B1T RSo RIMG AFSZ T13 T23 T33 T43 PLP3 inb d4 RNG4 FPLE4 c4 K34 MF4 DI4 INB4 INBR FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE CSZS lj0 lj1 jc lj2 RST5 NB6 SSH LA6 LBL6 errv6 REL6 WF6 IB16 IB26 IB36 T16 T26 T36 T46 LA06 r1 r2 r3 r4 D2 D3 D4 ELA6 INr4 R4K R4T m7 MI7 CST7 MO7 SCI7 R1T R1K INr1 DFA1 LINB INBB7 WVA PRm7 V7 REL7 WF7 CH7 SCR7 HP7 LR7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 SPC7 MI7' STK7 AUX7 RTC7 SZ07 SW7 SHZV7 GLOB7 VHU7 PEN7 HA7 LX7 LRL7 VB7 VS7 STL7 STH7 SZWI ZST7 BR1 EWBm WBM EN01 EN13 EN34 ist d5 sB5 RNG5 FPLE5 m8 nbI NLI ED5 AN5 IDS5 NDnb LRn HP8 SO8 AEF8 MI8 RT8 ST8 SZ8 ZP8 ZST8 PERMnb WS8 WN8 SN8 Sst BR8 SAP8 DJ67 K78 INFKB KF78 KS78 KFR78 AF7 AF8 SHO8 R08 R18 C8c R28 SCI8 FP5 FSTK5 FSTKS5 FIMG5 FIMGS5 FAKR5 FV5 FVS5 FFR5 FFRS5 RSo5 RIMG5 C32 ZC8 MAPC SHZC AWC SZW8 MAPS8 mC FLC AGC SZC GRC MIC MUC WMC DJC CA0 CA8 CA0C CZC SCIC AFC W488 W64 W80 W536 W248 W248b W176 W176b mD MUD WMD MID CCD FLD N176D RES Et5 Eh5 Ea5 KP8 LX8 TR8 WIN8 INFK8 HPC HPD INr48 DFD4 WIND INBBD GRS WBN ALEN1 ALEN2 ALEN3 BSZ8 BAM BIM B16 pS AS nS EBS ESS ESZ INSb INS8 SBK9 SBT9 DFS9 RTD SHBD UARD ROMD SHT BSZD ZSTD ZCD KSH GSD STKD S8 SHX SZID SWD CTXD BRD ZTI8 WLEN0 WBYTES WLEN LZ INr18 WSZ WAW WAM WIH WRG WRS WWS W16 IBUF HFW HFI HFS NDX DWI DIF SBA INX A1P HLI P29 P30 P31 P32 P33 P34 P35 P36 P62 P65 P66 P67 P73 P74 P75 P76 P100 P101 P105 P106 TB1 TB2 TB3 TB4 TB5 TB6 TB7 SRG SRS SMF0L POK RPV RCP RPVS RCPS INW HLP HLC FKP24 FKC24 SBW BLB mE j1E j2E RCRE HPE MIE RTE STKE SZE ZPE STE WINE CTXE IBOE WLE WBE Eb5 ESB ZSTE rce d9 sB9 RNG9 FPLE9 rE0 rE1 rE2 rE3 rE4 rE5 rE6 rE7 rE8 rE9 rE10 rE11 rE12 rE13 FR9 fc9 m9 FRM9 RCE ED9 HP9 SO9 MI9 RT9 ST9 SZ9 ZP9 PV9 ZS9).
  Qed.

  (**           (    , Qed split): the tail of inf_back_A from its line 3144 on, stated over its context there (a Show dump) *)
  (**           (    , Qed split): the tail of inf_back_A_s4 from its line 3462 on, stated over its context there (a Show dump) *)
  Lemma inf_back_A_r9 :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (hv sn st h2 : word),
    forall (fsv : list cell),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (FSV : cells_size fsv = 104%nat),
    let X4 : ascrA := X in
    forall (LBS : list byte),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < Z.of_nat (length (d_prog d))),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (RV14 : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (FRM : frm0 fc),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (pb : aptrA),
    forall (Ab nb : Z),
    forall (EBUF : ac_buf F = (pb, Ab, nb)),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + Z.of_nat (length (d_cfg d)) <= ac_pay F),
    forall (IB3 : ac_pay F + Z.of_nat (length (d_prog d)) <= Ab + nb),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (AOKS : actx_siteA F),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (FIMGS : ExecF.rng RNG (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = Z.of_nat (length (d_prog d))),
    forall (E3 : mv_pc c = d_pc d),
    forall (E4 : mv_op_off c = d_op_off d),
    forall (E5 : mv_frame_end c = d_fe d),
    forall (Erest : mv_cfg c = ac_cfg F ∧ mv_cfg_len c = Z.of_nat (length (d_cfg d)) ∧ mv_repeats c = d_repeats d ∧ mv_terse c = zb (d_terse d) ∧ mv_step_max c = d_step_max d ∧ mv_budget c = d_budget d ∧ mv_steps c = d_steps d ∧ mv_n_ok c = d_n_ok d ∧ mv_n_liberr c = d_n_liberr d ∧ mv_n_skip c = d_n_skip d ∧ mv_saw_liberr c = zb (d_saw_liberr d) ∧ mv_last_rc c = d_last_rc d ∧ mv_n_chk c = d_n_chk d ∧ mv_n_fail c = d_n_fail d ∧ mv_failed c = zb (d_failed d) ∧ mv_alloc_base c = d_alloc_base d ∧ mv_out_bytes c = d_out_bytes d ∧ mv_out_written c = d_out_written d ∧ mv_digest c = d_digest d ∧ mv_rng c = d_rng d ∧ mv_live c = d_live d ∧ hs_rel hp (d_h d) (mv_h c) ∧ mv_bits c = d_bits d ∧ mv_nbits c = d_nbits d),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (S1a : ac_lo F + (131072 - 704) <= ac_s1 F),
    forall (S1b : ac_s1 F + 704 <= 2 ^ 47),
    forall (S1c : ATOP + 4096 <= ac_lo F),
    forall (S1d : 0 <= ac_s1 F),
    forall (FBL : 6529024 <= ac_fr F ∧ ac_fr F + 1128 <= ATOP),
    forall (VLO38 : V_A F + 648 <= ac_lo F),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (b1 : Z),
    forall (d1 : DS),
    forall (EU1 : u8DA d = (b1, d1)),
    forall (UB1 : b1 = u8_val c (to_bytes (d_prog d))),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeepA d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (PC1 : d_pc d1 <= d_fe d1),
    forall (kf : bool),
    forall (d3 : DS),
    forall (EFL : flagD d1 = (kf, d3)),
    forall (KFV : Z.b2z kf = flag_val c1 P),
    let c3 : vmc := flag_vmc c1 P in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (K3 : dkeepA d1 d3),
    forall (MF3 : mf 0 d1 d3),
    forall (DI3 : dinv d3),
    forall (m1 : mem),
    forall (MI1 : mem_inv psegs m1),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (pb, Ab, nb) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (cfk : Z),
    forall (INFK : In (FKB24 cfk F) (ac_fk F)),
    forall (VSZK : 480 + 648 <= AFake_iface.fk_fsize cfk),
    forall (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : amem_rng (V_A F) A_V_SIZE),
    forall (VIM : 6529024 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (BK : ABase.ablk Ab (Ab + nb)),
    forall (BS : 1 <= nb),
    forall (BT : Ab + nb <= ATOP),
    forall (INBL : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := Ab; ABase.ab_size := nb |} (LBa F LA LBL)),
    forall (RPG : Ab <= ac_pay F → ac_pay F + Z.of_nat (length (d_prog d)) <= Ab + nb → 0 < Z.of_nat (length (d_prog d)) → ExecF.rng RNG (ac_pay F) (Z.of_nat (length (d_prog d))) ∧ ExecF.rng RNG (shadow_of (ac_pay F)) (Z.of_nat (nshz (ac_pay F) (Z.of_nat (length (d_prog d)))))),
    forall (VF0 : 0 <= ac_fr F),
    forall (VLO : V_A F + 648 <= ac_lo F),
    forall (VS1 : V_A F + 648 <= ac_s1 F),
    forall (S10 : 0 <= ac_s1 F),
    forall (S1H : ac_s1 F + 704 <= 2 ^ 64),
    forall (m2 : mem),
    forall (y10 y12 y13 : word),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (PD1 : to_bytes (d_prog d1) = P),
    forall (PLP1 : 0 < zlength (d_prog d1)),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (T1 : zt_in_ok (d_t d1) = true),
    forall (T2 : zt_out_ok (d_t d1) = true),
    forall (T3 : zt_dict_ok (d_t d1) = true),
    forall (T4 : zt_win_ok (d_t d1) = true),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 j3 : list byte),
    forall (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SCO : rw_cells psegs m2 AddrA.d_sc_out [C8 (wz (A2 + 16))]),
    forall (SCD : rw_cells psegs m2 AddrA.d_sc_dict [C8 (wz (A3 + 16))]),
    forall (SCW : rw_cells psegs m2 AddrA.d_sc_win [C8 (wz (A4 + 16))]),
    forall (J1 : rw_cells psegs m2 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
    forall (J2 : rw_cells psegs m2 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
    forall (J3 : rw_cells psegs m2 (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
    forall (IN1 : In (p1, A1, 8208) LA2),
    forall (B1K : 6529024 <= A1 ∧ A1 + 8208 <= 2147446784 ∨ 17594333495296 <= A1 ∧ A1 + 8208 <= ATOP),
    forall (B1T : A1 + 8208 <= ATOP),
    forall (RSo : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG (ac_s1 F + o) 8),
    forall (RIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (AFSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 hv sn st h2 fsv)) = 704),
    forall (AFLO2 : rw_cells psegs m2 (ac_s1 F) (map (λ z : Z, C8 (wz z)) [at_j0 T; at_j8 T; at_j16 T; ac_fr F + 576; ac_fr F + 408; shadow_of (ac_fr F) + 60; ac_fr F; ac_fr F; ac_fr F + 400; ac_fr F + 96; ac_fr F + 256; ac_fr F + 224; ac_fr F + 208; ac_fr F + 64; ax_112 X4; ax_120 X4; ax_128 X4; ax_136 X4; ax_144 X4; ax_152 X4; ax_160 X4; ax_168 X4; ax_176 X4; AddrA.p_target_run__394; ac_fr F + A_V_OFF + 208; ac_fr F + 192; ac_fr F + 32; ac_fr F + 240; ac_fr F + 144; ac_fr F + 128; ac_fr F + 176; ax_248 X4; at_f256 T; 18446744073709551616 - 4194177; ac_fr F + A_V_OFF + 16; at_repeats T; 18446744073709551616 - 4177905; 18446744073709551616 - 4186097; 16400; at_step_max T; at_terse T; at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T; AddrA.d_ihdr; ac_fr F + 568; 8208; ac_fr F + 1264; 32784; ac_fr F + 584; ax_424 X4; AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c; SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c; at_rep T; AddrA.p_target_run__514; ac_fr F + A_V_OFF + 176; ac_fr F + 560; 18446744073709551616 - 4194305; ac_fr F + 160; fnv_prime; fnv_basis; at_j544 T; at_j552 T; ac_fr F])),
    forall (NB1 : mv_nbits c1 = 0),
    forall (m3 : mem),
    forall (y12' : word),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (T13 : zt_in_ok (d_t d3) = true),
    forall (T23 : zt_out_ok (d_t d3) = true),
    forall (T33 : zt_dict_ok (d_t d3) = true),
    forall (T43 : zt_win_ok (d_t d3) = true),
    forall (LA03 : list ablk3),
    forall (q1 q2 q3 q4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (k1 k2 k3 : list byte),
    forall (ELA3 : LA3 = LA03 ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, B2, 16400); (q1, B1, 8208)]),
    forall (SCO3 : rw_cells psegs m3 AddrA.d_sc_out [C8 (wz (B2 + 16))]),
    forall (SCD3 : rw_cells psegs m3 AddrA.d_sc_dict [C8 (wz (B3 + 16))]),
    forall (SCW3 : rw_cells psegs m3 AddrA.d_sc_win [C8 (wz (B4 + 16))]),
    forall (K13 : rw_cells psegs m3 (B1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) k1]),
    forall (K23 : rw_cells psegs m3 (B2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) k2]),
    forall (K33 : rw_cells psegs m3 (B3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) k3]),
    forall (INq1 : In (q1, B1, 8208) LA3),
    forall (INq4 : In (q4, B4, 32784) LA3),
    forall (Q1K : 6529024 <= B1 ∧ B1 + 8208 <= 2147446784 ∨ 17594333495296 <= B1 ∧ B1 + 8208 <= ATOP),
    forall (Q1T : B1 + 8208 <= ATOP),
    forall (Q4K : 6529024 <= B4 ∧ B4 + 32784 <= 2147446784 ∨ 17594333495296 <= B4 ∧ B4 + 32784 <= ATOP),
    forall (Q4T : B4 + 32784 <= ATOP),
    forall (AFLO3 : rw_cells psegs m3 (ac_s1 F) (map (λ z : Z, C8 (wz z)) [at_j0 T; at_j8 T; at_j16 T; ac_fr F + 576; ac_fr F + 408; shadow_of (ac_fr F) + 60; ac_fr F; ac_fr F; ac_fr F + 400; ac_fr F + 96; ac_fr F + 256; ac_fr F + 224; ac_fr F + 208; ac_fr F + 64; ax_112 X4; ax_120 X4; ax_128 X4; ax_136 X4; ax_144 X4; ax_152 X4; ax_160 X4; ax_168 X4; ax_176 X4; AddrA.p_target_run__394; ac_fr F + A_V_OFF + 208; ac_fr F + 192; ac_fr F + 32; ac_fr F + 240; ac_fr F + 144; ac_fr F + 128; ac_fr F + 176; ax_248 X4; at_f256 T; 18446744073709551616 - 4194177; ac_fr F + A_V_OFF + 16; at_repeats T; 18446744073709551616 - 4177905; 18446744073709551616 - 4186097; 16400; at_step_max T; at_terse T; at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T; AddrA.d_ihdr; ac_fr F + 568; 8208; ac_fr F + 1264; 32784; ac_fr F + 584; ax_424 X4; AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c; SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c; at_rep T; AddrA.p_target_run__514; ac_fr F + A_V_OFF + 176; ac_fr F + 560; 18446744073709551616 - 4194305; ac_fr F + 160; fnv_prime; fnv_basis; at_j544 T; at_j552 T; ac_fr F])),
    let m4 : mem := m3 in
    forall (SCB : AddrA.d_sc_in + 8 <= 6529024),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (PLP3 : 0 < zlength (d_prog d3)),
    forall (inb : list Z),
    forall (d4 : DS),
    forall (RNG4 : footprint),
    forall (FPLE4 : ITreeAU2.fp_le RNG RNG4),
    forall (u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 : word),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m5 : mem),
    forall (c4 : vmc),
    forall (FRM4 : frm0 fc4),
    forall (EH4 : mv_h c4 = mv_h c3),
    forall (EA4 : mv_arena c4 = mv_arena c3),
    forall (K34 : dkeepA d3 d4),
    forall (MF4 : A_ksiteS.mfA 0 d3 d4),
    forall (DI4 : dinv d4),
    forall (INB4 : zlength inb <= Z.of_N (A_stageSo.scr_capA 0)),
    forall (INBR : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (INBB : bytes_at psegs m5 (A1 + 16) (to_bytes inb)),
    forall (FP4 : fpA F RNG4),
    forall (FSTK4 : ExecF.rng RNG4 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS4 : ExecF.rng RNG4 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FIMGS4 : ExecF.rng RNG4 (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR4 : AFake_iface.afake_rng (ac_L F) RNG4),
    forall (FV4 : ExecF.rng RNG4 (V_A F) A_V_SIZE),
    forall (FVS4 : ExecF.rng RNG4 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR4 : ExecF.rng RNG4 (ac_fr F) 2048),
    forall (FFRS4 : ExecF.rng RNG4 (shadow_of (ac_fr F)) 256),
    forall (RSo4 : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG4 (ac_s1 F + o) 8),
    forall (RIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FKK : 6529024 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= 2147446784 ∨ 17594333495296 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= ATOP),
    forall (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB),
    forall (VE : V_A F = ac_fr F + 480),
    forall (CSZL : Z.of_nat (cells_size [CB A_FK_LOCSZ LBS]) = 448),
    forall (CSZS : Z.of_nat (cells_size A_A24_sh.ib24_shcells_open) = 56),
    forall (lj0 jst lj1 jc lj2 : list byte),
    forall (ZC5 : shz0 psegs m5 (ac_fr F + 400) 48),
    forall (RST5 : ExecF.rng RNG4 (ac_fr F + 256) 112),
    forall (w0 w1 w2 b1' b2' b3' b4' b5' b6' b7' w3 w4 w5 w6 : word),
    forall (m6 : mem),
    forall (SZ6 : stk_shz0 psegs m6 (ac_s1 F) 4096),
    forall (MI6 : mem_inv psegs m6),
    let W56 : list (Z * Z) := [(ac_fr F + 256, ac_fr F + 256 + 112); (ac_s1 F - 4096, ac_s1 F - 4096 + 4096); (shadow_of (ac_s1 F - 4096), shadow_of (ac_s1 F - 4096) + 512)] in
    forall (NB6 : Z.of_nat (nshz (ac_s1 F - 4096) 4096) = 512),
    forall (SSH : shadow_of (ac_s1 F - 4096) = (ac_s1 F - 4096) / 8 + SHB),
    forall (DJ56 : ∀ A n : Z, A + n <= ac_fr F + 256 ∨ ac_fr F + 256 + 112 <= A → A + n <= ac_s1 F - 4096 ∨ ac_s1 F - 4096 + 4096 <= A → A + n <= shadow_of (ac_s1 F - 4096) ∨ shadow_of (ac_s1 F - 4096) + 512 <= A → disjoint_from W56 A n),
    forall (WA56 : warmLA F W56 []),
    forall (BF5 : ∀ b : ablk3, In b (ac_lb F ++ LA4 ++ LBL4) → (ab3_addr b + ab3_size b <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= ab3_addr b) ∧ (6529024 <= ab3_addr b ∧ ab3_addr b + ab3_size b <= 2147446784 ∨ 17594333495296 <= ab3_addr b ∧ ab3_addr b + ab3_size b <= ATOP) ∧ 1 <= ab3_size b),
    forall (ST6F : stk psegs m6 (ac_lo F) (ac_sp F)),
    forall (SO6 : stdout_file m6 (psa_so s)),
    forall (SZ6F : stk_shz0 psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SCR6 : scratch_okA m6 d4 LA4),
    forall (V6 : VAT psegs m6 (V_A F) c4),
    forall (MC6 : MemInvAc LIB hp AI glob_shzA F RNG4 d4 s m6 c4),
    forall (R06 : rw_cells psegs m6 (ac_fr F + 32) [CB 224 lj0]),
    forall (R16 : rw_cells psegs m6 (ac_fr F + 368) [CB 32 lj1]),
    forall (C6c : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]),
    forall (R26 : rw_cells psegs m6 (ac_fr F + 448) [CB 32 lj2]),
    forall (SHO6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (ZST6 : shz0 psegs m6 (ac_fr F + 256) 112),
    forall (AF6 : aframeA F T X4 hv sn st h2 fsv m6),
    forall (LA6 LBL6 : list ablk3),
    forall (errv6 : word),
    forall (MO6 : MemInvAo LIB hp AI glob_shzA F RNG4 d4 s m6 c4 LA6 LBL6 errv6),
    forall (V6' : VAT psegs m6 (V_A F) c4),
    forall (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF6 : vm_wf d4),
    forall (CH6 : arena_chain psegs m6 (mv_arena c4) (d_arena d4) LA6),
    forall (SCR6' : scratch_okA m6 d4 LA6),
    forall (HP6 : AHEAPa (ac_L F) RNG4 (psa_m s) (LBa F LA6 LBL6) m6),
    forall (LR6 : LIB m6 d4 (pws c4) LA6 LBL6),
    forall (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 d4),
    forall (SO6' : stdout_file m6 (psa_so s)),
    forall (PAY6 : bytes_at psegs m6 (ac_pay F) (to_bytes (d_prog d4))),
    forall (CFG6 : bytes_at psegs m6 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB16 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB36 : ac_pay F + zlength (d_prog d4) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR6 : rw_cells psegs m6 RERRNO_A [C4 errv6]),
    forall (SPC6 : astdout_ptr_cells m6),
    forall (MI6' : mem_inv psegs m6),
    forall (STK6 : stk psegs m6 (ac_lo F) (ac_sp F)),
    forall (AUX6 : rauxv_okA m6 (ac_ab F)),
    forall (RTC6 : RtCellsA.rt_cellsA m6),
    forall (SZ06 : stk_shz0 psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SW6 : stk_shw psegs m6 (ac_sp F) ARM_STACK_A),
    forall (SHZV6 : shz0 psegs m6 (V_A F) A_V_SIZE),
    forall (GLOB6 : glob_shzA m6),
    forall (VHU6 : vhull_okA RNG4 m6 (V_A F)),
    forall (PEN6 : PenvA.penvA RNG4 m6),
    forall (FAR6 : rw_cells psegs m6 AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]),
    forall (T16 : zt_in_ok (d_t d4) = true),
    forall (T26 : zt_out_ok (d_t d4) = true),
    forall (T36 : zt_dict_ok (d_t d4) = true),
    forall (T46 : zt_win_ok (d_t d4) = true),
    forall (LA06 : list ablk3),
    forall (r1 r2 r3 r4 : aptrA),
    forall (D1 D2 D3 D4 : Z),
    forall (n1 n2 n3 : list byte),
    forall (ELA6 : LA6 = LA06 ++ [(r4, D4, 32784); (r3, D3, 32784); (r2, D2, 16400); (r1, D1, 8208)]),
    forall (SCO6 : rw_cells psegs m6 AddrA.d_sc_out [C8 (wz (D2 + 16))]),
    forall (SCD6 : rw_cells psegs m6 AddrA.d_sc_dict [C8 (wz (D3 + 16))]),
    forall (SCW6 : rw_cells psegs m6 AddrA.d_sc_win [C8 (wz (D4 + 16))]),
    forall (N16 : rw_cells psegs m6 (D1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) n1]),
    forall (N26 : rw_cells psegs m6 (D2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) n2]),
    forall (N36 : rw_cells psegs m6 (D3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) n3]),
    forall (INr4 : In (r4, D4, 32784) LA6),
    forall (R4K : 6529024 <= D4 ∧ D4 + 32784 <= 2147446784 ∨ 17594333495296 <= D4 ∧ D4 + 32784 <= ATOP),
    forall (R4T : D4 + 32784 <= ATOP),
    forall (C184 : rw_cells psegs m6 (ac_s1 F + 184) [C8 (wz AddrA.p_target_run__394)]),
    forall (C448' : rw_cells psegs m6 (ac_s1 F + 448) [C8 (wz AddrA.p_target_run__52c)]),
    forall (CST6 : rw_cells psegs m6 (ac_fr F + 256) [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (m7 : mem),
    forall (MU67 : munch [(ac_fr F + 256 + 64, ac_fr F + 256 + 80)] m6 m7),
    forall (WM67 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (CST7 : rw_cells psegs m7 (ac_fr F + 256) [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz AddrA.f_fa_zalloc_hook); C8 (wz AddrA.f_fa_zfree_hook); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]),
    forall (MO7 : MemInvAo LIB hp AI glob_shzA F RNG4 d4 s m7 c4 LA6 LBL6 errv6),
    forall (PR67 : presFA AI F (winArmA F) m6 m7),
    forall (SCI7 : rw_cells psegs m7 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (INr1 : In (r1, D1, 8208) LA6),
    forall (R1K : ABase.ablk D1 (D1 + 8208)),
    forall (R1T : D1 + 8208 <= ATOP),
    forall (ED1 : D1 = A1),
    forall (DFA1 : A1 + 8208 <= ac_fr F ∨ ac_fr F + AFake_iface.fk_fsize cfk <= A1),
    forall (LINB : Z.of_nat (length (to_bytes inb)) <= 8192),
    forall (INBB7 : bytes_at psegs m7 (A1 + 16) (to_bytes inb)),
    forall (WVA : ∀ a : Z, winVA F a → winArmA F a),
    forall (PRm7 : presFA AI F (winArmA F) m m7),
    ExecF.evtF psegs RNG4 (λ ms' : machine_state, ImplA.implMDA RNG4 ((r <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, InfBack.inflateBackInit_m hk zstrm0 (8 + Z.of_N (Z.to_N b1 mod 8)) false);; match r with | (Some st0, z1, rc0) => if negb (rc0 =? Z_OK) then znote psa_so set_so_psa (DslBytes.s "inf_back init wb=" ++ sdecZ (8 + Z.of_N (Z.to_N b1 mod 8)) ++ DslBytes.s " rc=" ++ sdecZ rc0 ++ nl);;; ret DSL_LIBERR else t7 <- tget;; tput (zt_set_win t7 (InfBack.ibr_win (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)))));;; ' (_, rce) <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)))) z1);; znote psa_so set_so_psa (DslBytes.s "inf_back wb=" ++ sdecZ (8 + Z.of_N (Z.to_N b1 mod 8)) ++ DslBytes.s " in=" ++ udecZ (Z.of_nat (length (inb, d4).1)) ++ DslBytes.s " pre=" ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s " rc=" ++ sdecZ (InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)))) ++ DslBytes.s " end=" ++ sdecZ rce ++ nl);;; znote psa_so set_so_psa (DslBytes.s "  outn=" ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ DslBytes.s " calls=" ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ DslBytes.s " stopped=" ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ DslBytes.s " h=" ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ nl);;; ret (if InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))) =? Z_STREAM_END then DSL_OK else DSL_LIBERR) | (None, _, rc0) => znote psa_so set_so_psa (DslBytes.s "inf_back init wb=" ++ sdecZ (8 + Z.of_N (Z.to_N b1 mod 8)) ++ DslBytes.s " rc=" ++ sdecZ rc0 ++ nl);;; ret DSL_LIBERR end) (inb, d4).2) s (λ (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms'0 : machine_state), A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 24 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms'0) ms') (MS (mkR (wz A_A24_walk.A24_RET_INIT) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) w0 w1 w2 s0 (wz (ac_s1 F)) (wz (ac_fr F + 256)) (wz (Z.land (u8_val c P) 7 + 8)) (wz (D4 + 16)) (wz A_A24_walk.A24_VERSION) (wz 112) b5' b6' b7' (wz (Z.land (u8_val c P) 7 + 8)) (wz (Z.of_N 24)) (wz (u8_val c1 P)) (wz (ac_fr F + 256)) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (zlength inb)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) w3 w4 w5 w6) FR4 (wz AddrA.f_inflateBackInit_) fc4 None m7 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV X4 LBS DI ROOM PLP BOK BLE BSK NB0 RV14 FRM LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG pb Ab nb EBUF IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1a S1b S1c S1d FBL VLO38 ESPn b1 d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL KFV c3 REL3 WF3 K3 MF3 DI3 m1 MI1 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB BK BS BT INBL RPG VF0 VLO VS1 S10 S1H m2 y10 y12 y13 AL AH PD1 PLP1 LA2 LBL2 errv2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCO SCD SCW J1 J2 J3 IN1 B1K B1T RSo RIMG AFSZ AFLO2 NB1 m3 y12' LA3 LBL3 errv3 T13 T23 T33 T43 LA03 q1 q2 q3 q4 B1 B2 B3 B4 k1 k2 k3 ELA3 SCO3 SCD3 SCW3 K13 K23 K33 INq1 INq4 Q1K Q1T Q4K Q4T AFLO3 m4 SCB LA4 LBL4 errv4 PLP3 inb d4 RNG4 FPLE4 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR4 fc4 m5 c4 FRM4 EH4 EA4 K34 MF4 DI4 INB4 INBR INBB FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE CSZL CSZS lj0 jst lj1 jc lj2 ZC5 RST5 w0 w1 w2 b1' b2' b3' b4' b5' b6' b7' w3 w4 w5 w6 m6 SZ6 MI6 W56 NB6 SSH DJ56 WA56 BF5 ST6F SO6 SZ6F SCR6 V6 MC6 R06 R16 C6c R26 SHO6 ZST6 AF6 LA6 LBL6 errv6 MO6 V6' REL6 WF6 CH6 SCR6' HP6 LR6 AEF6 SO6' PAY6 CFG6 IB16 IB26 IB36 ERR6 SPC6 MI6' STK6 AUX6 RTC6 SZ06 SW6 SHZV6 GLOB6 VHU6 PEN6 FAR6 T16 T26 T36 T46 LA06 r1 r2 r3 r4 D1 D2 D3 D4 n1 n2 n3 ELA6 SCO6 SCD6 SCW6 N16 N26 N36 INr4 R4K R4T C184 C448' CST6 m7 MU67 WM67 MI7 CST7 MO7 PR67 SCI7 INr1 R1K R1T ED1 DFA1 LINB INBB7 WVA PRm7.
    (* ==== r9: inflateBackInit_ (IBIW, the whole call); its premises at m7 ==== *)
    pose proof MO7 as (V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7
                       & SPC7 & MI7' & STK7 & AUX7 & RTC7 & SZ07 & SW7 & SHZV7 & GLOB7 & VHU7 & PEN7).
    fold (LBa F LA6 LBL6) in HP7.
    pose proof LR7 as (HA7 & LX7). pose proof LX7 as (_ & _ & LRL7 & _).
    pose proof (VERS m7 MI7 GLOB7) as (VB7 & VS7).
    destruct (stk_split psegs m7 (ac_lo F) (ac_s1 F) (ac_sp F) STK7 ltac:(first [ (clear - S1a S1b S1c S1d AL AH ALO ESPn; lia) | lia ])) as [STL7 STH7].
    assert (SZWI : stk_shz0 psegs m7 (ac_s1 F) A_ibiwStmt.IBIW_STACK_A).
    { unfold stk_shz0 in *. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZ07];
        unfold ARM_STACK_A, A_ibiwStmt.IBIW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK;
        first [ (clear - S1a S1b S1c S1d AL AH ALO ESPn A32; lia) | (unfold ARM_STACK_A in *; lia) ]. }
    assert (ZST7 : shz0 psegs m7 (ac_fr F + 256) ZiBackStmtA.ZSTRM_SIZE_BA).
    { unfold ZiBackStmtA.ZSTRM_SIZE_BA. unfold shz0, u8ro in ZST6 |- *. eapply bytes_at_transport; [exact ZST6| exact MU67|].
      rewrite repeat_length. cbn [disjoint_from]. split; [| exact I].
      (unfold nshz, shadow_of, SHB; rewrite ?Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8;
       rewrite ?Z2Nat.id by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
       clear - FR32 FBL FKK VSZK; Z.div_mod_to_equations; lia). }
    (* the model's window bits as the machine's: 8 + (the first byte mod 8) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp.U_u8.u8_val_range c P) as BR1.
    assert (EWB : 8 + Z.of_N (Z.to_N b1 mod 8) = 8 + u8_val c P mod 8).
    { rewrite UB1. change (to_bytes (d_prog d)) with P. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. }
    assert (EWBm : Z.land (u8_val c P) 7 + 8 = 8 + u8_val c P mod 8)
      by (rewrite ASegKitA.land7_mod8A by lia; lia).
    rewrite EWB. rewrite EWBm.
    pose proof (Z.mod_pos_bound (u8_val c P) 8 ltac:(lia)) as WBM.
    pose proof K1 as (_ & _ & _ & _ & _ & _ & _ & _ & EN01 & _).
    pose proof K3 as (_ & _ & _ & _ & _ & _ & _ & _ & EN13 & _).
    pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & EN34 & _).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    (* ==== r <- zliftD inflateBackInit_ (IBIW) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (IBIW (ac_L F) RNG4 d4 s (ac_lb F ++ LA6) LBL6 (ac_fk F) m7) with (lo := ac_lo F);
        lazymatch goal with
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP7
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact RV14
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
        | |- LibRepA.lbl_relA _ _ => exact LRL7
        | |- aef_cells _ _ _ _ _ => exact AEF7
        | |- 0 <= d_sched32 _ < _ => exact (vw_sched32 _ WF7)
        | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ WF7) as VWA7; first [ (clear - VWA7; lia) | (lia) ]
        | |- d_alloc_n _ + 1 < _ => rewrite EN34, EN13, EN01; first [ (clear - RM2; unfold ARM_TICKS_MAX in *; lia) | (unfold ARM_TICKS_MAX in *; lia) ]
        | |- Forall _ (d_cfg _) => exact (vw_cfg _ WF7)
        | |- ids_ok _ _ => exact (di_ids _ DI4)
        | |- mem_inv _ _ => exact MI7
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RTC7
        | |- stk _ _ _ _ => rewrite unsigned_lit by (clear - S1a S1b S1c S1d AL AH; lia); exact STL7
        | |- ATOP + 4096 <= _ => exact ALO
        | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; first [ (clear - S1a S1b S1c S1d AL AH ALO FBL FKK VSZK; lia) | (lia) ]
        | |- _ + A_ibiwStmt.IBIW_STACK_A <= _ =>
            rewrite unsigned_lit by (clear - S1a S1b S1c S1d AL AH; lia);
            unfold A_ibiwStmt.IBIW_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK; first [ (clear - S1a S1b S1c S1d AL AH ALO ESPn A32; lia) | (lia) ]
        | |- bv_unsigned _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top _ =>
            rewrite unsigned_lit by (clear - S1a S1b S1c S1d AL AH; lia); first [ (clear - S1a S1b S1c S1d AL AH ALO ESPn TOP; lia) | (lia) ]
        | |- bv_unsigned (Z_to_bv 64 (ac_s1 F)) mod 16 = 0 =>
            rewrite unsigned_lit by (clear - S1a S1b S1c S1d AL AH; lia); clear - A32 ESPn; Z.div_mod_to_equations; lia
        | |- bv_unsigned (Z_to_bv 64 _) mod 2 = 0 => unfold A_A24_walk.A24_RET_INIT; vm_compute; reflexivity
        | |- stk_shz0 _ _ _ _ => rewrite unsigned_lit by (clear - S1a S1b S1c S1d AL AH; lia); exact SZWI
        | |- _ = Z_to_bv 64 RATP_A => reflexivity
        | |- frm0 _ => exact FRM4
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; _] _ =>
            apply atraces_inA; [exact (proj2 VAB)| unfold ATRACES_A; left; reflexivity]
        | |- In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] _ => exact UZ1
        | |- bytes_at _ _ _ _ => exact VB7
        | |- exists _, _ => exact VS7
        | |- rw_cells _ _ _ _ => exact CST7
        | |- shz0 _ _ _ _ => exact ZST7
        | |- amem_rng _ _ => unfold amem_rng, HIGHMEM_LO, SHB, ZiBackStmtA.ZSTRM_SIZE_BA; clear - FKK VSZK; lia
        | |- ZiBackStmtA.in_fake_listA _ _ _ =>
            exists cfk, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk);
            split; [exact INFK| unfold ZiBackStmtA.ZSTRM_SIZE_BA; first [ (clear - VSZK; lia) | (lia) ]]
        | |- _ \/ _ => left; unfold ZiBackStmtA.ZSTRM_SIZE_BA; first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK; lia) | (lia) ]
        | |- _ mod 8 = 0 => clear - FR32; Z.div_mod_to_equations; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (shadow_of (ac_fr F + 256)) _ =>
            eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS4| |];
            unfold ZiBackStmtA.ZSTRM_SIZE_BA, nshz; rewrite !shadow_of_div; rewrite ?Z.shiftr_div_pow2 by (clear; lia);
            change (2 ^ 3) with 8; rewrite ?Z2Nat.id by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
            clear - FR32 FBL; Z.div_mod_to_equations; lia
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ (ac_fr F + 256) _ => exact RST5
        | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng _ _ _ =>
            first [exact FSTK4| exact FSTKS4| exact FIMG4| exact FIMGS4]
        | |- ?g => first [ solve [clear - WBM; lia] | solve [clear - R4K R4T AL AH; lia] | solve [clear - S1a S1b S1c S1d AL AH ALO FBL FKK VSZK FR32 A32 ESPn; lia] | solve [lia] ]
        end. }
    cbv beta. intros [[[os zr] rcv] d5] sB5 RNG5 ms5 PO.
    cbv beta iota delta [A_ibiwStmt.ibiw_postA] in PO.
    destruct PO as (FPLE5 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR5 & fc5
                    & m8 & nbI & NLI & -> & FRM5 & ED5 & AN5 & IDS5 & NDnb & LRn & HP8 & SO8 & AEF8 & MI8 & RT8 & ST8 & SZ8 & ZP8
                    & ZST8 & RCR & OS).
    cbn [fst snd]. cbv beta iota.
    rewrite unsigned_lit in ST8, SZ8, ZP8 by lia.
    rewrite <- app_assoc in ZP8. fold (LBa F LA6 LBL6) in ZP8.
    (* ---- what the note and the exit read, carried m6 -> m8 ---- *)
    assert (DJ67 : forall A0 n0, (A0 + n0 <= ac_fr F + 256 + 64 \/ ac_fr F + 256 + 80 <= A0) ->
                     disjoint_from [(ac_fr F + 256 + 64, ac_fr F + 256 + 80)] A0 n0)
      by (intros A0 n0 H; cbn [disjoint_from]; split; [lia| exact I]).
    assert (K78 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA6 LBL6) (ac_s1 F) a ->
                  ~ (ac_fr F + 256 <= a < ac_fr F + 368) -> ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA a ->
                  m8 (Mem.wa a) = m7 (Mem.wa a)).
    { intros a Ha HC H1 H2. refine (proj1 (ZP8 a Ha HC _)). intros [Hs|Hh]; [apply H1; unfold LibRepA.fp_strmA in Hs; lia| exact (H2 Hh)]. }
    assert (INFKB : In (FKB24 cfk F) (LBa F LA6 LBL6)) by (apply In_LBa_fk; exact INFK).
    (* a fake-frame address (a local or the frame's own words): client, not st, not a hook counter *)
    assert (KF78 : forall a, ac_fr F <= a < ac_fr F + 480 -> ~ (ac_fr F + 256 <= a < ac_fr F + 368) ->
                   m8 (Mem.wa a) = m7 (Mem.wa a)).
    { intros a Ha Hs. apply K78; [clear - Ha FKK VSZK AH; lia| | exact Hs|].
      - right; right; left. exists (FKB24 cfk F). split; [exact INFKB| cbn; clear - Ha VSZK; lia].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. clear - Ha FKK. lia. }
    (* a fake-frame shadow byte: client (the shadow of a fake block), not st, not a hook counter *)
    assert (KS78 : forall a, shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 -> m8 (Mem.wa a) = m7 (Mem.wa a)).
    { intros a Ha. rewrite SHF in Ha. unfold SHB in Ha. apply K78.
      - clear - Ha FKK VSZK AH. Z.div_mod_to_equations. lia.
      - right; right; right. exists (ac_fr F + 8 * (a - (ac_fr F / 8 + 2147450880))). split.
        + right; right. exists cfk, (ac_fr F), (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk).
          split; [exact INFKB|]. clear - Ha VSZK FR32. Z.div_mod_to_equations. lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite Z.shiftr_div_pow2 by (clear - Ha FKK FR32; Z.div_mod_to_equations; lia). change (2 ^ 3) with 8.
          clear - Ha FR32. Z.div_mod_to_equations. lia.
      - clear - Ha FKK VSZK. Z.div_mod_to_equations. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. clear - Ha FKK.
        Z.div_mod_to_equations. lia. }
    (* the frame: the stack above sp is client *)
    assert (KFR78 : forall a, ac_s1 F <= a < ac_s1 F + 704 -> m8 (Mem.wa a) = m7 (Mem.wa a)).
    { intros a Ha. apply K78; [clear - Ha S1b S1d; lia| left; clear - Ha S1b; lia| clear - Ha FKK VSZK S1a S1c; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. clear - Ha S1a S1c AL. lia. }
    assert (AF7 : aframeA F T X4 hv sn st h2 fsv m7).
    { apply (AFrameWA.aframe_keepA F T X4 hv sn st h2 fsv _ m6 m7 FSV AF6 MU67 WM67). apply DJ67. right.
      first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK; lia) | lia ]. }
    assert (AF8 : aframeA F T X4 hv sn st h2 fsv m8).
    { pose proof AF7 as AF7c. unfold aframeA in AF7c |- *.
      eapply A_hsiteA.rw_cells_agreeA; [exact AF7c|]. intros a Ha.
      rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X4 hv sn st h2 fsv FSV) in Ha. apply KFR78. lia. }
    assert (SHO8 : rw_cells psegs m8 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { assert (SHO7 : rw_cells psegs m7 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
      { eapply rw_cells_transport; [exact SHO6| exact MU67| exact WM67|]. rewrite CSZS. apply DJ67.
        rewrite SHF. unfold SHB. clear - FKK VSZK. Z.div_mod_to_equations. lia. }
      eapply A_hsiteA.rw_cells_agreeA; [exact SHO7|]. intros a Ha. rewrite CSZS in Ha. apply KS78. lia. }
    assert (RL8 : forall A0 n0 j, ac_fr F + 32 <= A0 -> A0 + Z.of_nat n0 <= ac_fr F + 480 ->
                   (A0 + Z.of_nat n0 <= ac_fr F + 256 \/ ac_fr F + 368 <= A0) ->
                   rw_cells psegs m6 A0 [CB n0 j] -> rw_cells psegs m8 A0 [CB n0 j]).
    { intros A0 n0 j H1 H2 H3 C.
      assert (C7 : rw_cells psegs m7 A0 [CB n0 j]).
      { eapply rw_cells_transport; [exact C| exact MU67| exact WM67|]. apply DJ67. cbn [cells_size csize].
        rewrite Nat.add_0_r. lia. }
      eapply A_hsiteA.rw_cells_agreeA; [exact C7|]. intros a Ha. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r in Ha.
      apply KF78; clear - Ha H1 H2 H3; lia. }
    pose proof (RL8 (ac_fr F + 32) 224%nat lj0 ltac:(lia) ltac:(change (Z.of_nat 224) with 224; lia)
                  ltac:(change (Z.of_nat 224) with 224; lia) R06) as R08.
    pose proof (RL8 (ac_fr F + 368) 32%nat lj1 ltac:(lia) ltac:(change (Z.of_nat 32) with 32; lia)
                  ltac:(change (Z.of_nat 32) with 32; lia) R16) as R18.
    pose proof (RL8 (ac_fr F + 400) 48%nat jc ltac:(lia) ltac:(change (Z.of_nat 48) with 48; lia)
                  ltac:(change (Z.of_nat 48) with 48; lia) C6c) as C8c.
    pose proof (RL8 (ac_fr F + 448) 32%nat lj2 ltac:(lia) ltac:(change (Z.of_nat 32) with 32; lia)
                  ltac:(change (Z.of_nat 32) with 32; lia) R26) as R28.
    assert (SCI8 : rw_cells psegs m8 AddrA.d_sc_in [C8 (wz (A1 + 16))]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact SCI7|]. intros a Ha. change (Z.of_nat (cells_size [C8 (wz (A1 + 16))])) with 8 in Ha.
      pose proof ACI_DSLC as (iv & INiv & IL & IH). unfold A_DSLC_LO, A_DSLC_HI in IL, IH.
      apply K78; [clear - Ha; lia| right; left; exists iv; split; [exact INiv| clear - Ha IL IH; lia]| clear - Ha FBL; lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. clear - Ha. lia. }
    destruct os as [ist|].
    2: { (* ======== os = None: the init failed (no grant, st still fresh): the close, the note, DSL_LIBERR ======== *)
      destruct OS as (RCN & -> & -> & FRZ8). cbn [app] in ED5, HP8.
      rewrite <- app_assoc in HP8. fold (LBa F LA6 LBL6) in HP8.
      assert (EQ5 : d_h d5 = d_h d4 /\ d_t d5 = d_t d4 /\ d_blocks d5 = d_blocks d4 /\ d_arena d5 = d_arena d4
                   /\ d_prog d5 = d_prog d4 /\ d_cfg d5 = d_cfg d4 /\ d_pc d5 = d_pc d4 /\ d_fe d5 = d_fe d4
                   /\ d_out_bytes d5 = d_out_bytes d4) by (rewrite ED5; repeat split; reflexivity).
      destruct EQ5 as (Eh5 & Et5 & Eb5 & Ea5 & Ep5 & Ec5 & Epc5 & Efe5 & Eob5).
      (* ---- LIB at m8: librepAx's own footprint is outside st and the hook's counters (libkeepL24) ---- *)
      assert (KP8 : keepsA m7 m8 (A_hputLS.lib_fpA ZtRepA.tfpA d4 (pws c4) LA6 LBL6 HA7)).
      { eapply (libkeepL24 F LA6 LBL6 (ac_s1 F) m7 m8 (A_ibiwStmt.ibiwX (ac_fr F + 256)) d4 (pws c4) HA7
                  (ac_L F) RNG4 (psa_m s) (ac_L F) RNG5 (psa_m sB5) _ cfk HP7 INFK ZP8);
          [ intros a [Hs|Hh]; [right; unfold LibRepA.fp_strmA in Hs; first [ (clear - Hs S1a S1b S1c S1d AL AH FBL FKK VSZK; lia) | lia ]| left; exact Hh]
          | exact HP8 | intros x Hx; exact Hx | exact LX7 ]. }
      assert (LX8 : LIBX m8 d4 (pws c4) LA6 LBL6 HA7).
      { eapply (A_pendCloseA.librepAx_keepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
        all: first [ exact (proj1 LibRepFullA.rep_lawsA_full) | exact (proj1 (proj2 LibRepFullA.rep_lawsA_full))
                   | exact (proj1 (proj2 (proj2 (proj2 (proj2 LibRepFullA.rep_lawsA_full)))))
                   | exact LX7 | exact KP8 | idtac ]. }
      assert (LR8 : LIB m8 d5 (pws c4) LA6 ([] ++ LBL6))
        by (exact (LR_VM m8 d4 d5 (pws c4) LA6 LBL6 (ex_intro _ HA7 LX8) Eh5 Et5 Eb5 Ea5)).
      assert (REL8 : vm_rel hp (ac_pay F) (ac_cfg F) d5 c4) by (rewrite ED5; exact REL7).
      assert (WF8 : vm_wf d5).
      { rewrite ED5. pose proof (vw_alloc_n _ WF7) as WA7. destruct WF7; constructor; cbn; try assumption.
        rewrite EN34, EN13, EN01 in AN5. unfold ARM_TICKS_MAX in *. clear - AN5 RM2 WA7 EN34 EN13 EN01. lia. }
      (* ---- the opened invariant at m8 (close_callL24: X = the hook's counters, [l, h) = st) ---- *)
      destruct (close_callL24 LIB F RNG4 RNG5 d4 d5 s sB5 m7 m8 c4 LA6 LBL6 [] errv6 (ac_s1 F)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA (ac_fr F + 256) (ac_fr F + 368))
        as (MO8 & PR78).
      { exact AOKS. }
      { exact MO7. }
      { first [ (clear - S1a S1b S1c S1d AL AH ALO FBL FKK VSZK FR32 A32 ESPn; lia) | lia ]. }
      { first [ (clear - S1a S1b S1c S1d AL AH ALO FBL FKK VSZK FR32 A32 ESPn; lia) | lia ]. }
      { exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE5). }
      { unfold A_FK_LOC; lia. }
      { first [ (clear - S1a S1b S1c S1d AL AH ALO FBL FKK VSZK FR32 A32 ESPn; lia) | lia ]. }
      { rewrite VE; lia. }
      { intros x Hx. split.
        - refine (A_armexitA.cells_someA m7 _ _ CST7 _ x _); [lia| cbn; lia].
        - refine (A_armexitA.cells_someA m8 _ _ FRZ8 _ x _); [lia| unfold A_i2wStmt.fresh_zstreamA; cbn; lia]. }
      { intros a Ha HC HX HF. apply ZP8; [exact Ha| exact HC|].
        intros [Hs|Hh]; [apply HF; unfold LibRepA.fp_strmA in Hs; lia| exact (HX Hh)]. }
      { intros a Ha. right; left; exact Ha. }
      { intros a Ha. right; exact Ha. }
      { exact HP8. }
      { exact SO8. }
      { exact AEF8. }
      { exact MI8. }
      { exact RT8. }
      { exact ST8. }
      { exact REL8. }
      { exact WF8. }
      { exact Ea5. }
      { exact Et5. }
      { exact Ep5. }
      { exact Ec5. }
      { exact LR8. }
      cbn [app] in MO8.
      (* ==== a24A_s6: rc <> 0 -> dsl_note(V, .str.68, wbits, rc) ==== *)
      assert (FP5 : fpA F RNG5) by (eapply ArmFrameA.fpA_mono; [exact FPLE5| exact FP4]).
      assert (MC8 : MemInvAc LIB hp AI glob_shzA F RNG5 d5 sB5 m8 c4)
        by (apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG5 d5 sB5 m8 c4)); exists LA6, LBL6, errv6; exact MO8).
      destruct (A38_kitA.frame_rngs38A F RNG5 AOK ESP FP5) as (RSo5 & RIMG5).
      pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv m8 4 ltac:(lia) AF8) as C32.
      cbn [nth AFrameWA.aflo_wordsS] in C32. change (8 * Z.of_nat 4) with 32 in C32.
      pose proof (u8_val_range c1 P) as BR2.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (A_A24_walk.a24A_s6 FR5 fc5 (ac_s1 F) (V_A F) _ RNG5 m8 rcv (u8_val c1 P) (wz (8 + u8_val c P mod 8))
                (wz (ac_fr F + 408)));
        [ exact RCR | exact BR2 | exact S1d | exact S1b
        | (exact C32)
        | exact (RSo5 32 ltac:(lia) ltac:(lia))
        | intros _ | intros E; exfalso; apply RCN; rewrite E; reflexivity ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      (* ==== note ;; ret DSL_LIBERR (NOTE, the opened site at F) ==== *)
      pose proof K1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO01 & _).
      pose proof K3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO13 & _).
      pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & EO34 & _).
      assert (OB5 : d_out_bytes d5 + 239 < 2^63).
      { rewrite Eob5, EO34, EO13, EO01. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. clear - RM3. lia. }
      apply A_hsiteA.implMDA_bindD_cps.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
      { eapply (NOTE F RNG5 d5 sB5 m8 c4 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_zfmts.ZF_inf_back_init_wb _
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i (8 + u8_val c P mod 8);
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL.Printf_model.PA_i rcv]
                  A_A24_walk.A24_FMT67 (ac_s1 F) []);
          [ exact AOKS | exact FP5 | exact MC8 | exact SMF0 | exact SMF3
          | (unfold A_nsiteS.NOTE_STACK_A, ARM_STACK_A in *; clear - ESPn; lia)
          | (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength; cbn [length Z.of_nat]; clear - ESPn; lia)
          | (clear - A32 ESPn; Z.div_mod_to_equations; lia)
          | (cbn [u64s map app]; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.bytes_at_nil; clear - S1b S1d; lia)
          | (vm_compute; reflexivity)
          | (cbn [A_nsiteS.args_staticA app A_nsiteS.arg_staticA]; rewrite !Z_to_bv_unsigned;
             change (bv_modulus 64) with (2^64); rewrite !A_copyTA.mod64_mod32CT;
             split; [split; [clear - WBM; lia| reflexivity]|]; split; [split; [exact RCR| reflexivity]| exact I])
          | (unfold DslZlib.nl; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp.U_zlines_IB.zline_ib_init; clear - WBM RCR; lia)
          | (vm_compute; reflexivity)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_init_line_len (8 + u8_val c P mod 8) rcv)
          | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_init_line_bytes (8 + u8_val c P mod 8) rcv)
          | exact OB5 | exact FRM5 ]. }
      cbv beta. intros [[] d7] sN7 RNG7 ms7 (FPLE7 & PO7).
      destruct PO7 as (nq0 & nq1 & nq2 & bb0 & bb1 & bb2 & bb3 & bb4 & bb5 & bb6 & bb7 & nq3 & nq4 & nq5 & nq6 & FR7 & fc7 & m9
                       & -> & FRM7 & Ed7 & MC9 & PR89 & MU89 & WM89 & KP9).
      cbn [fst snd] in Ed7, MC9 |- *. subst d7. cbv beta.
      set (l7 := DslBytes.s "inf_back init wb=" ++ sdecZ (8 + u8_val c P mod 8) ++ DslBytes.s " rc=" ++ sdecZ rcv ++ nl) in *.
      change (A_nsiteS.vnote_dA true l7 d5) with (vnote_d true l7 d5) in *.
      assert (LL7 : 1 <= zlength l7 <= 239)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A24_linesA.ib_init_line_len (8 + u8_val c P mod 8) rcv).
      (* ---- the end's facts: the footprint, the frame and the locals at m9 ---- *)
      assert (FPK7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG7).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_l; [exact FPLE4|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_le_l; [exact FPLE5| exact FPLE7]. }
      assert (FP7 : fpA F RNG7)
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG7 RNG _ _ m AOKS HP FPK7 FP).
      pose proof FP7 as (FSTK7 & FSTKS7 & FIMG7 & FIMGS7 & FAKR7 & FV7 & FVS7 & FFR7 & FFRS7).
      destruct (A38_kitA.frame_rngs38A F RNG7 AOK ESP FP7) as (RSo7 & RIMG7).
      destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG7 _ sN7 m9 _) MC9) as (LA9 & LBL9 & errv9 & MO9).
      pose proof MO9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI9 & _).
      assert (AF9 : aframeA F T X4 hv sn st h2 fsv m9).
      { pose proof AF8 as AF8c. unfold aframeA in AF8c |- *.
        eapply A_hsiteA.rw_cells_agreeA; [exact AF8c|]. intros a Ha.
        rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X4 hv sn st h2 fsv FSV) in Ha. apply KP9. clear - Ha S1b. lia. }
      (* r2: no op index in the frame (a24A_fail: s4 := s3) *)
      assert (SHO9 : rw_cells psegs m9 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
      { apply (A_inllwA.lw_keepVA AI F m8 m9 _ _ AOKS PR89 SHO8). right. rewrite CSZS. unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
      assert (RL9 : forall A0 cs, ac_fr F + 32 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_fr F + 480 ->
                      rw_cells psegs m8 A0 cs -> rw_cells psegs m9 A0 cs).
      { intros A0 cs H1 H2 C. apply (A_inllwA.lw_keepVA AI F m8 m9 _ _ AOKS PR89 C). left. unfold A_FK_LOC. rewrite VE. lia. }
      (* ==== ret DSL_LIBERR: a24A_fail (st's and c's shadow f8 again), the clamp exit ==== *)
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A24_sh.a24A_fail FR7 fc7 (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG7 m9 (wz 24));
        [ (rewrite SHF; unfold SHB; clear - FKK; Z.div_mod_to_equations; lia)
        | (rewrite SHF; unfold SHB; clear - FKK VSZK AH; Z.div_mod_to_equations; lia)
        | exact MI9 | exact SHO9
        | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS7| lia| lia])
        | ].
      intros m10 MU910 WM910 MI10 SHF10 y10'.
      (* ---- the invariant across the re-poison (a local-shadow write: A_inllwA.minvc_lwA) ---- *)
      destruct (A_inllwA.minvc_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG7 _ sN7 m9 m10 _ LA9 LBL9
                  errv9 [(shadow_of (ac_fr F) + 32, shadow_of (ac_fr F) + 56)] AOKS MO9 MU910 WM910 MI10
                  ltac:(unfold A_inllwA.lw_piecesA; constructor;
                        [cbn [fst snd]; right; unfold A_FK_LSH_LO, A_FK_LSH_HI; lia| constructor]))
        as (MC10 & PR910).
      assert (DJ910 : forall A0 n0, (A0 + n0 <= shadow_of (ac_fr F) + 32 \/ shadow_of (ac_fr F) + 56 <= A0) ->
                        disjoint_from [(shadow_of (ac_fr F) + 32, shadow_of (ac_fr F) + 56)] A0 n0)
        by (intros A0 n0 H; cbn [disjoint_from]; split; [exact H| exact I]).
      assert (AF10 : aframeA F T X4 hv sn st h2 fsv m10).
      { apply (AFrameWA.aframe_keepA F T X4 hv sn st h2 fsv _ m9 m10 FSV AF9 MU910 WM910). apply DJ910.
        right. rewrite SHF. unfold SHB. clear - FKK VSZK S1a S1c AL AH. Z.div_mod_to_equations. lia. }
      assert (RL10 : forall A0 cs, ac_fr F + 32 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_fr F + 480 ->
                       rw_cells psegs m8 A0 cs -> rw_cells psegs m10 A0 cs).
      { intros A0 cs H1 H2 C. eapply rw_cells_transport; [exact (RL9 A0 cs H1 H2 C)| exact MU910| exact WM910|].
        apply DJ910. rewrite SHF. unfold SHB. clear - H1 H2 FKK VSZK. Z.div_mod_to_equations. lia. }
      assert (AK10 : afkA F m10).
      { split; [| exact SHF10].
        apply (loc_join24 m10 (ac_fr F) lj0 lj1 lj2 A_i2wStmt.fresh_zstreamA [CB 48 jc]).
        - apply RL10; [lia| change (Z.of_nat (cells_size [CB 224 lj0])) with 224; lia| exact R08].
        - apply RL10; [lia| unfold A_i2wStmt.fresh_zstreamA; cbn; lia| exact FRZ8].
        - reflexivity.
        - apply RL10; [lia| change (Z.of_nat (cells_size [CB 32 lj1])) with 32; lia| exact R18].
        - apply RL10; [lia| change (Z.of_nat (cells_size [CB 48 jc])) with 48; lia| exact C8c].
        - reflexivity.
        - apply RL10; [lia| change (Z.of_nat (cells_size [CB 32 lj2])) with 32; lia| exact R28]. }
      assert (PRm10 : presFA AI F (winArmA F) m m10).
      { eapply ASpPres.presFA_trans; [| exact PR910].
        eapply ASpPres.presFA_trans; [| exact (ASpPres.presFA_weaken AI F _ _ _ _ PR89 WVA)].
        eapply ASpPres.presFA_trans; [exact PRm7| exact PR78]. }
      (* ---- the model's side: dinv and the frame count ---- *)
      assert (DI5 : dinv d5).
      { rewrite ED5. apply A_wisiteA.dinv_allocW; [exact DI4| |].
        - pose proof (vw_alloc_n _ WF7) as WA7. rewrite EN34, EN13, EN01 in AN5. unfold ARM_TICKS_MAX in *.
          clear - AN5 RM2 WA7 EN34 EN13 EN01. lia.
        - exact (A_wisiteA.ids_ok_growW [] (d_blocks d4) (d_alloc_n d4) (d_alloc_n d5) (di_ids _ DI4)
                   (fun b H => match H with end) (NoDup_nil _) (proj1 AN5)). }
      assert (PC4 : d_pc d4 <= d_fe d4).
      { pose proof (mf_pc _ _ _ (A_libfullA.mf_of_mfA8 _ _ _ MF4)) as X1.
        pose proof (mf_fe _ _ _ (A_libfullA.mf_of_mfA8 _ _ _ MF4)) as X2. clear - X1 X2. lia. }
      assert (MF45 : mf 1 d4 d5)
        by (rewrite ED5; constructor; cbn; first [reflexivity | (exists []; reflexivity) | (clear - AN5 PC4; lia)]).
      assert (MF07 : mf 2 d (vnote_d true l7 d5)).
      { replace 2 with (0 + 0 + 0 + 1 + 1) by reflexivity.
        eapply mf_trans;
          [ eapply mf_trans;
              [ eapply mf_trans;
                  [ eapply mf_trans; [exact MF1| exact MF3| clear; lia| clear; lia]
                  | exact (A_libfullA.mf_of_mfA8 _ _ _ MF4)| clear; lia| clear; lia]
              | exact MF45| clear; lia| clear; lia]
          | apply vnote_d_mf; [exact (proj2 LL7)| rewrite Epc5, Efe5; exact PC4]| clear; lia| clear; lia]. }
      (* ==== at the clamp entry: arm_clampQ_introA, then A38_kitA.endR38 ==== *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG7 24%N DSL_LIBERR d (vnote_d true l7 d5) sN7
                T X4 hv sn st h2 fsv m m10);
        [ (unfold DSL_LIBERR; clear; lia) | ].
      eapply (A38_kitA.endR38 AI glob_shzA F RNG RNG7 d (vnote_d true l7 d5) sN7 m m10 _ T X4 hv sn st h2 fsv 2);
        [ exact FPK7 | exact FP7 | exact ESP | exact AOK | exact MC10 | exact AF10 | exact AK10 | exact PRm10
        | apply vnote_d_dinv; [exact (proj2 LL7)| exact OB5| exact DI5]
        | exact MF07 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia)
        | exact FRM7 ]. }
    exact (inf_back_A_s F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV LBS DI ROOM PLP BOK BLE BSK NB0 RV14 FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab nb EBUF IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1a S1b S1c S1d FBL VLO38 ESPn b1 d1 EU1 UB1 REL1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL KFV REL3 WF3 K3 MF3 DI3 m1 MI1 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB BK BS BT INBL RPG VF0 VLO VS1 S10 S1H m2 y10 y12 y13 AL AH PD1 PLP1 LA2 LBL2 errv2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCO SCD SCW J1 J2 J3 IN1 B1K B1T RSo RIMG AFSZ AFLO2 NB1 m3 y12' LA3 LBL3 errv3 T13 T23 T33 T43 LA03 q1 q2 q3 q4 B1 B2 B3 B4 k1 k2 k3 ELA3 SCO3 SCD3 SCW3 K13 K23 K33 INq1 INq4 Q1K Q1T Q4K Q4T AFLO3 SCB LA4 LBL4 errv4 PLP3 inb d4 RNG4 FPLE4 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR4 fc4 m5 c4 FRM4 EH4 EA4 K34 MF4 DI4 INB4 INBR INBB FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE CSZL CSZS lj0 jst lj1 jc lj2 ZC5 RST5 w0 w1 w2 b1' b2' b3' b4' b5' b6' b7' w3 w4 w5 w6 m6 SZ6 MI6 NB6 SSH DJ56 WA56 BF5 ST6F SO6 SZ6F SCR6 V6 MC6 R06 R16 C6c R26 SHO6 ZST6 AF6 LA6 LBL6 errv6 MO6 V6' REL6 WF6 CH6 SCR6' HP6 LR6 AEF6 SO6' PAY6 CFG6 IB16 IB26 IB36 ERR6 SPC6 MI6' STK6 AUX6 RTC6 SZ06 SW6 SHZV6 GLOB6 VHU6 PEN6 FAR6 T16 T26 T36 T46 LA06 r1 r2 r3 r4 D1 D2 D3 D4 n1 n2 n3 ELA6 SCO6 SCD6 SCW6 N16 N26 N36 INr4 R4K R4T C184 C448' CST6 m7 MU67 WM67 MI7 CST7 MO7 PR67 SCI7 INr1 R1K R1T ED1 DFA1 LINB INBB7 WVA PRm7 V7 REL7 WF7 CH7 SCR7 HP7 LR7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 SPC7 MI7' STK7 AUX7 RTC7 SZ07 SW7 SHZV7 GLOB7 VHU7 PEN7 HA7 LX7 LRL7 VB7 VS7 STL7 STH7 SZWI ZST7 BR1 EWB EWBm WBM EN01 EN13 EN34 ist zr rcv d5 sB5 RNG5 FPLE5 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR5 fc5 m8 nbI NLI FRM5 ED5 AN5 IDS5 NDnb LRn HP8 SO8 AEF8 MI8 RT8 ST8 SZ8 ZP8 ZST8 RCR OS DJ67 K78 INFKB KF78 KS78 KFR78 AF7 AF8 SHO8 RL8 R08 R18 C8c R28 SCI8).
  Qed.

  Lemma inf_back_A_s4 :
    forall (F : actxA),
    forall (RNG : footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (T : atrsA),
    forall (X : ascrA),
    forall (hv sn st h2 : word),
    forall (fsv : list cell),
    forall (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ESP : ac_sp F = ac_s1 F + A_TRF_SIZE),
    forall (FP : fpA F RNG),
    forall (c : vmc),
    forall (MC : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (FSV : cells_size fsv = 104%nat),
    let X4 : ascrA := X in
    forall (AF : aframeA F T X4 hv sn st h2 fsv m),
    forall (LBS : list byte),
    forall (LOCB : rw_cells psegs m (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]),
    forall (SHC : rw_cells psegs m (shadow_of (ac_fr F) + 4) fkloc_shcells),
    forall (DI : dinv d),
    forall (ROOM : arm_room d),
    forall (PLP : 0 < Z.of_nat (length (d_prog d))),
    forall (BOK : d_n_ok d < d_budget d),
    forall (BLE : d_n_liberr d < d_budget d),
    forall (BSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (RV14 : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (FRM : frm0 fc),
    forall (MC0 : MemInvAc LIB hp AI glob_shzA F RNG d s m c),
    forall (LA LBL : list ablk3),
    forall (errv : word),
    forall (V : VAT psegs m (V_A F) c),
    forall (REL : vm_rel hp (ac_pay F) (ac_cfg F) d c),
    forall (WF : vm_wf d),
    forall (CH : arena_chain psegs m (mv_arena c) (d_arena d) LA),
    forall (SCR : scratch_okA m d LA),
    forall (HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m),
    forall (LR : LIB m d (pws c) LA LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (SO : stdout_file m (psa_so s)),
    let P : list byte := to_bytes (d_prog d) in
    forall (PAY : bytes_at psegs m (ac_pay F) P),
    forall (CFG : bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))),
    forall (pb : aptrA),
    forall (Ab nb : Z),
    forall (EBUF : ac_buf F = (pb, Ab, nb)),
    forall (IB1 : Ab <= ac_cfg F),
    forall (IB2 : ac_cfg F + Z.of_nat (length (d_cfg d)) <= ac_pay F),
    forall (IB3 : ac_pay F + Z.of_nat (length (d_prog d)) <= Ab + nb),
    forall (ERR : rw_cells psegs m RERRNO_A [C4 errv]),
    forall (SPC : astdout_ptr_cells m),
    forall (MI : mem_inv psegs m),
    forall (STK : stk psegs m (ac_lo F) (ac_sp F)),
    forall (AUX : rauxv_okA m (ac_ab F)),
    forall (RTC : RtCellsA.rt_cellsA m),
    forall (SZ0 : stk_shz0 psegs m (ac_sp F) ARM_STACK_A),
    forall (SW : stk_shw psegs m (ac_sp F) ARM_STACK_A),
    forall (SHZV : shz0 psegs m (V_A F) A_V_SIZE),
    forall (GLOB : glob_shzA m),
    forall (VHU : vhull_okA RNG m (V_A F)),
    forall (PEN : PenvA.penvA RNG m),
    forall (MO0 : MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv),
    forall (AOKS : actx_siteA F),
    forall (FSTK : ExecF.rng RNG (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS : ExecF.rng RNG (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (FIMGS : ExecF.rng RNG (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR : AFake_iface.afake_rng (ac_L F) RNG),
    forall (FV : ExecF.rng RNG (V_A F) A_V_SIZE),
    forall (FVS : ExecF.rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR : ExecF.rng RNG (ac_fr F) 2048),
    forall (FFRS : ExecF.rng RNG (shadow_of (ac_fr F)) 256),
    forall (E1 : mv_prog c = ac_pay F),
    forall (E2 : mv_prog_len c = Z.of_nat (length (d_prog d))),
    forall (E3 : mv_pc c = d_pc d),
    forall (E4 : mv_op_off c = d_op_off d),
    forall (E5 : mv_frame_end c = d_fe d),
    forall (Erest : mv_cfg c = ac_cfg F ∧ mv_cfg_len c = Z.of_nat (length (d_cfg d)) ∧ mv_repeats c = d_repeats d ∧ mv_terse c = zb (d_terse d) ∧ mv_step_max c = d_step_max d ∧ mv_budget c = d_budget d ∧ mv_steps c = d_steps d ∧ mv_n_ok c = d_n_ok d ∧ mv_n_liberr c = d_n_liberr d ∧ mv_n_skip c = d_n_skip d ∧ mv_saw_liberr c = zb (d_saw_liberr d) ∧ mv_last_rc c = d_last_rc d ∧ mv_n_chk c = d_n_chk d ∧ mv_n_fail c = d_n_fail d ∧ mv_failed c = zb (d_failed d) ∧ mv_alloc_base c = d_alloc_base d ∧ mv_out_bytes c = d_out_bytes d ∧ mv_out_written c = d_out_written d ∧ mv_digest c = d_digest d ∧ mv_rng c = d_rng d ∧ mv_live c = d_live d ∧ hs_rel hp (d_h d) (mv_h c) ∧ mv_bits c = d_bits d ∧ mv_nbits c = d_nbits d),
    forall (RM1 : d_pc d <= d_fe d),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31),
    forall (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62),
    forall (SMF3 : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (S1R : ac_lo F + (131072 - 704) <= ac_s1 F ∧ ac_s1 F + 704 <= 2 ^ 47 ∧ ATOP + 4096 <= ac_lo F ∧ 0 <= ac_s1 F),
    forall (FBL : 6529024 <= ac_fr F ∧ ac_fr F + 1128 <= ATOP),
    forall (VLO38 : V_A F + 648 <= ac_lo F),
    forall (ESPn : ac_sp F = ac_s1 F + 704),
    forall (b1 : Z),
    forall (d1 : DS),
    forall (EU1 : u8DA d = (b1, d1)),
    forall (UB1 : b1 = u8_val c (to_bytes (d_prog d))),
    let c1 : vmc := set_pc c (u8_pc c) in
    forall (REL1 : vm_rel hp (ac_pay F) (ac_cfg F) d1 c1),
    forall (WF1 : vm_wf d1),
    forall (K1 : dkeepA d d1),
    forall (PS1 : prstep d d1),
    forall (DI1 : dinv d1),
    forall (MF1 : mf 0 d d1),
    forall (PC1 : d_pc d1 <= d_fe d1),
    forall (kf : bool),
    forall (d3 : DS),
    forall (EFL : flagD d1 = (kf, d3)),
    forall (KFV : Z.b2z kf = flag_val c1 P),
    let c3 : vmc := flag_vmc c1 P in
    forall (REL3 : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3 : vm_wf d3),
    forall (K3 : dkeepA d1 d3),
    forall (MF3 : mf 0 d1 d3),
    forall (DI3 : dinv d3),
    forall (m1 : mem),
    forall (MU1 : munch [(shadow_of (ac_fr F) + 32, shadow_of (ac_fr F) + 56)] m m1),
    forall (WM1 : wmono psegs m m1),
    forall (MI1 : mem_inv psegs m1),
    forall (SHO1 : rw_cells psegs m1 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (MO1 : MemInvAo LIB hp AI glob_shzA F RNG d s m1 c LA LBL errv),
    forall (PR01 : presFA AI F (winArmA F) m m1),
    forall (MC1 : MemInvAc LIB hp AI glob_shzA F RNG d s m1 c),
    forall (WFC : vmc_wf c),
    forall (PRE : u8_pre (V_A F) c (to_bytes (d_prog d))),
    forall (PB1 : u8ro psegs m1 (mv_prog c) (to_bytes (d_prog d))),
    forall (SHB1' : shbase_ok psegs m1),
    forall (SZV1 : shz0 psegs m1 (V_A F) VSIZE),
    forall (SZP1 : shz psegs m1 (mv_prog c) (mv_prog_len c)),
    forall (RV1 : amem_rng (V_A F) VSIZE),
    forall (RP1 : amem_rng (mv_prog c) (mv_prog_len c)),
    forall (VIM1 : 6529024 <= V_A F),
    forall (PL1 : 0 < mv_prog_len c),
    forall (V1 : VAT psegs m1 (V_A F) c),
    forall (STK1 : stk psegs m1 (ac_lo F) (ac_sp F)),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (ALS : ac_lo F + ARM_STACK_A <= ac_sp F),
    forall (AAB : ac_sp F <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (INB : In (pb, Ab, nb) (ac_lb F)),
    forall (TOP : ac_sp F - 32 <= ABase.al_top (ac_L F)),
    forall (FKR : ABase.ablk (ABase.al_fake (ac_L F)) (ABase.al_fake (ac_L F) + AFake_iface.FAKESZ)),
    forall (FKA : ∀ b : ABase.ablock, In b (ac_fk F) → ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)),
    forall (cfk : Z),
    forall (INFK : In (FKB24 cfk F) (ac_fk F)),
    forall (VSZK : 480 + 648 <= AFake_iface.fk_fsize cfk),
    forall (UZ2 : In [ABase.AMALLOC_PC; AddrA.f_dsl_zalloc + 104] (ABase.al_U (ac_L F))),
    forall (UZ1 : In [ABase.AMALLOC_PC] (ABase.al_U (ac_L F))),
    forall (RV : amem_rng (V_A F) A_V_SIZE),
    forall (VIM : 6529024 <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F ∧ atraces_okA (ac_L F)),
    forall (BK : ABase.ablk Ab (Ab + nb)),
    forall (BS : 1 <= nb),
    forall (BT : Ab + nb <= ATOP),
    forall (INBL : In {| ABase.ab_kind := ABase.ABHeap pb; ABase.ab_addr := Ab; ABase.ab_size := nb |} (LBa F LA LBL)),
    forall (RPG : Ab <= ac_pay F → ac_pay F + Z.of_nat (length (d_prog d)) <= Ab + nb → 0 < Z.of_nat (length (d_prog d)) → ExecF.rng RNG (ac_pay F) (Z.of_nat (length (d_prog d))) ∧ ExecF.rng RNG (shadow_of (ac_pay F)) (Z.of_nat (nshz (ac_pay F) (Z.of_nat (length (d_prog d)))))),
    forall (VF0 : 0 <= ac_fr F),
    forall (VLO : V_A F + 648 <= ac_lo F),
    forall (VS1 : V_A F + 648 <= ac_s1 F),
    forall (S10 : 0 <= ac_s1 F),
    forall (S1H : ac_s1 F + 704 <= 2 ^ 64),
    forall (m2 : mem),
    forall (y10 y12 y13 : word),
    forall (V2 : VAT psegs m2 (V_A F) (set_pc c (u8_pc c))),
    forall (PB2 : u8ro psegs m2 (mv_prog c) P),
    forall (MI2 : mem_inv psegs m2),
    forall (SZP2 : shz psegs m2 (mv_prog c) (mv_prog_len c)),
    forall (MU2 : munch [(V_A F + 16, V_A F + 24)] m1 m2),
    forall (WM2 : wmono psegs m1 m2),
    forall (STK2 : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d1 s m2 c1),
    forall (PR12 : presFA AI F (winVA F) m1 m2),
    forall (AL : 140735332483072 <= ATOP),
    forall (AH : ATOP <= 140737479966720),
    forall (PD1 : to_bytes (d_prog d1) = P),
    forall (PLP1 : 0 < zlength (d_prog d1)),
    forall (WFC2 : vmc_wf c1),
    forall (PRE2 : u8_pre (V_A F) c1 P),
    forall (PB2' : u8ro psegs m2 (mv_prog c1) P),
    forall (SHB2' : shbase_ok psegs m2),
    forall (SZV2 : shz0 psegs m2 (V_A F) VSIZE),
    forall (SZP2' : shz psegs m2 (mv_prog c1) (mv_prog_len c1)),
    forall (RV2 : amem_rng (V_A F) VSIZE),
    forall (RP2 : amem_rng (mv_prog c1) (mv_prog_len c1)),
    forall (VIM2 : 6529024 <= V_A F),
    forall (PL2 : 0 < mv_prog_len c1),
    forall (LA2 LBL2 : list ablk3),
    forall (errv2 : word),
    forall (MO2 : MemInvAo LIB hp AI glob_shzA F RNG d1 s m2 c1 LA2 LBL2 errv2),
    forall (V2' : VAT psegs m2 (V_A F) c1),
    forall (SCR2 : scratch_okA m2 d1 LA2),
    forall (HP2 : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA2 LBL2) m2),
    forall (STK2' : stk psegs m2 (ac_lo F) (ac_sp F)),
    forall (T1 : zt_in_ok (d_t d1) = true),
    forall (T2 : zt_out_ok (d_t d1) = true),
    forall (T3 : zt_dict_ok (d_t d1) = true),
    forall (T4 : zt_win_ok (d_t d1) = true),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (j1 j2 j3 : list byte),
    forall (ELA : LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (SCI : rw_cells psegs m2 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (SCO : rw_cells psegs m2 AddrA.d_sc_out [C8 (wz (A2 + 16))]),
    forall (SCD : rw_cells psegs m2 AddrA.d_sc_dict [C8 (wz (A3 + 16))]),
    forall (SCW : rw_cells psegs m2 AddrA.d_sc_win [C8 (wz (A4 + 16))]),
    forall (J1 : rw_cells psegs m2 (A1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) j1]),
    forall (J2 : rw_cells psegs m2 (A2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) j2]),
    forall (J3 : rw_cells psegs m2 (A3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) j3]),
    forall (IN1 : In (p1, A1, 8208) LA2),
    forall (B1K : 6529024 <= A1 ∧ A1 + 8208 <= 2147446784 ∨ 17594333495296 <= A1 ∧ A1 + 8208 <= ATOP),
    forall (B1T : A1 + 8208 <= ATOP),
    forall (RSo : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG (ac_s1 F + o) 8),
    forall (RIMG : ExecF.rng RNG 65536 (6529024 - 65536)),
    forall (AFSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 hv sn st h2 fsv)) = 704),
    forall (AF2 : aframeA F T X4 hv sn st h2 fsv m2),
    forall (AFLO2 : rw_cells psegs m2 (ac_s1 F) (map (λ z : Z, C8 (wz z)) [at_j0 T; at_j8 T; at_j16 T; ac_fr F + 576; ac_fr F + 408; shadow_of (ac_fr F) + 60; ac_fr F; ac_fr F; ac_fr F + 400; ac_fr F + 96; ac_fr F + 256; ac_fr F + 224; ac_fr F + 208; ac_fr F + 64; ax_112 X4; ax_120 X4; ax_128 X4; ax_136 X4; ax_144 X4; ax_152 X4; ax_160 X4; ax_168 X4; ax_176 X4; AddrA.p_target_run__394; ac_fr F + A_V_OFF + 208; ac_fr F + 192; ac_fr F + 32; ac_fr F + 240; ac_fr F + 144; ac_fr F + 128; ac_fr F + 176; ax_248 X4; at_f256 T; 18446744073709551616 - 4194177; ac_fr F + A_V_OFF + 16; at_repeats T; 18446744073709551616 - 4177905; 18446744073709551616 - 4186097; 16400; at_step_max T; at_terse T; at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T; AddrA.d_ihdr; ac_fr F + 568; 8208; ac_fr F + 1264; 32784; ac_fr F + 584; ax_424 X4; AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c; SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c; at_rep T; AddrA.p_target_run__514; ac_fr F + A_V_OFF + 176; ac_fr F + 560; 18446744073709551616 - 4194305; ac_fr F + 160; fnv_prime; fnv_basis; at_j544 T; at_j552 T; ac_fr F])),
    forall (C488 : rw_cells psegs m2 (ac_s1 F + 488) [C8 (wz AddrA.p_target_run__514)]),
    forall (NB1 : mv_nbits c1 = 0),
    forall (m3 : mem),
    forall (y12' : word),
    forall (V3 : VAT psegs m3 (V_A F) c3),
    forall (PB3 : u8ro psegs m3 (mv_prog c1) P),
    forall (MI3 : mem_inv psegs m3),
    forall (SZP3 : shz psegs m3 (mv_prog c1) (mv_prog_len c1)),
    forall (MU3 : munch [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] m2 m3),
    forall (WM3 : wmono psegs m2 m3),
    forall (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (MC3 : MemInvAc LIB hp AI glob_shzA F RNG d3 s m3 c3),
    forall (PR23 : presFA AI F (winVA F) m2 m3),
    forall (LA3 LBL3 : list ablk3),
    forall (errv3 : word),
    forall (MO3 : MemInvAo LIB hp AI glob_shzA F RNG d3 s m3 c3 LA3 LBL3 errv3),
    forall (V3' : VAT psegs m3 (V_A F) c3),
    forall (REL3' : vm_rel hp (ac_pay F) (ac_cfg F) d3 c3),
    forall (WF3' : vm_wf d3),
    forall (SCR3 : scratch_okA m3 d3 LA3),
    forall (HP3 : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA3 LBL3) m3),
    forall (STK3' : stk psegs m3 (ac_lo F) (ac_sp F)),
    forall (T13 : zt_in_ok (d_t d3) = true),
    forall (T23 : zt_out_ok (d_t d3) = true),
    forall (T33 : zt_dict_ok (d_t d3) = true),
    forall (T43 : zt_win_ok (d_t d3) = true),
    forall (LA03 : list ablk3),
    forall (q1 q2 q3 q4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (k1 k2 k3 : list byte),
    forall (ELA3 : LA3 = LA03 ++ [(q4, B4, 32784); (q3, B3, 32784); (q2, B2, 16400); (q1, B1, 8208)]),
    forall (SCI3 : rw_cells psegs m3 AddrA.d_sc_in [C8 (wz (B1 + 16))]),
    forall (SCO3 : rw_cells psegs m3 AddrA.d_sc_out [C8 (wz (B2 + 16))]),
    forall (SCD3 : rw_cells psegs m3 AddrA.d_sc_dict [C8 (wz (B3 + 16))]),
    forall (SCW3 : rw_cells psegs m3 AddrA.d_sc_win [C8 (wz (B4 + 16))]),
    forall (K13 : rw_cells psegs m3 (B1 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D8 (Decimal.D1 (Decimal.D9 (Decimal.D2 Decimal.Nil)))))) k1]),
    forall (K23 : rw_cells psegs m3 (B2 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D1 (Decimal.D6 (Decimal.D3 (Decimal.D8 (Decimal.D4 Decimal.Nil))))))) k2]),
    forall (K33 : rw_cells psegs m3 (B3 + 16) [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D3 (Decimal.D2 (Decimal.D7 (Decimal.D6 (Decimal.D8 Decimal.Nil))))))) k3]),
    forall (INq1 : In (q1, B1, 8208) LA3),
    forall (INq4 : In (q4, B4, 32784) LA3),
    forall (Q1K : 6529024 <= B1 ∧ B1 + 8208 <= 2147446784 ∨ 17594333495296 <= B1 ∧ B1 + 8208 <= ATOP),
    forall (Q1T : B1 + 8208 <= ATOP),
    forall (Q4K : 6529024 <= B4 ∧ B4 + 32784 <= 2147446784 ∨ 17594333495296 <= B4 ∧ B4 + 32784 <= ATOP),
    forall (Q4T : B4 + 32784 <= ATOP),
    forall (AF3 : aframeA F T X4 hv sn st h2 fsv m3),
    forall (AFLO3 : rw_cells psegs m3 (ac_s1 F) (map (λ z : Z, C8 (wz z)) [at_j0 T; at_j8 T; at_j16 T; ac_fr F + 576; ac_fr F + 408; shadow_of (ac_fr F) + 60; ac_fr F; ac_fr F; ac_fr F + 400; ac_fr F + 96; ac_fr F + 256; ac_fr F + 224; ac_fr F + 208; ac_fr F + 64; ax_112 X4; ax_120 X4; ax_128 X4; ax_136 X4; ax_144 X4; ax_152 X4; ax_160 X4; ax_168 X4; ax_176 X4; AddrA.p_target_run__394; ac_fr F + A_V_OFF + 208; ac_fr F + 192; ac_fr F + 32; ac_fr F + 240; ac_fr F + 144; ac_fr F + 128; ac_fr F + 176; ax_248 X4; at_f256 T; 18446744073709551616 - 4194177; ac_fr F + A_V_OFF + 16; at_repeats T; 18446744073709551616 - 4177905; 18446744073709551616 - 4186097; 16400; at_step_max T; at_terse T; at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T; AddrA.d_ihdr; ac_fr F + 568; 8208; ac_fr F + 1264; 32784; ac_fr F + 584; ax_424 X4; AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c; SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c; at_rep T; AddrA.p_target_run__514; ac_fr F + A_V_OFF + 176; ac_fr F + 560; 18446744073709551616 - 4194305; ac_fr F + 160; fnv_prime; fnv_basis; at_j544 T; at_j552 T; ac_fr F])),
    forall (C448 : rw_cells psegs m3 (ac_s1 F + 448) [C8 (wz AddrA.p_target_run__52c)]),
    let m4 : mem := m3 in
    forall (MU4 : munch [(ac_s1 F + 496, ac_s1 F + 504)] m3 m3),
    forall (WM4 : wmono psegs m3 m3),
    forall (MI4 : mem_inv psegs m3),
    forall (V4 : VAT psegs m4 (V_A F) c3),
    forall (AF4 : aframeA F T X4 hv sn st h2 fsv m3),
    forall (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)),
    forall (MC4 : MemInvAc LIB hp AI glob_shzA F RNG d3 s m4 c3),
    forall (PR34 : presFA AI F (winVA F) m3 m4),
    forall (SCB : AddrA.d_sc_in + 8 <= 6529024),
    forall (SCI4 : rw_cells psegs m4 AddrA.d_sc_in [C8 (wz (A1 + 16))]),
    forall (LA4 LBL4 : list ablk3),
    forall (errv4 : word),
    forall (MO4 : MemInvAo LIB hp AI glob_shzA F RNG d3 s m4 c3 LA4 LBL4 errv4),
    forall (PLP3 : 0 < zlength (d_prog d3)),
    forall (inb : list Z),
    forall (d4 : DS),
    forall (RNG4 : footprint),
    forall (FPLE4 : ITreeAU2.fp_le RNG RNG4),
    forall (u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 : word),
    forall (FR4 : bvmap 5 word),
    forall (fc4 : bv 32),
    forall (m5 : mem),
    forall (c4 : vmc),
    forall (FRM4 : frm0 fc4),
    forall (MO5 : MemInvAo LIB hp AI glob_shzA F RNG4 d4 s m5 c4 LA4 LBL4 errv4),
    forall (EH4 : mv_h c4 = mv_h c3),
    forall (EA4 : mv_arena c4 = mv_arena c3),
    forall (K34 : dkeepA d3 d4),
    forall (MF4 : A_ksiteS.mfA 0 d3 d4),
    forall (DI4 : dinv d4),
    forall (INB4 : zlength inb <= Z.of_N (A_stageSo.scr_capA 0)),
    forall (INBR : Forall (λ b : Z, 0 <= b < 256) inb),
    forall (INBB : bytes_at psegs m5 (A1 + 16) (to_bytes inb)),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (MU45 : munch [(V_A F + 16, V_A F + 24); (V_A F + 168, V_A F + 176); (A1 + 16, A1 + 16 + Z.of_N (A_stageSo.scr_capA 0)); (ac_s1 F - A_stageSo.STAGE_STACK_A, ac_s1 F)] m4 m5),
    forall (WM45 : wmono psegs m4 m5),
    forall (V5 : VAT psegs m5 (V_A F) c4),
    forall (REL5 : vm_rel hp (ac_pay F) (ac_cfg F) d4 c4),
    forall (WF5 : vm_wf d4),
    forall (CH5 : arena_chain psegs m5 (mv_arena c4) (d_arena d4) LA4),
    forall (SCR5 : scratch_okA m5 d4 LA4),
    forall (HP5 : AHEAPa (ac_L F) RNG4 (psa_m s) (LBa F LA4 LBL4) m5),
    forall (LR5 : LIB m5 d4 (pws c4) LA4 LBL4),
    forall (AEF5 : aef_cells psegs PAEF_BLOCK PAEF_EXT m5 d4),
    forall (SO5 : stdout_file m5 (psa_so s)),
    forall (PAY5 : bytes_at psegs m5 (ac_pay F) (to_bytes (d_prog d4))),
    forall (CFG5 : bytes_at psegs m5 (ac_cfg F) (to_bytes (d_cfg d4))),
    forall (IB15 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB25 : ac_cfg F + zlength (d_cfg d4) <= ac_pay F),
    forall (IB35 : ac_pay F + zlength (d_prog d4) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (ERR5 : rw_cells psegs m5 RERRNO_A [C4 errv4]),
    forall (SPC5 : astdout_ptr_cells m5),
    forall (MI5 : mem_inv psegs m5),
    forall (STK5 : stk psegs m5 (ac_lo F) (ac_sp F)),
    forall (AUX5 : rauxv_okA m5 (ac_ab F)),
    forall (RTC5 : RtCellsA.rt_cellsA m5),
    forall (SZ05 : stk_shz0 psegs m5 (ac_sp F) ARM_STACK_A),
    forall (SW5 : stk_shw psegs m5 (ac_sp F) ARM_STACK_A),
    forall (SHZV5 : shz0 psegs m5 (V_A F) A_V_SIZE),
    forall (GLOB5 : glob_shzA m5),
    forall (VHU5 : vhull_okA RNG4 m5 (V_A F)),
    forall (PEN5 : PenvA.penvA RNG4 m5),
    forall (FP4 : fpA F RNG4),
    forall (FSTK4 : ExecF.rng RNG4 (ac_lo F) (ABase.al_top (ac_L F) - ac_lo F)),
    forall (FSTKS4 : ExecF.rng RNG4 (shadow_of (ac_lo F)) (shadow_of (ABase.al_top (ac_L F)) - shadow_of (ac_lo F))),
    forall (FIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FIMGS4 : ExecF.rng RNG4 (shadow_of 65536) (shadow_of 6529024 - shadow_of 65536)),
    forall (FAKR4 : AFake_iface.afake_rng (ac_L F) RNG4),
    forall (FV4 : ExecF.rng RNG4 (V_A F) A_V_SIZE),
    forall (FVS4 : ExecF.rng RNG4 (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))),
    forall (FFR4 : ExecF.rng RNG4 (ac_fr F) 2048),
    forall (FFRS4 : ExecF.rng RNG4 (shadow_of (ac_fr F)) 256),
    forall (RSo4 : ∀ o : Z, 0 <= o → o + 8 <= 672 → ExecF.rng RNG4 (ac_s1 F + o) 8),
    forall (RIMG4 : ExecF.rng RNG4 65536 (6529024 - 65536)),
    forall (FKK : 6529024 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= 2147446784 ∨ 17594333495296 <= ac_fr F ∧ ac_fr F + AFake_iface.fk_fsize cfk <= ATOP),
    forall (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB),
    forall (VE : V_A F = ac_fr F + 480),
    forall (AF5 : aframeA F T X4 hv sn st h2 fsv m5),
    forall (CSZL : Z.of_nat (cells_size [CB A_FK_LOCSZ LBS]) = 448),
    forall (CSZS : Z.of_nat (cells_size A_A24_sh.ib24_shcells_open) = 56),
    forall (LOC1 : rw_cells psegs m1 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]),
    forall (LOC2 : rw_cells psegs m2 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]),
    forall (LOC3 : rw_cells psegs m3 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]),
    forall (LOC4 : rw_cells psegs m4 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]),
    forall (LOC5 : rw_cells psegs m5 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]),
    forall (SHO2 : rw_cells psegs m2 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (SHO3 : rw_cells psegs m3 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (SHO4 : rw_cells psegs m4 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (SHO5 : rw_cells psegs m5 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open),
    forall (lj0 jst lj1 jc lj2 : list byte),
    forall (R05 : rw_cells psegs m5 (ac_fr F + 32) [CB 224 lj0]),
    forall (ST5c : rw_cells psegs m5 (ac_fr F + 256) [CB 112 jst]),
    forall (R15 : rw_cells psegs m5 (ac_fr F + 368) [CB 32 lj1]),
    forall (C5c : rw_cells psegs m5 (ac_fr F + 400) [CB 48 jc]),
    forall (R25 : rw_cells psegs m5 (ac_fr F + 448) [CB 32 lj2]),
    forall (ZST5 : shz0 psegs m5 (ac_fr F + 256) 112),
    forall (ZC5 : shz0 psegs m5 (ac_fr F + 400) 48),
    ImplA.implMDA RNG4 ((r <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, InfBack.inflateBackInit_m hk zstrm0 (8 + Z.of_N (Z.to_N b1 mod 8)) false);; match r with | (Some st0, z1, rc0) => if negb (rc0 =? Z_OK) then znote psa_so set_so_psa (DslBytes.s "inf_back init wb=" ++ sdecZ (8 + Z.of_N (Z.to_N b1 mod 8)) ++ DslBytes.s " rc=" ++ sdecZ rc0 ++ nl);;; ret DSL_LIBERR else t7 <- tget;; tput (zt_set_win t7 (InfBack.ibr_win (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)))));;; ' (_, rce) <- zliftD (amallocD RESV) afreeD req_fa G0 (λ hk : zhooks zghost, InfBack.inflateBackEnd_m hk (InfBack.ibr_s (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)))) z1);; znote psa_so set_so_psa (DslBytes.s "inf_back wb=" ++ sdecZ (8 + Z.of_N (Z.to_N b1 mod 8)) ++ DslBytes.s " in=" ++ udecZ (Z.of_nat (length (inb, d4).1)) ++ DslBytes.s " pre=" ++ sdecZ (if kf then 1 else 0) ++ DslBytes.s " rc=" ++ sdecZ (InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)))) ++ DslBytes.s " end=" ++ sdecZ rce ++ nl);;; znote psa_so set_so_psa (DslBytes.s "  outn=" ++ udecZ (ZArmsGen.ibo_total (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ DslBytes.s " calls=" ++ udecZ (ZArmsGen.ibo_calls (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ DslBytes.s " stopped=" ++ sdecZ (ZArmsGen.ibo_stopped (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ DslBytes.s " h=" ++ hex16 (ZArmsGen.ibo_h (InfBack.ibr_outs (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))))) ++ nl);;; ret (if InfBack.ibr_rc (if kf then InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) false (inb, d4).1 (true, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1)) else InfBack.inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out st0 (zt_win t7) true [] (false, (inb, d4).1) {| ZArmsGen.ibo_calls := 0; ZArmsGen.ibo_total := 0; ZArmsGen.ibo_stopped := 0; ZArmsGen.ibo_h := fnv_basis |} (Z.of_nat (length (inb, d4).1))) =? Z_STREAM_END then DSL_OK else DSL_LIBERR) | (None, _, rc0) => znote psa_so set_so_psa (DslBytes.s "inf_back init wb=" ++ sdecZ (8 + Z.of_N (Z.to_N b1 mod 8)) ++ DslBytes.s " rc=" ++ sdecZ rc0 ++ nl);;; ret DSL_LIBERR end) (inb, d4).2) s (λ (p : Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state), A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 24 d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 p s' RNG' ms') (MS (mkR (wz A_A24_walk.A24_RET_STAGE) (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 s0 (wz (ac_s1 F)) (wz (zlength inb)) e1 e2 e3 e4 e5 e6 e7 (wz (Z.land (u8_val c P) 7 + 8)) (wz (Z.of_N 24)) (wz (u8_val c1 P)) s5 (wz SHB) (wz (shadow_of (ac_fr F))) (wz 2) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) u3 u4 u5 u6) FR4 (ret_pc (wz A_A24_walk.A24_RET_STAGE)) fc4 None m5 (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV X4 AF LBS LOCB SHC DI ROOM PLP BOK BLE BSK NB0 RV14 FRM MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO P PAY CFG pb Ab nb EBUF IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1R FBL VLO38 ESPn b1 d1 EU1 UB1 c1 REL1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL KFV c3 REL3 WF3 K3 MF3 DI3 m1 MU1 WM1 MI1 SHO1 MO1 PR01 MC1 WFC PRE PB1 SHB1' SZV1 SZP1 RV1 RP1 VIM1 PL1 V1 STK1 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB BK BS BT INBL RPG VF0 VLO VS1 S10 S1H m2 y10 y12 y13 V2 PB2 MI2 SZP2 MU2 WM2 STK2 MC2 PR12 AL AH PD1 PLP1 WFC2 PRE2 PB2' SHB2' SZV2 SZP2' RV2 RP2 VIM2 PL2 LA2 LBL2 errv2 MO2 V2' SCR2 HP2 STK2' T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCI SCO SCD SCW J1 J2 J3 IN1 B1K B1T RSo RIMG AFSZ AF2 AFLO2 C488 NB1 m3 y12' V3 PB3 MI3 SZP3 MU3 WM3 STK3 MC3 PR23 LA3 LBL3 errv3 MO3 V3' REL3' WF3' SCR3 HP3 STK3' T13 T23 T33 T43 LA03 q1 q2 q3 q4 B1 B2 B3 B4 k1 k2 k3 ELA3 SCI3 SCO3 SCD3 SCW3 K13 K23 K33 INq1 INq4 Q1K Q1T Q4K Q4T AF3 AFLO3 C448 m4 MU4 WM4 MI4 V4 AF4 STK4 MC4 PR34 SCB SCI4 LA4 LBL4 errv4 MO4 PLP3 inb d4 RNG4 FPLE4 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR4 fc4 m5 c4 FRM4 MO5 EH4 EA4 K34 MF4 DI4 INB4 INBR INBB PR45 MU45 WM45 V5 REL5 WF5 CH5 SCR5 HP5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 SPC5 MI5 STK5 AUX5 RTC5 SZ05 SW5 SHZV5 GLOB5 VHU5 PEN5 FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE AF5 CSZL CSZS LOC1 LOC2 LOC3 LOC4 LOC5 SHO2 SHO3 SHO4 SHO5 lj0 jst lj1 jc lj2 R05 ST5c R15 C5c R25 ZST5 ZC5.
    (* ==== a24A_s4 (r2): s8 = n ; s5 = [s1 + 80] = &st ; __asan_memset(&st, 0, 112) ==== *)
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv m5 10 ltac:(lia) AF5) as ST80.
    cbn [nth AFrameWA.aflo_wordsS] in ST80. change (8 * Z.of_nat 10) with 80 in ST80.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A24_walk.a24A_s4 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m5 (wz (zlength inb)) (wz (ac_fr F + 256)));
      [ (destruct S1R as (S1a & S1b & S1c & S1d); lia)
      | (destruct S1R as (S1a & S1b & S1c & S1d); lia)
      | (exact ST80)
      | (exact (RSo4 80 ltac:(lia) ltac:(lia)))
      | ].
    (* ---- the memset call's premises ---- *)
    assert (MAPST : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m5 (ac_fr F + 256) 112).
    { intros x Hx. refine (A_armexitA.cells_someA m5 _ _ ST5c _ x _); [lia| cbn [cells_size csize]; lia]. }
    assert (SHZST : shz psegs m5 (ac_fr F + 256) 112) by (apply shz0_shz; [lia| lia| exact ZST5]).
    assert (AWST : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m5 (ac_fr F + 256) 112).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win.
      split; [unfold amem_rng, HIGHMEM_LO, SHB; (clear - FKK VSZK; lia)|].
      split; [lia|]. exists (64 * ((ac_fr F + 256) / 64)), (64 * ((ac_fr F + 368 + 63) / 64)).
      split; [rewrite Z.mul_comm, Z_mod_mult; reflexivity|]. split; [rewrite Z.mul_comm, Z_mod_mult; reflexivity|].
      split; [clear - FR32 FBL; Z.div_mod_to_equations; lia|]. split; [clear - FR32 FBL; Z.div_mod_to_equations; lia|].
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs. unfold shw.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_s0kit.wr_at_subS;
        [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_wr_at psegs m5 _ _ 56 SHO5 ltac:(rewrite CSZS; lia))| |].
      - (rewrite !shadow_of_div; clear - FR32 FBL; Z.div_mod_to_equations; lia).
      - (unfold nshz; rewrite !Z.shiftr_div_pow2 by (clear - FR32 FBL; Z.div_mod_to_equations; lia); change (2 ^ 3) with 8;
         rewrite Z2Nat.id by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
         rewrite !shadow_of_div; clear - FR32 FBL; Z.div_mod_to_equations; lia). }
    assert (SZW5 : shz0 psegs m5 (ac_s1 F - 4096) 4096).
    { unfold stk_shz0 in SZ05. eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs);
        [| | | | | exact SZ05]; unfold ARM_STACK_A in *; destruct S1R as (S1a & S1b & S1c & S1d); lia. }
    assert (MAPS5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m5 (ac_s1 F - 4096) 4096).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.stk_mapped m5 (ac_lo F) (ac_sp F) _ _ STK5);
        destruct S1R as (S1a & S1b & S1c & S1d); lia. }
    assert (RSW5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG4 (ac_s1 F - 4096) 4096).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK4| |];
        destruct S1R as (S1a & S1b & S1c & S1d); lia. }
    assert (RST5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG4 (ac_fr F + 256) 112)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR4| lia| lia]).
    assert (WSR5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG4 (ac_fr F + 256) 112).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS4| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF;
        rewrite shadow_of_div; rewrite !Z.shiftr_div_pow2 by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
        change (2 ^ 3) with 8; unfold SHB;
        (clear - FR32 FBL; Z.div_mod_to_equations; lia). }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (MSETF RNG4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR4 fc4 _ (ac_fr F + 256) 0 112);
        rewrite ?unsigned_lit by (destruct S1R as (S1a & S1b & S1c & S1d); lia);
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs;
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK, stk_shz0.
      all: first [ assumption | reflexivity | (f_equal; lia) | (intros _; split; assumption) | (intros _; assumption)
                 | (unfold HIGHMEM_LO; destruct S1R as (S1a & S1b & S1c & S1d); lia)
                 | (left; destruct S1R as (S1a & S1b & S1c & S1d); lia)
                 | (destruct S1R as (S1a & S1b & S1c & S1d); lia) ]. }
    intros ms6 POST6.
    destruct POST6 as (w0 & w1 & w2 & b1' & b2' & b3' & b4' & b5' & b6' & b7' & w3 & w4 & w5 & w6 & m6 & EMS6 & FL6 & AG6
                       & SZ6 & GR6 & MI6).
    subst ms6.
    change (seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs) with (seg_rom psegs).
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in SZ6, MI6.
    rewrite unsigned_lit in AG6, SZ6 by (destruct S1R as (S1a & S1b & S1c & S1d); lia).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in AG6, SZ6.
    (* ---- the invariant across memset (A_minvA.minvc_close_armLA over the second footprint: st, the call's stack
            window below s1, that window's shadow) ---- *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.agree_out_munch _ _ _ AG6) as MU56.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.fr_ivs stk_out] in MU56.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR6) as WM56.
    destruct S1R as (S1a & S1b & S1c & S1d).
    assert (NB6 : Z.of_nat (nshz (ac_s1 F - 4096) 4096) = 512).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (clear - A32 ESPn S1a; Z.div_mod_to_equations; lia).
      clear - A32 ESPn S1a. Z.div_mod_to_equations. lia. }
    rewrite NB6 in MU56.
    match type of MU56 with munch ?W _ _ => set (W56 := W) in MU56 end.
    assert (SSH : shadow_of (ac_s1 F - 4096) = (ac_s1 F - 4096) / 8 + SHB) by apply shadow_of_div.
    assert (DJ56 : forall A n, (A + n <= ac_fr F + 256 \/ ac_fr F + 256 + 112 <= A) ->
                     (A + n <= ac_s1 F - 4096 \/ ac_s1 F - 4096 + 4096 <= A) ->
                     (A + n <= shadow_of (ac_s1 F - 4096) \/ shadow_of (ac_s1 F - 4096) + 512 <= A) ->
                     disjoint_from W56 A n).
    { intros A0 n0 H1 H2 H3. subst W56. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (WA56 : warmLA F W56 []).
    { subst W56. apply warmLA_cons_loc; [unfold A_FK_LOC; lia| rewrite VE; unfold A_V_SIZE; lia|].
      apply warmLA_cons_stk; [lia| lia|].
      apply warmLA_cons_stksh; [| | apply warmLA_nil]; rewrite !shadow_of_div;
        (clear - S1a ESPn A32; Z.div_mod_to_equations; lia). }
    (* every heap block of the invariant at m5: apart from the fake frame (minvo_lwA's lines) *)
    assert (BF5 : forall b, In b (ac_lb F ++ LA4 ++ LBL4) ->
                  (ab3_addr b + ab3_size b <= ac_fr F
                   \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk <= ab3_addr b)
                  /\ ((AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2147446784)
                      \/ (17594333495296 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP))
                  /\ 1 <= ab3_size b).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP5
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INFK) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F LA4 LBL4 m5 _ HP5 Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      unfold ab3_addr, ab3_size in *. cbn in D, R1, R2 |- *. split; [lia| split; [exact R1| exact R2]]. }
    assert (ST6F : stk psegs m6 (ac_lo F) (ac_sp F))
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ASpKitW.stk_wmono_hi m5 m6 _ _ STK5 WM56 ltac:(lia)).
    assert (SO6 : stdout_file m6 (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W56 m5 m6); [exact SO5| exact MU56| exact WM56| |];
        (apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL S1a S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (SZ6F : stk_shz0 psegs m6 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0 in SZ05, SZ6 |- *. unfold ARM_STACK_A in *.
      assert (LOW : shz0 psegs m6 (ac_sp F - 131072) 126272).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 (ac_sp F - 131072) 131072
                      (ac_sp F - 131072) 126272 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ05) as W0.
        unfold shz0, u8ro in W0 |- *. eapply bytes_at_transport; [exact W0| exact MU56|]. rewrite repeat_length.
        (apply DJ56; rewrite ?SSH; unfold nshz, shadow_of, SHB in *; rewrite ?Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8;
         rewrite ?Z2Nat.id by (clear - A32 ESPn S1a S1b; Z.div_mod_to_equations; lia);
         clear - A32 ESPn S1a S1b S1c FBL FKK VSZK AL AH; Z.div_mod_to_equations; lia). }
      assert (HIGH : shz0 psegs m6 (ac_s1 F) 704).
      { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m5 (ac_sp F - 131072) 131072
                      (ac_s1 F) 704 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) SZ05) as W0.
        unfold shz0, u8ro in W0 |- *. eapply bytes_at_transport; [exact W0| exact MU56|]. rewrite repeat_length.
        (apply DJ56; rewrite ?SSH; unfold nshz, shadow_of, SHB in *; rewrite ?Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8;
         rewrite ?Z2Nat.id by (clear - A32 ESPn S1a S1b; Z.div_mod_to_equations; lia);
         clear - A32 ESPn S1a S1b S1c FBL FKK VSZK AL AH; Z.div_mod_to_equations; lia). }
      assert (LM : shz0 psegs m6 (ac_sp F - 131072) (126272 + 4096)).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
          [lia| lia| lia| clear - A32; Z.div_mod_to_equations; lia| clear - A32; Z.div_mod_to_equations; lia| lia| exact LOW|].
        replace (ac_sp F - 131072 + 126272) with (ac_s1 F - 4096) by lia. exact SZ6. }
      assert (LMH : shz0 psegs m6 (ac_sp F - 131072) (126272 + 4096 + 704)).
      { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_app;
          [lia| lia| lia| clear - A32; Z.div_mod_to_equations; lia| clear - A32; Z.div_mod_to_equations; lia| lia| exact LM|].
        replace (ac_sp F - 131072 + (126272 + 4096)) with (ac_s1 F) by lia. exact HIGH. }
      exact LMH. }
    assert (SCR6 : scratch_okA m6 d4 LA4).
    { eapply (A_hsiteA.scratch_okA_munchA W56 m5 m6 d4 d4 LA4); [exact SCR5| reflexivity| exact MU56| exact WM56| | | | |].
      1-4: (apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL S1a S1c AL AH; Z.div_mod_to_equations; lia).
      intros b Hb. destruct (BF5 b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (BB1 & BB2 & BB3).
      (apply DJ56; rewrite ?SSH; unfold SHB; clear - BB1 BB2 BB3 FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (V6 : VAT psegs m6 (V_A F) c4).
    { unfold VAT in *. eapply rw_cells_transport; [exact V5| exact MU56| exact WM56|]. rewrite vcells_size.
      (apply DJ56; rewrite ?SSH, ?VE; unfold VSIZE, SHB in *; clear - FBL FKK VSZK VLO38 S1a S1b S1c AL AH VE;
       Z.div_mod_to_equations; lia). }
    assert (MC6 : MemInvAc LIB hp AI glob_shzA F RNG4 d4 s m6 c4).
    { apply (A_minvA.minvc_close_armLA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG4 d4 d4 s s m5 m6 W56 [] c4 c4 LA4 LBL4 errv4 MO5 AOKS MU56 WM56 WA56 (fun iv H => match H with end));
        [ exact MI6 | exact ST6F | exact SO6 | reflexivity | exact SZ6F | exact SCR6 | exact V6 | exact REL5 | exact WF5
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (PR56 : presFA AI F (winArmA F) m5 m6)
      by exact (A_minvA.presF_armLA AI F RNG4 s LA4 LBL4 m5 m6 W56 [] HP5 AOKS MU56 WM56 WA56 (fun iv H => match H with end)).
    (* ==== r8: the cells after memset ==== *)
    assert (STZ6 : rw_cells psegs m6 (ac_fr F + 256) [CB 112 (repeat (Z_to_bv 8 0) 112)]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.filled_cells m6 (ac_fr F + 256) 112 FL6);
        [ eapply wr_at_transport;
            [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_wr_at psegs m5 _ _ 112 ST5c ltac:(cbn; lia))
            | exact WM56]
        | first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK FR32; lia) | lia ] | first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK FR32; lia) | lia ]
        | first [ (clear - S1a S1b S1c S1d AL AH FBL FKK VSZK FR32; lia) | lia ] ]. }
    assert (R06 : rw_cells psegs m6 (ac_fr F + 32) [CB 224 lj0]).
    { eapply rw_cells_transport; [exact R05| exact MU56| exact WM56|]. change (Z.of_nat (cells_size [CB 224 lj0])) with 224.
      (apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (R16 : rw_cells psegs m6 (ac_fr F + 368) [CB 32 lj1]).
    { eapply rw_cells_transport; [exact R15| exact MU56| exact WM56|]. change (Z.of_nat (cells_size [CB 32 lj1])) with 32.
      (apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (C6c : rw_cells psegs m6 (ac_fr F + 400) [CB 48 jc]).
    { eapply rw_cells_transport; [exact C5c| exact MU56| exact WM56|]. change (Z.of_nat (cells_size [CB 48 jc])) with 48.
      (apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (R26 : rw_cells psegs m6 (ac_fr F + 448) [CB 32 lj2]).
    { eapply rw_cells_transport; [exact R25| exact MU56| exact WM56|]. change (Z.of_nat (cells_size [CB 32 lj2])) with 32.
      (apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (SHO6 : rw_cells psegs m6 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { eapply rw_cells_transport; [exact SHO5| exact MU56| exact WM56|]. rewrite CSZS.
      (apply DJ56; rewrite ?SSH, ?SHF; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (ZST6 : shz0 psegs m6 (ac_fr F + 256) 112).
    { unfold shz0, u8ro in ZST5 |- *. eapply bytes_at_transport; [exact ZST5| exact MU56|]. rewrite repeat_length.
      (apply DJ56; rewrite ?SSH; unfold nshz, shadow_of, SHB in *; rewrite ?Z.shiftr_div_pow2 by (clear; lia); change (2 ^ 3) with 8;
       rewrite ?Z2Nat.id by (clear - FR32 FBL; Z.div_mod_to_equations; lia);
       clear - FR32 FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    assert (AF6 : aframeA F T X4 hv sn st h2 fsv m6).
    { apply (AFrameWA.aframe_keepA F T X4 hv sn st h2 fsv W56 m5 m6 FSV AF5 MU56 WM56).
      (apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL FKK VSZK S1a S1b S1c AL AH; Z.div_mod_to_equations; lia). }
    (* ---- the invariant at m6, opened; the facts a24A_s5 reads ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG4 d4 s m6 c4) MC6) as (LA6 & LBL6 & errv6 & MO6).
    pose proof MO6 as (V6' & REL6 & WF6 & CH6 & SCR6' & HP6 & LR6 & AEF6 & SO6' & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6
                       & SPC6 & MI6' & STK6 & AUX6 & RTC6 & SZ06 & SW6 & SHZV6 & GLOB6 & VHU6 & PEN6).
    fold (LBa F LA6 LBL6) in HP6.
    pose proof (LibRepAP.lr_fa_readyA_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m6 d4 (pws c4) LA6 LBL6 LR6)
      as FAR6.
    pose proof SCR6' as (T16 & T26 & T36 & T46 & LA06 & r1 & r2 & r3 & r4 & D1 & D2 & D3 & D4 & n1 & n2 & n3 & ELA6 & SCI6
                         & SCO6 & SCD6 & SCW6 & N16 & N26 & N36).
    assert (INr4 : In (r4, D4, 32784) LA6) by (rewrite ELA6; apply in_or_app; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA6 LBL6 m6 (r4, D4, 32784) HP6
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INr4)) as (R4K & _ & R4T).
    unfold ab3_addr, ab3_size in R4K, R4T. cbn [fst snd] in R4K, R4T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R4K.
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv m6 23 ltac:(lia) AF6) as C184.
    cbn [nth AFrameWA.aflo_wordsS] in C184. change (8 * Z.of_nat 23) with 184 in C184.
    pose proof (AFrameWA.aframe_wordA F T X4 hv sn st h2 fsv m6 56 ltac:(lia) AF6) as C448'.
    cbn [nth AFrameWA.aflo_wordsS] in C448'. change (8 * Z.of_nat 56) with 448 in C448'.
    assert (CST6 : rw_cells psegs m6 (ac_fr F + 256)
                     [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 (repeat (Z_to_bv 8 0) 24)]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Stdio_pure.rw_cells_recast; [exact STZ6| | |].
      - (vm_compute; repeat split; reflexivity).
      - (vm_compute; reflexivity).
      - reflexivity. }
    (* ==== a24A_s5: the two hooks into st (+ 64, + 72), inflateBackInit_(&st, wbits, the window, ZLIB_VERSION, 112) ==== *)
    eapply (A_A24_walk.a24A_s5 FR4 fc4 (ac_s1 F) (V_A F) _ RNG4 m6 (ac_fr F + 256) (D4 + 16)
              (wz (Z.land (u8_val c P) 7 + 8)) (wz 0) (wz 0) (wz 0) (repeat (Z_to_bv 8 0) 64) (repeat (Z_to_bv 8 0) 24));
      [ exact MI6 | first [ (clear - D4R; lia) | lia ] | first [ (clear - FBL AH; lia) | lia ] | first [ (clear - FBL AH; lia) | lia ]
      | first [ (clear - S1a S1b S1c S1d AL AH; lia) | lia ] | first [ (clear - S1a S1b S1c S1d AL AH; lia) | lia ]
      | left; first [ (clear - FBL S1a S1b S1c S1d AL AH; lia) | lia ]
      | (exact C184)
      | (exact C448')
      | exact FAR6 | exact SCW6 | exact CST6 | exact RIMG4 | exact RST5
      | exact (RSo4 184 ltac:(lia) ltac:(lia)) | exact (RSo4 448 ltac:(lia) ltac:(lia)) | ].
    intros m7 MU67 WM67 MI7 CST7.
    (* ---- the hooks' two words: a local write (A_inllwA.minvo_lwA) ---- *)
    destruct (A_inllwA.minvo_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG4 d4 s m6 m7 c4 LA6 LBL6
                errv6 [(ac_fr F + 256 + 64, ac_fr F + 256 + 80)] AOKS MO6 MU67 WM67 MI7
                ltac:(unfold A_inllwA.lw_piecesA; constructor; [cbn [fst snd]; left; unfold A_FK_LOC; rewrite VE; lia| constructor]))
      as (MO7 & PR67).
    (* ---- sc_in's cell (the staged input's pointer) carried m4 -> m7 ---- *)
    assert (SCI7 : rw_cells psegs m7 AddrA.d_sc_in [C8 (wz (A1 + 16))]).
    { assert (CS8 : Z.of_nat (cells_size [C8 (wz (A1 + 16))]) = 8) by reflexivity.
      eapply rw_cells_transport; [| exact MU67| exact WM67| rewrite CS8; cbn [disjoint_from]; split; [clear - FBL; lia| exact I]].
      eapply rw_cells_transport; [| exact MU56| exact WM56|
                                   rewrite CS8; apply DJ56; rewrite ?SSH; unfold SHB; clear - FBL S1a S1c AL AH;
                                   Z.div_mod_to_equations; lia].
      eapply rw_cells_transport; [exact SCI4| exact MU45| exact WM45|].
      rewrite CS8. change (Z.of_N (A_stageSo.scr_capA 0)) with 8192. unfold A_stageSo.STAGE_STACK_A.
      cbn [disjoint_from]. unfold VSIZE in *. clear - FBL S1a S1c AL VE VLO38 B1K.
      repeat split; try exact I; lia. }
    (* ---- sc_in's block at m6 is the stage's (D1 = A1): the two cells at m7 hold one word ---- *)
    assert (SCI6' : rw_cells psegs m7 AddrA.d_sc_in [C8 (wz (D1 + 16))]).
    { eapply rw_cells_transport; [exact SCI6| exact MU67| exact WM67|].
      change (Z.of_nat (cells_size [C8 (wz (D1 + 16))])) with 8. cbn [disjoint_from]. split; [clear - FBL; lia| exact I]. }
    assert (INr1 : In (r1, D1, 8208) LA6) by (rewrite ELA6; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA6 LBL6 m6 (r1, D1, 8208) HP6
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INr1)) as (R1K & _ & R1T).
    unfold ab3_addr, ab3_size in R1K, R1T. cbn [fst snd] in R1K, R1T.
    assert (ED1 : D1 = A1).
    { pose proof (C8_det24 m7 _ _ _ SCI6' (proj1 SCI7)) as E.
      apply (f_equal bv_unsigned) in E.
      rewrite !unsigned_lit in E by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
                                       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in *;
                                     clear - R1K R1T B1K B1T AH; lia).
      clear - E. lia. }
    (* ---- the staged input's block (p1, A1): apart from the fake frame; its bytes carried m5 -> m7 ---- *)
    assert (DFA1 : A1 + 8208 <= ac_fr F \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cfk <= A1).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                    (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl IN1)))))
                    (In_LBa_fk _ _ _ _ INFK) ltac:(discriminate)) as DJ.
      cbn in DJ. exact DJ. }
    assert (LINB : Z.of_nat (length (to_bytes inb)) <= 8192).
    { unfold to_bytes. rewrite length_map. pose proof INB4 as XI. change (Z.of_N (A_stageSo.scr_capA 0)) with 8192 in XI.
      unfold zlength in XI. exact XI. }
    assert (INBB7 : bytes_at psegs m7 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [| exact MU67| cbn [disjoint_from]; split; [| exact I];
                                   clear - DFA1 VSZK LINB B1K B1T; lia].
      eapply bytes_at_transport; [exact INBB| exact MU56|].
      apply DJ56; [clear - DFA1 VSZK LINB B1K B1T; lia| clear - LINB B1T S1a S1c AL; lia|
                   rewrite SSH; unfold SHB; clear - LINB B1K B1T S1a S1b S1c AL AH; Z.div_mod_to_equations; lia]. }
    (* ---- the arm-level preservation so far (m -> m7), then drop the facts of m .. m6 the rest does not read ---- *)
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winVA, winArmA, V_A, A_V_OFF, A_FK_LOC in *; lia).
    assert (PRm7 : presFA AI F (winArmA F) m m7).
    { eapply ASpPres.presFA_trans; [| exact PR67].
      eapply ASpPres.presFA_trans; [| exact PR56].
      eapply ASpPres.presFA_trans; [| exact (ASpPres.presFA_weaken AI F _ _ _ _ PR45 WVA)].
      eapply ASpPres.presFA_trans; [| exact (ASpPres.presFA_weaken AI F _ _ _ _ PR34 WVA)].
      eapply ASpPres.presFA_trans; [| exact (ASpPres.presFA_weaken AI F _ _ _ _ PR23 WVA)].
      eapply ASpPres.presFA_trans; [exact PR01| exact (ASpPres.presFA_weaken AI F _ _ _ _ PR12 WVA)]. }
    try clear PR01 PR12 PR23 PR34 PR45 PR56.
    try clear MC0 MC1 MC2 MC3 MC4. try clear MO0 MO1 MO2 MO3 MO4. try clear MO5.
    try clear V5 REL5 WF5 CH5 SCR5 HP5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 SPC5 MI5 STK5 AUX5 RTC5 SZ05 SW5 SHZV5
              GLOB5 VHU5 PEN5.
    try clear WFC PRE PB1 SHB1' SZV1 SZP1 RV1 RP1 VIM1 PL1 V1 STK1. try clear V2 PB2 MI2 SZP2 STK2.
    try clear WFC2 PRE2 PB2' SHB2' SZV2 SZP2' RV2 RP2 VIM2 PL2. try clear V2' SCR2 HP2 STK2'.
    try clear V3 PB3 MI3 SZP3 STK3 V3' REL3' WF3' SCR3 HP3 STK3'. try clear V4 STK4 MI4.
    try clear LOCB LOC1 LOC2 LOC3 LOC4 LOC5 SHC SHO1 SHO2 SHO3 SHO4 SHO5 ST5c R05 R15 C5c R25 ZST5 STZ6.
    try clear ST80 MAPST SHZST AWST SZW5 MAPS5 RSW5 WSR5.
    try clear AF AF2 AF3 AF4 AF5 C488 C448. try clear SCI SCI4 SCI6 SCI6' SCI3.
    try clear MU1 WM1 MU2 WM2 MU3 WM3 MU4 WM4 MU45 WM45 MU56 WM56 FL6 AG6 GR6.
    exact (inf_back_A_r9 F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV LBS DI ROOM PLP BOK BLE BSK NB0 RV14 FRM LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab nb EBUF IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1a S1b S1c S1d FBL VLO38 ESPn b1 d1 EU1 UB1 REL1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL KFV REL3 WF3 K3 MF3 DI3 m1 MI1 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB BK BS BT INBL RPG VF0 VLO VS1 S10 S1H m2 y10 y12 y13 AL AH PD1 PLP1 LA2 LBL2 errv2 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCO SCD SCW J1 J2 J3 IN1 B1K B1T RSo RIMG AFSZ AFLO2 NB1 m3 y12' LA3 LBL3 errv3 T13 T23 T33 T43 LA03 q1 q2 q3 q4 B1 B2 B3 B4 k1 k2 k3 ELA3 SCO3 SCD3 SCW3 K13 K23 K33 INq1 INq4 Q1K Q1T Q4K Q4T AFLO3 SCB LA4 LBL4 errv4 PLP3 inb d4 RNG4 FPLE4 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR4 fc4 m5 c4 FRM4 EH4 EA4 K34 MF4 DI4 INB4 INBR INBB FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE CSZL CSZS lj0 jst lj1 jc lj2 ZC5 RST5 w0 w1 w2 b1' b2' b3' b4' b5' b6' b7' w3 w4 w5 w6 m6 SZ6 MI6 NB6 SSH DJ56 WA56 BF5 ST6F SO6 SZ6F SCR6 V6 MC6 R06 R16 C6c R26 SHO6 ZST6 AF6 LA6 LBL6 errv6 MO6 V6' REL6 WF6 CH6 SCR6' HP6 LR6 AEF6 SO6' PAY6 CFG6 IB16 IB26 IB36 ERR6 SPC6 MI6' STK6 AUX6 RTC6 SZ06 SW6 SHZV6 GLOB6 VHU6 PEN6 FAR6 T16 T26 T36 T46 LA06 r1 r2 r3 r4 D1 D2 D3 D4 n1 n2 n3 ELA6 SCO6 SCD6 SCW6 N16 N26 N36 INr4 R4K R4T C184 C448' CST6 m7 MU67 WM67 MI7 CST7 MO7 PR67 SCI7 INr1 R1K R1T ED1 DFA1 LINB INBB7 WVA PRm7).
  Qed.

  Theorem inf_back_A : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf LIB hp AI glob_shzA 24%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] BOK BLE BSK NB0 RV14 -> -> -> FRM.
    unfold arm_actA.
    (* ==== the split: the walk to the clamp entry (+ 0x58e8, a24A_fail / a24A_fin), then       's close ==== *)
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s (fun p s' RNG' ms' =>
                A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 24%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0
                  p s' RNG' ms')).
    2: { intros a d' s' RNG' ms' HQ. cbv beta in HQ.
         exact (A_tr_closeA.arm_clampQ_closeA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
                  F RNG 24%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0 AOK ESP eq_refl BOK BLE BSK
                  a d' s' RNG' ms' HQ). }
    (* ---- open the invariant ---- *)
    pose proof MC as MC0.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    pose proof (actx_okA_site F AOK) as AOKS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SMF3 & _ & _ & _ & _ & _ & SMF0 & _).
    destruct (A38_kitA.layout38A F AOK ESP) as (S1R & FBL & VLO38). unfold VSIZE in VLO38. unfold ARM_STACK_A in S1R.   (*            r2 layout38A:        = ARM_STACK_A - 704 *)
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    (* ---- the model: the choice and the flag (the patched text's l.1153-1167) ---- *)
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 24%N d) with (zstepD 24%N d).
    rewrite Z24. unfold ZArmsGen.op_inf_back.
    set (P := to_bytes (d_prog d)) in *.
    apply (implMDA_run_bind RNG (DslPrimD.dsl_choice 8) (choiceDA 8)); [intros st0; apply dsl_choice_runA|].
    pose proof (u8_simA hp (ac_pay F) (ac_cfg F) d c REL WF) as (UB1 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PS1.
    pose proof (prstep_dinv _ _ PS1 RM1 DI) as DI1. pose proof (prstep_mf _ _ PS1 RM1) as MF1.
    unfold choiceDA. destruct (u8DA d) as [b1 d1] eqn:EU1. cbn [fst snd N.eqb] in UB1, REL1, WF1, K1, DI1, MF1, PS1 |- *.
    set (c1 := set_pc c (u8_pc c)) in *.
    pose proof (mf_pcfe _ _ _ MF1) as PC1.
    apply (implMDA_run_bind RNG DslPrimD.dsl_flag flagD); [intros st0; apply dsl_flag_run|].
    pose proof (flag_sim hp (ac_pay F) (ac_cfg F) d1 c1 REL1 WF1) as (KFV & REL3 & WF3 & K3).
    pose proof (flagD_mf d1 PC1) as MF3. pose proof (flagD_dinv d1 DI1) as DI3.
    destruct (flagD d1) as [kf d3] eqn:EFL. cbn [fst snd] in KFV, REL3, WF3, K3, MF3, DI3 |- *.
    (* ==== the machine ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    (* ---- the locals: afkA opened into its two parts ---- *)
    destruct AK as ((LBS & LOCB) & SHC).
    (* ==== a24A_open: st's and c's shadow (SF + 32 .. SF + 56) f8 -> 00 ==== *)
    unfold arm_regsA. change (A_ARM_ENTRY 24) with A_A24_walk.A24_ENTRY.
    eapply (A_A24_sh.a24A_open FR fc (ac_s1 F) (V_A F) (shadow_of (ac_fr F)) _ RNG m);
      [ (pose proof (V_below_frame24 F AOK ESP) as (VF0 & _); rewrite shadow_of_div; unfold SHB;
         Z.div_mod_to_equations; lia)
      | (rewrite shadow_of_div; unfold amem_rng, SHB, HIGHMEM_LO in *; Z.div_mod_to_equations; lia)
      | exact MI | exact SHC
      | (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS| lia| lia])
      | ].
    intros m1 MU1 WM1 MI1 SHO1.
    (* the invariant across the shadow run (A_inllwA.minvo_lwA, over arm 5's five Section laws) *)
    destruct (A_inllwA.minvo_lwA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF F RNG d s m m1 c LA LBL errv
                [(shadow_of (ac_fr F) + 32, shadow_of (ac_fr F) + 56)] AOKS MO0 MU1 WM1 MI1
                ltac:(unfold A_inllwA.lw_piecesA; constructor;
                      [cbn [fst snd]; right; unfold A_FK_LSH_LO, A_FK_LSH_HI; lia| constructor]))
      as (MO1 & PR01).
    (* ---- the reader's premises at m1 (ArmReadA.rd_pre_ofA over the invariant closed at m1) ---- *)
    pose proof (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m1 c)
                  (ex_intro _ LA (ex_intro _ LBL (ex_intro _ errv MO1)))) as MC1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA _ RNG d s m1 c AOKS MC1 PLP)
      as (WFC & PRE & PB1 & SHB1' & SZV1 & SZP1 & RV1 & RP1 & VIM1 & PL1).
    pose proof MO1 as (V1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK1 & _).
    (* the program in the input buffer: its range and its shadow's in the footprint (arm 25's lines) *)
    fold (LBa F LA LBL) in HP.
    pose proof AOKS as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB).
    pose proof (blkA_range AI _ _ _ F LA LBL m (ac_buf F) HP (in_or_app _ _ _ (or_introl INB))) as (BK & BS & BT).
    destruct (ac_buf F) as [[pb Ab] nb] eqn:EBUF.
    unfold ab3_addr, ab3_size in BK, BS, BT, IB1, IB3. cbn [fst snd] in BK, BS, BT, IB1, IB3.
    assert (INBL : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb) (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap pb) Ab nb) with (to_ablock (pb, Ab, nb)).
      apply In_LBa_l. apply in_or_app. left. exact INB. }
    pose proof (A_hsiteA.blk_rng_subA AI _ _ _ _ _ pb Ab nb (mv_prog c) (mv_prog_len c) HP INBL) as RPG.
    rewrite E1, E2 in RPG. unfold zlength in *.
    pose proof (V_below_frame24 F AOK ESP) as (VF0 & VLO & VS1 & S10 & S1H).
    (* ==== a24A_s1: the first byte, the window bits s2 = 8 + (b & 7) ==== *)
    eapply (A_A24_walk.a24A_s1 FR fc (ac_s1 F) (V_A F) _ RNG m1 c P);
      [ exact V1 | exact PB1 | exact MI1 | exact PRE | exact PL1 | exact SZP1 | exact RV1 | exact RP1 | exact FV
      | rewrite E1, E2; apply RPG; unfold zlength in *; lia
      | rewrite E1, E2; apply RPG; unfold zlength in *; lia
      | ].
    intros m2 y10 y12 y13 V2 PB2 MI2 SZP2 MU2 WM2.
    (* the invariant at d1 / m2 / c1 (A38_kitA.minvc_vwV38: no afkA; V's pc cell only) *)
    assert (STK2 : stk psegs m2 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK1| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold A_V_SIZE in *. split; [right; lia| exact I]. }
    destruct (A38_kitA.minvc_vwV38 AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d d1 s m1 m2 [(V_A F + 16, V_A F + 24)] c c1
                LA LBL errv MO1 AOKS MU2 WM2) as (MC2 & PR12).
    { apply A38_kitA.warmA_V38. constructor; [cbn [fst snd]; unfold A_V_SIZE; lia| constructor]. }
    { constructor; [left; cbn [fst snd]; unfold A_V_SIZE; lia| constructor]. }
    { exact MI2. }
    { exact STK2. }
    { exact V2. }
    { exact REL1. }
    { exact WF1. }
    { exact K1. }
    { reflexivity. }
    { reflexivity. }
    (* ---- the facts a24A_s2 reads at m2 ---- *)
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (PD1 : to_bytes (d_prog d1) = P) by (unfold P; destruct K1 as (X1 & _); rewrite X1; reflexivity).
    rewrite PD1 in KFV, REL3.
    assert (PLP1 : 0 < zlength (d_prog d1)) by (destruct K1 as (X1 & _); rewrite X1; exact PLP).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ArmReadA.rd_pre_ofA LIB hp AI glob_shzA _ RNG d1 s m2 c1 AOKS MC2 PLP1)
      as (WFC2 & PRE2 & PB2' & SHB2' & SZV2 & SZP2' & RV2 & RP2 & VIM2 & PL2).
    rewrite PD1 in PRE2, PB2'.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d1 s m2 c1) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (V2' & _ & _ & _ & SCR2 & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK2' & _).
    fold (LBa F LA2 LBL2) in HP2.
    pose proof SCR2 as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCI & SCO & SCD
                        & SCW & J1 & J2 & J3).
    assert (IN1 : In (p1, A1, 8208) LA2) by (rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA2 LBL2 m2 (p1, A1, 8208) HP2
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact IN1)) as (B1K & _ & B1T).
    unfold ab3_addr, ab3_size in B1K, B1T. cbn [fst snd] in B1K, B1T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B1K.
    destruct (A38_kitA.frame_rngs38A F RNG AOK ESP FP) as (RSo & RIMG).
    (* the frame at m2 and its word 488 (r2; 11-15 464) *)
    assert (AFSZ : Z.of_nat (cells_size (aframe_cells (ac_fr F) T X hv sn st h2 fsv)) = 704)
      by (rewrite (AFrameWA.aframe_sizeA (ac_fr F) T X hv sn st h2 fsv FSV); reflexivity).
    assert (AF2 : aframeA F T X hv sn st h2 fsv m2).
    { unfold aframeA in *.
      eapply rw_cells_transport; [| exact MU2| exact WM2| cbn [disjoint_from]; rewrite AFSZ; split; [lia| exact I]].
      eapply rw_cells_transport; [exact AF| exact MU1| exact WM1|].
      cbn [disjoint_from]. rewrite AFSZ. rewrite shadow_of_div. unfold SHB in *.
      split; [| exact I]. destruct S1R as (S1a & S1b & S1c & S1d). Z.div_mod_to_equations. lia. }
    pose proof AF2 as AF2c. unfold aframeA, aframe_cells in AF2c.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in AF2c.
    destruct AF2c as [AFLO2 _]. unfold aflo_cells in AFLO2.
    pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 61 AFLO2)) as C488.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C488.
    change (Z.of_nat 488) with 488 in C488.
    assert (NB1 : mv_nbits c1 = 0).
    { pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ENB).
      subst c1. cbn. rewrite ENB. exact NB0. }
    (* ==== a24A_s2: THE FLAG (the second byte; bits := byte >> 1, count := 7), a1 = sc_in ==== *)
    eapply (A_A24_walk.a24A_s2 FR fc (ac_s1 F) (V_A F) _ RNG m2 (A1 + 16) c1 P);
      [ exact V2 | exact PB2' | exact MI2 | exact PRE2 | exact PL2 | exact SZP2' | exact RV2 | exact RP2 | exact FV
      | (replace (mv_prog c1) with (mv_prog c) by reflexivity; replace (mv_prog_len c1) with (mv_prog_len c) by reflexivity;
         rewrite E1, E2; apply RPG; unfold zlength in *; lia)
      | (replace (mv_prog c1) with (mv_prog c) by reflexivity; replace (mv_prog_len c1) with (mv_prog_len c) by reflexivity;
         rewrite E1, E2; apply RPG; unfold zlength in *; lia)
      | (unfold HIGHMEM_LO in *; lia)
      | (destruct S1R as (S1a & S1b & S1c & S1d); unfold HIGHMEM_LO in *; lia)
      | (destruct S1R as (S1a & S1b & S1c & S1d); lia)
      | (left; unfold VSIZE; lia)
      | exact VIM2
      | (exact C488)
      | exact SCI
      | (exact (RSo 488 ltac:(lia) ltac:(lia)))
      | exact RIMG
      | ].
    intros m3 y12' V3 PB3 MI3 SZP3 MU3 WM3.
    rewrite <- (A38_kitA.flag_vmc_nb0 c1 P NB1) in V3.
    set (c3 := flag_vmc c1 P) in *.
    (* the invariant at d3 / m3 / c3 (minvc_vwV38: V's pc cell and the reservoir cells) *)
    assert (STK3 : stk psegs m3 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact STK2| exact MU3| exact WM3|].
      cbn [disjoint_from]. unfold A_V_SIZE in *. split; [right; lia| split; [right; lia| exact I]]. }
    destruct (A38_kitA.minvc_vwV38 AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d1 d3 s m2 m3
                [(V_A F + 16, V_A F + 24); (V_A F + 576, V_A F + 584)] c1 c3 LA2 LBL2 errv2 MO2 AOKS MU3 WM3)
      as (MC3 & PR23).
    { apply A38_kitA.warmA_V38.
      constructor; [cbn [fst snd]; unfold A_V_SIZE; lia| constructor; [cbn [fst snd]; unfold A_V_SIZE; lia| constructor]]. }
    { constructor; [left; cbn [fst snd]; unfold A_V_SIZE; lia|
                    constructor; [left; cbn [fst snd]; unfold A_V_SIZE; lia| constructor]]. }
    { exact MI3. }
    { exact STK3. }
    { exact V3. }
    { exact REL3. }
    { exact WF3. }
    { exact K3. }
    { reflexivity. }
    { reflexivity. }
    (* ---- the scratch layer at m3: sc_in and sc_win (the patched l.1411-1427) ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d3 s m3 c3) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof MO3 as (V3' & REL3' & WF3' & _ & SCR3 & HP3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & STK3' & _).
    fold (LBa F LA3 LBL3) in HP3.
    pose proof SCR3 as (T13 & T23 & T33 & T43 & LA03 & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA3 & SCI3
                        & SCO3 & SCD3 & SCW3 & K13 & K23 & K33).
    assert (INq1 : In (q1, B1, 8208) LA3) by (rewrite ELA3; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (INq4 : In (q4, B4, 32784) LA3) by (rewrite ELA3; apply in_or_app; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 (q1, B1, 8208) HP3
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INq1)) as (Q1K & _ & Q1T).
    pose proof (blkA_range AI _ _ _ F LA3 LBL3 m3 (q4, B4, 32784) HP3
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INq4)) as (Q4K & _ & Q4T).
    unfold ab3_addr, ab3_size in Q1K, Q1T, Q4K, Q4T. cbn [fst snd] in Q1K, Q1T, Q4K, Q4T.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in Q1K, Q4K.
    (* the frame at m3: word 448 (r2; 11-15 432 and 496) *)
    assert (AF3 : aframeA F T X hv sn st h2 fsv m3).
    { unfold aframeA in *.
      eapply rw_cells_transport; [exact AF2| exact MU3| exact WM3|].
      cbn [disjoint_from]. rewrite AFSZ. split; [lia| split; [lia| exact I]]. }
    pose proof AF3 as AF3c. unfold aframeA, aframe_cells in AF3c.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs _ _ _ _)) in AF3c.
    destruct AF3c as [AFLO3 _]. unfold aflo_cells in AFLO3.
    pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 56 AFLO3)) as C448.
    cbn [firstn skipn map cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C448.
    change (Z.of_nat 448) with 448 in C448.
    (* ==== a24A_s3 (r2): s8 = 2 ; sc_in / sc_win nonzero ; stage_bytes(V, sc_in, 8192, K_ZBUF) ==== *)
    eapply (A_A24_walk.a24A_s3 FR fc (ac_s1 F) (V_A F) _ RNG m3 (A1 + 16) (B4 + 16));
      [ lia | lia
      | (destruct S1R as (S1a & S1b & S1c & S1d); unfold HIGHMEM_LO in *; lia)
      | (destruct S1R as (S1a & S1b & S1c & S1d); lia)
      | (exact C448)
      | exact SCW3
      | (exact (RSo 448 ltac:(lia) ltac:(lia)))
      | exact RIMG
      | ].
    (* r2: s3 stores nothing (the op index stays in s3): the 11-15 names past its 496 store, at m3 *)
    set (m4 := m3).
    pose proof (munch_refl [(ac_s1 F + 496, ac_s1 F + 504)] m3) as MU4. pose proof (wmono_refl psegs m3) as WM4.
    pose proof MI3 as MI4.
    (* the 496 store closed (minvc_vwV38 over the stack window: the same model state and V record) *)
    assert (V4 : VAT psegs m4 (V_A F) c3).
    { unfold VAT in *. eapply rw_cells_transport; [exact V3| exact MU4| exact WM4|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold VSIZE. split; [left; lia| exact I]. }
    pose proof AF3 as AF4.   (* r2: no 496 store *)
    set (X4 := X) in *.
    assert (STK4 : stk psegs m4 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T X4 hv sn st h2 fsv [(ac_s1 F + 496, ac_s1 F + 504)] m3 m4 FSV ESP
               ltac:(destruct S1R as (S1a & _); lia) STK3 MU4 WM4); [| exact AF4].
      cbn [disjoint_from]. split; [left; lia| exact I]. }
    destruct (A38_kitA.minvc_vwV38 AI glob_shzA GS_ACI ACI_FILE ACI_BUF F RNG d3 d3 s m3 m4
                [(ac_s1 F + 496, ac_s1 F + 504)] c3 c3 LA3 LBL3 errv3 MO3 AOKS MU4 WM4)
      as (MC4 & PR34).
    { apply warmA_cons_stk; [destruct S1R as (S1a & _); lia| unfold A_TRF_SIZE in *; lia| apply warmA_nil]. }
    { constructor; [right; cbn [fst snd]; destruct S1R as (S1a & _); unfold A_TRF_SIZE in *; lia| constructor]. }
    { exact MI4. }
    { exact STK4. }
    { exact V4. }
    { exact REL3'. }
    { exact WF3'. }
    { unfold A_hsiteA.dkeepA; repeat split; reflexivity. }
    { reflexivity. }
    { reflexivity. }
    (* ---- sc_in's cell (m2's, with A1) at m4: the image cell is apart from V's cells and the frame word ---- *)
    assert (SCB : AddrA.d_sc_in + 8 <= AddrA.img_hi) by (vm_compute; intros HC; discriminate HC).
    assert (SCI4 : rw_cells psegs m4 AddrA.d_sc_in [C8 (wz (A1 + 16))]).
    { eapply rw_cells_transport;
        [| exact MU4| exact WM4| cbn [disjoint_from]; cbn [cells_size csize Z.of_nat Pos.of_succ_nat]; split; [left; lia| exact I]].
      eapply rw_cells_transport;
        [exact SCI| exact MU3| exact WM3| cbn [disjoint_from]; cbn [cells_size csize Z.of_nat Pos.of_succ_nat];
                                          split; [left; lia| split; [left; lia| exact I]]]. }
    (* ---- at the stage call: the model's t <- zget and its scratch test (op_inf_back's SKIP branch is dead) ---- *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (d_t d0, d0))); [intros s0'; reflexivity|].
    cbn [fst snd].
    rewrite T13, T43. cbn [andb negb]. cbv beta iota zeta.
    (* ==== inb <- stage SC_IN K_ZBUF (STAGE, the opened site at F, sp = s1) ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d3 s m4 c3) MC4) as (LA4 & LBL4 & errv4 & MO4).
    assert (PLP3 : 0 < zlength (d_prog d3))
      by (destruct K1 as (X1 & _); destruct K3 as (X3 & _); rewrite X3, X1; exact PLP).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (STAGE F RNG d3 s m4 c3 LA4 LBL4 errv4 0%nat (A1 + 16) K_ZBUF (ac_s1 F));
        [ exact AOKS | exact FP | exact MO4 | exact DI3 | exact PLP3 | lia | exact SCI4 | lia
        | right; reflexivity
        | (unfold ARM_STACK_A, A_stageSo.STAGE_STACK_A in *; destruct S1R as (S1a & _); lia)
        | (unfold A_TRF_SIZE in *; lia)
        | (clear - A32 ESPn; Z.div_mod_to_equations; lia)
        | (unfold A_A24_walk.A24_RET_STAGE; rewrite unsigned_lit by (cbn; lia); reflexivity)
        | exact FRM ]. }
    cbv beta. intros [inb d4] st4 RNG4 ms4 (FPLE4 & -> & PO4).
    cbv beta iota delta [A_stageSo.stage_postAo] in PO4.
    destruct PO4 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR4 & fc4 & m5 & c4
                     & -> & FRM4 & MO5 & EH4 & EA4 & K34 & MF4 & DI4 & INB4 & INBR & INBB & PR45 & MU45 & WM45).
    (* ==== r7: back from stage_bytes; the facts at m5 ==== *)
    pose proof MO5 as (V5 & REL5 & WF5 & CH5 & SCR5 & HP5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35 & ERR5
                       & SPC5 & MI5 & STK5 & AUX5 & RTC5 & SZ05 & SW5 & SHZV5 & GLOB5 & VHU5 & PEN5).
    fold (LBa F LA4 LBL4) in HP5.
    assert (FP4 : fpA F RNG4) by (eapply ArmFrameA.fpA_mono; [exact FPLE4| exact FP]).
    pose proof FP4 as (FSTK4 & FSTKS4 & FIMG4 & FIMGS4 & FAKR4 & FV4 & FVS4 & FFR4 & FFRS4).
    destruct (A38_kitA.frame_rngs38A F RNG4 AOK ESP FP4) as (RSo4 & RIMG4).
    destruct VLOC0 as (cfk & INFK & VSZK).
    pose proof (FKA _ INFK) as FKK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKK.
    unfold A_V_OFF, A_V_SIZE in VSZK.
    assert (SHF : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (VE : V_A F = ac_fr F + 480) by reflexivity.
    assert (AF5 : aframeA F T X4 hv sn st h2 fsv m5).
    { apply (AFrameWA.aframe_keepA F T X4 hv sn st h2 fsv _ m4 m5 FSV AF4 MU45 WM45).
      change (Z.of_N (A_stageSo.scr_capA 0)) with 8192. unfold A_stageSo.STAGE_STACK_A.
      cbn [disjoint_from]. destruct S1R as (S1a & S1b & S1c & S1d). unfold VSIZE in *.
      (repeat split; try exact I; lia). }
    (* ---- the locals' junk run (LOCB) and the open shadow (SHO1) carried to m5 (the LOCAL form) ---- *)
    assert (CSZL : Z.of_nat (cells_size [CB A_FK_LOCSZ LBS]) = 448) by reflexivity.
    assert (CSZS : Z.of_nat (cells_size A_A24_sh.ib24_shcells_open) = 56) by (vm_compute; reflexivity).
    assert (LOC1 : rw_cells psegs m1 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]).
    { eapply rw_cells_transport; [exact LOCB| exact MU1| exact WM1|]. rewrite CSZL. cbn [disjoint_from].
      split; [| exact I]. rewrite SHF. unfold A_FK_LOC, SHB.
      (clear - FKK VSZK; Z.div_mod_to_equations; lia). }
    assert (LOC2 : rw_cells psegs m2 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]).
    { eapply rw_cells_transport; [exact LOC1| exact MU2| exact WM2|]. rewrite CSZL. cbn [disjoint_from].
      rewrite VE. unfold A_FK_LOC. split; [lia| exact I]. }
    assert (LOC3 : rw_cells psegs m3 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]).
    { eapply rw_cells_transport; [exact LOC2| exact MU3| exact WM3|]. rewrite CSZL. cbn [disjoint_from].
      rewrite VE. unfold A_FK_LOC. split; [lia| split; [lia| exact I]]. }
    assert (LOC4 : rw_cells psegs m4 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]).
    { eapply rw_cells_transport; [exact LOC3| exact MU4| exact WM4|]. rewrite CSZL. cbn [disjoint_from].
      unfold A_FK_LOC. destruct S1R as (S1a & S1b & S1c & S1d). split; [lia| exact I]. }
    assert (LOC5 : rw_cells psegs m5 (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ LBS]).
    { apply (A_inllwA.lw_keepVA AI F m4 m5 _ _ AOKS PR45 LOC4). left. rewrite CSZL. unfold A_FK_LOC. rewrite VE. lia. }
    assert (SHO2 : rw_cells psegs m2 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { eapply rw_cells_transport; [exact SHO1| exact MU2| exact WM2|]. rewrite CSZS. cbn [disjoint_from].
      split; [| exact I]. rewrite SHF, VE. unfold SHB.
      (clear - FKK VSZK; Z.div_mod_to_equations; lia). }
    assert (SHO3 : rw_cells psegs m3 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { eapply rw_cells_transport; [exact SHO2| exact MU3| exact WM3|]. rewrite CSZS. cbn [disjoint_from].
      rewrite SHF, VE. unfold SHB.
      (clear - FKK VSZK; split; [Z.div_mod_to_equations; lia| split; [Z.div_mod_to_equations; lia| exact I]]). }
    assert (SHO4 : rw_cells psegs m4 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { eapply rw_cells_transport; [exact SHO3| exact MU4| exact WM4|]. rewrite CSZS. cbn [disjoint_from].
      rewrite SHF. unfold SHB. destruct S1R as (S1a & S1b & S1c & S1d).
      (clear - FKK VSZK S1a S1c AL AH; split; [Z.div_mod_to_equations; lia| exact I]). }
    assert (SHO5 : rw_cells psegs m5 (shadow_of (ac_fr F) + 4) A_A24_sh.ib24_shcells_open).
    { apply (A_inllwA.lw_keepVA AI F m4 m5 _ _ AOKS PR45 SHO4). right. rewrite CSZS. unfold A_FK_LSH_LO, A_FK_LSH_HI. lia. }
    destruct (loc_split24 m5 (ac_fr F) LBS LOC5) as (lj0 & jst & lj1 & jc & lj2 & R05 & ST5c & R15 & C5c & R25).
    destruct (shz_open24 m5 (ac_fr F) SHO5 ltac:(lia) FR32) as (ZST5 & ZC5).
    exact (inf_back_A_s4 F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m AOK ESP FP c MC FSV AF LBS LOCB SHC DI ROOM PLP BOK BLE BSK NB0 RV14 FRM MC0 LA LBL errv V REL WF CH SCR HP LR AEF SO PAY CFG pb Ab nb EBUF IB1 IB2 IB3 ERR SPC MI STK AUX RTC SZ0 SW SHZV GLOB VHU PEN MO0 AOKS FSTK FSTKS FIMG FIMGS FAKR FV FVS FFR FFRS E1 E2 E3 E4 E5 Erest RM1 RM2 RM3 SMF3 SMF0 S1R FBL VLO38 ESPn b1 d1 EU1 UB1 REL1 WF1 K1 PS1 DI1 MF1 PC1 kf d3 EFL KFV REL3 WF3 K3 MF3 DI3 m1 MU1 WM1 MI1 SHO1 MO1 PR01 MC1 WFC PRE PB1 SHB1' SZV1 SZP1 RV1 RP1 VIM1 PL1 V1 STK1 A32 ALO ALS AAB AB47 FR32 INB TOP FKR FKA cfk INFK VSZK UZ2 UZ1 RV VIM VAB BK BS BT INBL RPG VF0 VLO VS1 S10 S1H m2 y10 y12 y13 V2 PB2 MI2 SZP2 MU2 WM2 STK2 MC2 PR12 AL AH PD1 PLP1 WFC2 PRE2 PB2' SHB2' SZV2 SZP2' RV2 RP2 VIM2 PL2 LA2 LBL2 errv2 MO2 V2' SCR2 HP2 STK2' T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 ELA SCI SCO SCD SCW J1 J2 J3 IN1 B1K B1T RSo RIMG AFSZ AF2 AFLO2 C488 NB1 m3 y12' V3 PB3 MI3 SZP3 MU3 WM3 STK3 MC3 PR23 LA3 LBL3 errv3 MO3 V3' REL3' WF3' SCR3 HP3 STK3' T13 T23 T33 T43 LA03 q1 q2 q3 q4 B1 B2 B3 B4 k1 k2 k3 ELA3 SCI3 SCO3 SCD3 SCW3 K13 K23 K33 INq1 INq4 Q1K Q1T Q4K Q4T AF3 AFLO3 C448 MU4 WM4 MI4 V4 AF4 STK4 MC4 PR34 SCB SCI4 LA4 LBL4 errv4 MO4 PLP3 inb d4 RNG4 FPLE4 u0 u1 u2 e1 e2 e3 e4 e5 e6 e7 u3 u4 u5 u6 FR4 fc4 m5 c4 FRM4 MO5 EH4 EA4 K34 MF4 DI4 INB4 INBR INBB PR45 MU45 WM45 V5 REL5 WF5 CH5 SCR5 HP5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 SPC5 MI5 STK5 AUX5 RTC5 SZ05 SW5 SHZV5 GLOB5 VHU5 PEN5 FP4 FSTK4 FSTKS4 FIMG4 FIMGS4 FAKR4 FV4 FVS4 FFR4 FFRS4 RSo4 RIMG4 FKK SHF VE AF5 CSZL CSZS LOC1 LOC2 LOC3 LOC4 LOC5 SHO2 SHO3 SHO4 SHO5 lj0 jst lj1 jc lj2 R05 ST5c R15 C5c R25 ZST5 ZC5).
  Qed.
  (** the exit path's cells (ArmStmtA's Section Variable;                's) *)
  Variable exit_kitA : mem -> Prop.
  (** the budget lift's two pure model facts for op 24 (   ; the composition discharges them,    ) *)
  Hypothesis BK24 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 24%N.
  Hypothesis BKK24 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 24%N.

  (**                 edition 2's A_A24_stmt, its body word for word *)
  Theorem A_A24_body :
    ArmBudAS.arm_stmtAxTSB RESV zstepD zkill_def zkill_inf zser_def zser_inf
      (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA) LibRepA.hpA AI glob_shzA exit_kitA 24%N.
  Proof.
    apply (ArmBudAS.arm_stmtAxTSB_ofT _ _ _ _ _ _ _ _ _ _ _ (fun _ => True)).
    - intros; exact I.
    - apply arm_stmtAxT_of. apply arm_stmtAx_of. exact inf_back_A.
    - exact BK24.
    - exact BKK24.
  Qed.

                                           
  Theorem A_A24_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A24.A_A24_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A24.A_A24_stmt. exact A_A24_body. Qed.
End InfBackA.
