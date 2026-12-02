(*            (shared C5               , rules               ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                   (G2 piece 4): ARM 11 [def_query] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run),
   THE TOP's CALLS, at the CONCRETE representation (the     's word of       ; board        (3)). UNREAD.
   STAGE 1 (this edition holds it alone): [q11_c1A]: from target_run + 0x1cdc (A11_LOC2: a stream in hand, the two
   locals in scope) through A_A11_walk.q11_loc2 (the op index parked in the frame's scratch word 496; the call's
   registers) to deflatePending's entry; the rest of the arm is the continuation premise. The invariant stands over
   the contract's window (      's axWA (winArmA F)); the frame word's write closes by re-basing to V's window
   (A_inlrdA.ax_rebase),       's A8_axA.ax8A_wrW with       's AFrameWA.aframe_set496A (as my arm 10 tail), and
   coming back (A_inlrdA.ax_back); the locals' cells and the rest of the locals ride the store (it writes target_run's
   real frame only). No unproved lemma and no assumed constant (r2 port: the 11-15 sentence reworded for the forbidden-word gate). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines
     Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LibRepFullA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ImplAKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteSo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_rsiteSo. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_notemsgS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurDS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require RelroLawsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hsiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_rsiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_kcurS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmFrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_copyTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A8_tailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_libfullA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_refileA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_noteKeepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_tailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_tr_closeA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpKitS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require AFrameWA.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A11_walk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inllwA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_inlrdA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_leavesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A4_ubA.                (* r4 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmKit25A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmt2A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_dbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateApi2 Deflate.
(* r2 port (         , claim                   ): the 11-15 Requires of D17b.DU.Sp.A11_lem, Tr2.Sp.A10_segA / A10_topCA /
   A11_modelA are dropped (none of their names is used here; none is placed in      ), and Tr2.Sp.A11_segA is re-pointed to
   its r2 twin Tr2.Pf.A_A11_walk (         , placed; the same names) *)

(* ===================================================================== *)
(** * r1: HELPERS OF A LIBRARY CALL THAT WRITES LOCALS (MY COPIES, in general form, of       's arm 7 helpers
      F/s6/g2/arm7/A7_getdictA.r2.v: TO BE REPLACED BY       's when it takes the general forms into A38_kitA; the
          's word of       ) *)
(* ===================================================================== *)
Ltac msz11 H :=
  repeat match type of H with
         | context [Z.of_nat (cells_size ?l)] =>
             let v := eval vm_compute in (Z.of_nat (cells_size l)) in
             progress change (Z.of_nat (cells_size l)) with v in H
         end.

Section Help11.
  Context {rc : runConstT}.

  (** the stream's block intervals end below [lo] when every mapped block does (A7_getdictA.blk_ivls_below7, word for
      word) *)
  Lemma blk_ivls_below11 : forall (L : N -> option ablk3) ids lo, (forall b blk, L b = Some blk -> snd (fst blk) + snd blk <= lo) ->
    Forall (fun iv : Z * Z => snd iv <= lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA L ids).
  Proof.
    intros L ids lo H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdDeflRepA.blk_ivlsA.
    induction ids as [|b ids IH]; cbn [flat_map]; [constructor|].
    destruct (L b) as [blk|] eqn:E; cbn [app]; [constructor; [cbn; exact (H b blk E)| exact IH]| exact IH].
  Qed.

  (** the locals' whole shadow run [shadow + 4, shadow + 60) is mapped, with two locals' bytes unpoisoned (the
      general form of A7_getdictA.gd_shmap7, for arm 11's two locals) *)
  Lemma shmap11 : forall FB (m : mem) (b1 b2 : byte), AddrA.img_hi <= shadow_of FB + 4 ->
    A_inllwA.loc_rest2A FB 176 4 22 192 4 24 m ->
    rw_cells psegs m (shadow_of FB + 26) [C1 b1] -> rw_cells psegs m (shadow_of FB + 28) [C1 b2] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 4) 56.
  Proof.
    intros FB m b1 b2 HI (_ & _ & _ & SA & SM & SE) S26 S28 x Hx.
    pose proof (A_zallocA.cells_mapped m _ _ SA HI) as M1.
    pose proof (A_zallocA.cells_mapped m _ _ S26 ltac:(lia)) as M2.
    pose proof (A_zallocA.cells_mapped m _ _ SM ltac:(lia)) as M3.
    pose proof (A_zallocA.cells_mapped m _ _ S28 ltac:(lia)) as M4.
    pose proof (A_zallocA.cells_mapped m _ _ SE ltac:(lia)) as M5.
    msz11 M1. msz11 M2. msz11 M3. msz11 M4. msz11 M5.
    destruct (Z.lt_ge_cases (bv_unsigned x) (shadow_of FB + 26)) as [L1|G1]; [apply M1; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 26)) as [E1|N1]; [apply M2; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 27)) as [E2|N2]; [apply M3; lia|].
    destruct (Z.eq_dec (bv_unsigned x) (shadow_of FB + 28)) as [E3|N3]; [apply M4; lia| apply M5; lia].
  Qed.

  (** a 4-byte local of target_run's fake frame, at FB + 8 * k (k even: the locals are 16 apart), as a library call's
      out-parameter slice: its shadow byte is 4 (the arm unpoisoned it), the shadow of its 64-byte window is mapped,
      its footprint (the general form of A7_getdictA.dlen_slice7, which is this at k = 20) *)
  Lemma loc_slice11 : forall RNG (m : mem) FB k,
    FB mod 32 = 0 -> amem_rng FB 512 -> 10 <= k <= 52 -> k mod 2 = 0 ->
    u8ro psegs m (shadow_of FB + k) [Z_to_bv 8 4] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m (shadow_of FB + 4) 56 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (FB + 8 * k) 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (shadow_of FB) 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA RNG m (FB + 8 * k) 4.
  Proof.
    intros RNG m FB k F32 AMB KR K2 U20 MAP RD RS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA.
    intros P n H1 H2 H3.
    assert (F47 : 0 <= FB /\ FB + 512 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in AMB; lia).
    assert (SP : shadow_of P = shadow_of FB + k) by (rewrite !shadow_of_div; clear - H1 H2 H3 F32 F47 KR; Z.div_mod_to_equations; lia).
    split; [| split; [| split]].
    - exists 4. split.
      + unfold shz_last_ok. right. split; [lia|]. clear - H1 H2 H3 F32 KR. Z.div_mod_to_equations. lia.
      + unfold shz_bytes.
        assert (NS : nshz P n = 1%nat).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 F32 KR; Z.div_mod_to_equations; lia).
          rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
        rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U20.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win. split; [unfold amem_rng in *; lia|]. split; [lia|].
      assert (RB : exists R, R = 64 * ((FB + 8 * k) / 64)) by (eexists; reflexivity).
      destruct RB as (R & RE).
      assert (RB : FB + 8 * k - 48 <= R <= FB + 8 * k /\ R mod 64 = 0)
        by (subst R; clear - F32 F47 KR K2; Z.div_mod_to_equations; lia).
      clear RE.
      exists R, (R + 64).
      split; [exact (proj2 RB)|]. split; [clear - RB; Z.div_mod_to_equations; lia|].
      split; [lia|]. split; [lia|].
      unfold shw. replace (R + 64 - R) with 64 by lia.
      assert (NS : Z.of_nat (nshz R 64) = 8).
      { rewrite nshz_val by lia. clear - RB. Z.div_mod_to_equations. lia. }
      rewrite NS.
      assert (SR : shadow_of FB + 4 <= shadow_of R /\ shadow_of R + 8 <= shadow_of FB + 60)
        by (rewrite !shadow_of_div; clear - RB F32 F47 KR K2; Z.div_mod_to_equations; lia).
      change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs.
      assert (SFR : 0 <= shadow_of FB /\ shadow_of FB + 64 <= 2 ^ 60)
        by (rewrite shadow_of_div; unfold SHB; clear - F47; Z.div_mod_to_equations; lia).
      split; [lia|]. split; [lia|].
      intros i Hi. unfold wview. destruct (m (Mem.wa (shadow_of R + i))) eqn:E; [discriminate|].
      exfalso. refine (MAP (Mem.wa (shadow_of R + i)) _ E).
      rewrite Mem.wa_unsigned; lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RD| lia| lia].
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RS| |];
        rewrite shadow_of_div; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - H1 H2 H3 F32 F47 KR; Z.div_mod_to_equations; lia.
  Qed.

  (** the slot's deflate stream: its z_stream block in the payload arena and its representation (A7_getdictA.gd_slot7
      at the concrete representation) *)
  Lemma q11_slotA : forall (m : mem) (d : DS) ps LA LBL slot hnv z ds pv,
    LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} -> nthN slot ps 0 = pv ->
    exists HA zb, In zb (A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr zb + 16 /\ 16 + 112 <= ab3_size zb
                  /\ ZdRepA.srep_defA m (bmapA (d_blocks d) LBL) HA pv z ds.
  Proof.
    intros m d ps LA LBL slot hnv z ds pv LR SLT NTH PWS.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLR) & _).
    pose proof (SLR (N.to_nat slot) ltac:(lia)) as SL.
    rewrite <- !nthN_nth, PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & _ & (zb & INzb & EPV & ZSZ) & SRC).
    exists HA, zb. split; [exact INzb|]. split; [exact EPV|]. split; [exact ZSZ|]. exact SRC.
  Qed.

  (** r4: the rest of the locals and the two locals' words ride a memory change that leaves target_run's fake frame
      and its shadow as they were, but for the two locals' shadow bytes (26 and 28) *)
  Lemma loc_ride11 : forall FB (ma mb : mem) (w1 w2 : word),
    (forall a, FB + 32 <= a < FB + 480
               \/ (shadow_of FB + 4 <= a < shadow_of FB + 60 /\ a <> shadow_of FB + 26 /\ a <> shadow_of FB + 28) ->
               mb (Mem.wa a) = ma (Mem.wa a)) ->
    A_inllwA.loc_rest2A FB 176 4 22 192 4 24 ma ->
    rw_cells psegs ma (FB + 208) [C4 w1] -> rw_cells psegs ma (FB + 224) [C4 w2] ->
    A_inllwA.loc_rest2A FB 176 4 22 192 4 24 mb
    /\ rw_cells psegs mb (FB + 208) [C4 w1] /\ rw_cells psegs mb (FB + 224) [C4 w2].
  Proof.
    intros FB ma mb w1 w2 KX REST CLP CLB.
    split.
    { apply (A_inllwA.loc_rest2_agreeA FB 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat ma mb
               ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) REST).
      intros a Ha. apply KX. unfold A_FK_LOC, A_FK_LOCSZ in Ha. lia. }
    split.
    - eapply A_hsiteA.rw_cells_agreeA; [exact CLP|]. intros a Ha. apply KX. left. cbn [cells_size csize] in Ha. lia.
    - eapply A_hsiteA.rw_cells_agreeA; [exact CLB|]. intros a Ha. apply KX. left. cbn [cells_size csize] in Ha. lia.
  Qed.

  (** r4: one shadow byte of the locals rides a memory change that leaves it as it was *)
  Lemma sh_ride11 : forall FB (ma mb : mem) (b : byte) k,
    (forall a, shadow_of FB + k <= a < shadow_of FB + k + 1 -> mb (Mem.wa a) = ma (Mem.wa a)) ->
    rw_cells psegs ma (Z.shiftr FB 3 + SHB + k) [C1 b] -> rw_cells psegs mb (Z.shiftr FB 3 + SHB + k) [C1 b].
  Proof.
    intros FB ma mb b k KX C. eapply A_hsiteA.rw_cells_agreeA; [exact C|]. intros a Ha. apply KX.
    unfold shadow_of. cbn [cells_size csize] in Ha. lia.
  Qed.
End Help11.

(** r4: a byte of target_run's fake frame (its locals) or of the locals' shadow lies outside a write window made of
    stack-kind pieces and of the two locals' shadow bytes: the munch's premise, by arithmetic. [Ha]: where the byte
    lies; [SHDs]: Z.shiftr FB 3 = FB / 8; the others: the layout facts of A38_kitA.layout38A and ATOP's two bounds *)
Ltac fkout11 MU Ha SHDs FBa FBb S1a S1c AL AH :=
  apply MU;
  unfold shadow_of, SHB in Ha; rewrite ?SHDs in Ha;
  rewrite Mem.wa_unsigned by (clear - Ha FBa FBb AH; Z.div_mod_to_equations; lia);
  cbn [outside]; unfold SHB; rewrite ?SHDs; clear - Ha FBa FBb S1a S1c AL AH;
  repeat split; try exact I; Z.div_mod_to_equations; lia.

(* r2 edition 1 (         , claim                   ,            ): msz11 and Section Help11 (statements and names as tree
   a1's D17b/DUA/Sp/A11_topCA, 9ff49e77) plus the generic Ltac fkout11. The 11-15 Section P11C (q11_c1A .. q11_c2A, arm 11's
   stages over the 11-15 frame layout: ascr_set496, the 208 / 224 locals) is NOT in this edition: on r2 its statements need
   the r2 frame (         's Pf/A_A11_walk: op index 424(s1), WB_OF 248(s1), locals' pointers 96(s1) / 88(s1)), a statement
   change that waits for its own review. *)

(* ===================================================================== *)
(* r2 EDITION 2 (         , writer line                                           ,          's          ,           's
   plan          ; row A_A11): everything above is edition 1 (         ,         ) BYTE FOR BYTE; added below: the
   11-15 Section P11C (        D17b/DUA/Sp/A11_topCA.v          l.224-865, through           's relabel e12), its
   statements restated on the r2 frame and          's placed walk               (        ). HEADER MAP 11-15 -> r2:
     - V: s11 -> s10; the locals' pointers &pend = FB + 208 / &bits = FB + 224: s6 / s5 -> s8 / s5;
     - the op index: s5, parked in the frame word 496 by q11_loc2 BEFORE deflatePending -> s4 (x20), parked in the
       frame word 424 by q11_pend AFTER it (aflo_cells word 53, AFrameWA.ascr_set424);
     - the handle's wb: the frame word 240 -> 248 (word 31, AFrameWA.ascr_set248), stored in the same run as 424
       (AFrameWA.aframe_setsA; ONE A4_ubA.minvc_vw4u over both words);
     - q11_c1A: 11-15 = the 496 store and the call's registers; r2 = the call's registers only (no store, same memory);
     - q11_c3A: starts with s4 = 11 (x20) and the frame X (no 496 store before); its continuation's frame is
       ascr_set248 (ascr_set424 X 11) (WB_OF hn); the note's entry: s4 = rc (q11_cb stacks it from s4);
     - layout38A's room literal written (ARM_STACK_A - 704), as A38_kitA states it.
   Callee-saved registers the stages do not touch (gp tp s0 s3 s6 s7 s9 s11) stay universally quantified. *)

Section P11C.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AXL := (A_inlrdS.axWA LIB LibRepA.hpA AI glob_shzA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** STAGE 1 (r2,          ): A11_LOC2 -> deflatePending's entry. r2's q11_loc2 stores nothing: the op index s4 is
      parked in the frame word 424 by q11_pend, AFTER the call (11-15: 496, here, before it), so this stage is the
      call's registers only, at the same memory. Locals' pointers: &pend = FB + 208 in s8, &bits = FB + 224 in s5
      (11-15: s6 / s5); V in s10 (11-15: s11); the op index rides in s4 (x20) *)
  Lemma q11_c1A : forall {B : Type} (k : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
      (F : actxA) (RNG1 : footprint) (m5 : mem) (d3 : DS) (s1 : PStateA) (pv b0 b1 b2 : Z)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR3 : bvmap 5 word) (fc3 : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    implMDA RNG1 (k d3) s1 Q
      (MS (mkR (wz A_A11_walk.A11_RET_PEND) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz pv)
               (wz (ac_fr F + 208)) (wz (ac_fr F + 224)) (wz (b1 * 256)) x14 x15 x16 x17
               (wz pv) (wz (Z.lor (Z.lor (b1 * 256) b0) (b2 mod 16 * 65536))) x20 (wz (ac_fr F + 224)) x22 x23
               (wz (ac_fr F + 208)) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR3 (wz AddrA.f_deflatePending) fc3 None m5 (seg_rom psegs)) ->
    implMDA RNG1 (k d3) s1 Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz (b2 mod 16 * 65536)) x11 (wz b0) (wz (b1 * 256))
               x14 x15 x16 x17 (wz pv) x19 x20 (wz (ac_fr F + 224)) x22 x23 (wz (ac_fr F + 208)) x25 (wz (V_A F)) x27
               x28 x29 x30 x31)
          FR3 (wz A_A11_walk.A11_LOC2) fc3 None m5 (seg_rom psegs)).
  Proof.
    intros B k F RNG1 m5 d3 s1 pv b0 b1 b2 Q FR3 fc3
           y1 x3 x4 x5 x6 x7 x8 x11 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 B0R B1R B2R KK.
    assert (RM : 0 <= b2 mod 16 < 16) by (apply Z.mod_pos_bound; lia).
    (* ==== q11_loc2: s3 = len ; the call's registers ; jal deflatePending ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A_A11_walk.q11_loc2 FR3 fc3 (ac_s1 F) (V_A F) _ RNG1 m5 pv (b1 * 256) b0 (b2 mod 16 * 65536)
              (wz (ac_fr F + 208)) (wz (ac_fr F + 224))); [ lia | lia | lia | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    exact KK.
  Qed.

  (* ===================================================================== *)
  (** ** STAGE 2 (r2): deflatePending(s, &pend, &bits), the invariant closed over the call's whole write set (the two
         locals and the free stack) at once, in the manner of       's arm 7 top (A7_getdictA r2 l.619-846) *)
  (* ===================================================================== *)
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.

  Lemma q11_c2A : forall {B : Type} (k : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
      (F : actxA) (RNG1 : footprint) (mZ m6 : mem) (d1 d3 : DS) (s1 : PStateA) (c3 : vmc) (LA LBL : list ablk3)
      (ps : list Z) (errv : word) (frame : list cell) (slot : N) (hn pv : Z) (z : zstrm) (ds : deflate_state)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR3 : bvmap 5 word) (fc3 : bv 32)
      (x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    AXL (winArmA F) F RNG1 mZ d1 d1 LA LBL ps (ac_s1 F) frame 0 d3 s1 m6 c3 [] errv ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG1 ->
    A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m6 ->
    rw_cells psegs m6 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m6 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m6 (ac_fr F + 208) [C4 (wz 0)] -> rw_cells psegs m6 (ac_fr F + 224) [C4 (wz 0)] ->
    (slot < 16)%N -> nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot ps 0 = pv -> 0 < pv < 2^64 -> frm0 fc3 ->
    (forall (m7 : mem) (rcv pending bits : Z) (LA7 LBL7 : list ablk3) (errv7 : word) (fc7 : bv 32)
            (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       DeflateApi2.deflatePending14_m ds = (rcv, pending, bits) ->
       MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m7 c3 LA7 LBL7 errv7 ->
       rw_cells psegs m7 (ac_s1 F) frame ->
       presFA AI F (winArmA F) mZ m7 ->
       A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m7 ->
       rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m7 (ac_fr F + 208) [C4 (if rcv =? Z_STREAM_ERROR then wz 0 else wz pending)] ->
       rw_cells psegs m7 (ac_fr F + 224) [C4 (if rcv =? Z_STREAM_ERROR then wz 0 else wz bits)] ->
       -2^31 <= rcv < 2^31 -> 0 <= pending < 2^32 -> -2^31 <= bits < 2^31 -> frm0 fc7 ->
       implMDA RNG1 (k d3) s1 Q
         (MS (mkR (wz A_A11_walk.A11_RET_PEND) (wz (ac_s1 F)) x3 x4 t0' t1' t2' x8 (wz (ac_s1 F)) (wz rcv)
                  a1' a2' a3' a4' a5' a6' a7' (wz pv) x19 x20 (wz (ac_fr F + 224)) x22 x23 (wz (ac_fr F + 208)) x25
                  (wz (V_A F)) x27 t3' t4' t5' t6')
             FR3 (ret_pc (wz A_A11_walk.A11_RET_PEND)) fc7 None m7 (seg_rom psegs))) ->
    implMDA RNG1 (k d3) s1 Q
      (MS (mkR (wz A_A11_walk.A11_RET_PEND) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz pv)
               (wz (ac_fr F + 208)) (wz (ac_fr F + 224)) x13 x14 x15 x16 x17 (wz pv) x19 x20 (wz (ac_fr F + 224))
               x22 x23 (wz (ac_fr F + 208)) x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR3 (wz AddrA.f_deflatePending) fc3 None m6 (seg_rom psegs)).
  Proof.
    intros B k F RNG1 mZ m6 d1 d3 s1 c3 LA LBL ps errv frame slot hn pv z ds Q FR3 fc3
           x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31
           AX AOK ESP FP1 REST6 C26 C28 CLP CLB SLT NTH PWSL PVR FC3 KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO).
    unfold ARM_STACK_A in S1a.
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
    assert (SHD : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    assert (IH : AddrA.img_hi <= AddrA.img_hi) by (vm_compute; discriminate).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & _ & _ & _ & FFR1 & FFRS1).
    pose proof AX as (MO & FRM & FSZ & _ & PR & EH & ET & EB & EA & MF & DI & PWS & _). cbn [app] in MO.
    pose proof MO as (V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & SPC6
                      & MI6 & STK6 & AUX6 & RT6 & SZS6 & SW6 & SZV6 & GS6 & VH6 & PEN6).
    fold (LBa F LA LBL) in HP6.
    (* every heap block of the invariant: apart from target_run's fake frame, and app memory *)
    assert (BF : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                 (ab3_addr b + ab3_size b <= ac_fr F
                  \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b)
                 /\ ((AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2147446784)
                     \/ (17594333495296 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP))).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP6
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F LA LBL m6 _ HP6 Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      unfold ab3_addr, ab3_size in R1, R2, R3 |- *. cbn in D, R1, R2, R3 |- *. clear - D R1. split; [lia| exact R1]. }
    (* the slot's stream at m6 *)
    assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (rewrite EH; exact NTH).
    assert (PWS3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS; exact PWSL).
    destruct (q11_slotA m6 d3 (pws c3) LA LBL slot hn z ds pv LR6 SLT NTH3 PWS3) as (HA & zb & INzb & EPV & ZSZ & SRZ).
    set (L6 := bmapA (d_blocks d3) LBL) in *.
    assert (INzbL : In zb (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. pose proof (LibRepAP.pay_arenaA_sub LA zb INzb) as X0.
      rewrite (lib_scr_tailA LA). apply in_or_app. left. exact X0. }
    destruct (BF _ INzbL) as (DZF & ZBK).
    pose proof (In_LBa_l F LA LBL zb INzbL) as INzbB.
    destruct zb as [[zp zA] zn].
    unfold ab3_addr, ab3_size in EPV, ZSZ, DZF, ZBK. cbn [fst snd] in EPV, ZSZ, DZF, ZBK.
    unfold to_ablock in INzbB. cbn [fst snd] in INzbB.
    assert (ZBL : AddrA.img_hi <= zA /\ zA + zn <= ATOP) by (clear - ZBK AL; lia).
    assert (LBK6 : forall b blk, L6 b = Some blk -> In blk LBL) by (intros b blk H; exact (LibRepAP.bmapA_In _ _ _ _ H)).
    (* the locals' shadow: the two bytes are 4, the whole run is mapped *)
    assert (U26 : u8ro psegs m6 (shadow_of (ac_fr F) + 26) [Z_to_bv 8 4]).
    { pose proof C26 as [[_ B26] _]. cbn [cells_bytes cbytes] in B26. rewrite app_nil_r in B26. exact B26. }
    assert (U28 : u8ro psegs m6 (shadow_of (ac_fr F) + 28) [Z_to_bv 8 4]).
    { pose proof C28 as [[_ B28] _]. cbn [cells_bytes cbytes] in B28. rewrite app_nil_r in B28. exact B28. }
    assert (MAP6 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m6 (shadow_of (ac_fr F) + 4) 56)
      by (apply (shmap11 (ac_fr F) m6 _ _ ltac:(rewrite SHD; unfold SHB; clear - FBa IH; Z.div_mod_to_equations; lia)
                   REST6 C26 C28)).
    assert (RLP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 8 * 26) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RLB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 8 * 28) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (shadow_of (ac_fr F)) 64)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS1| lia| lia]).
    (* the free stack for the call: [ac_lo + 4096, s1) *)
    destruct (stk_split psegs m6 (ac_lo F) (ac_s1 F) (ac_sp F) STK6 ltac:(lia)) as [STL6 STH6].
    destruct (stk_split psegs m6 (ac_lo F) (ac_lo F + 4096) (ac_s1 F) STL6 ltac:(lia)) as [STa STL6'].
    (* ==== deflatePending(s, &pend, &bits) ==== *)
    apply A_zallocA.implMDA_prefix.
    destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pending] bits] eqn:EDP.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (PEND RNG1 L6 HA m6 FR3 fc3) with (lo := ac_lo F + 4096) (pendc := ac_fr F + 208) (bitsc := ac_fr F + 224)
                                             (jp := wz 0) (jb := wz 0).
      - exact SRZ.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.PENDING_STACK_A.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact MI6|]. split; [exact RT6|]. split; [exact STL6'|]. split; [lia|].
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|].
        split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
        split.
        + unfold stk_shz0 in *.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m6 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZS6]; unfold ARM_STACK_A in *; lia.
        + split; [unfold A_A11_walk.A11_RET_PEND; rewrite unsigned_lit by (cbn; lia); reflexivity| exact FC3].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.stk_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        constructor; [right; cbn [fst snd]; lia|].
        eapply Forall_impl; [| apply (blk_ivls_below11 L6 _ (ac_lo F + 4096))]; [intros iv X0; right; exact X0|].
        intros b blk Hb.
        destruct (BF blk ltac:(apply in_or_app; right; apply in_or_app; right; exact (LBK6 b blk Hb))) as (_ & X0).
        unfold ab3_addr, ab3_size in X0. clear - X0 S1c AL. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_fpA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact FIMG1|].
        split; [exact FIMGS1|].
        split.
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.PENDING_STACK_A; lia. }
        split.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m6 zp zA zn P n HP6 INzbB); lia.
        + intros b blk Hb HL. pose proof (LBK6 b blk HL) as HbL.
          pose proof (In_LBa_l F LA LBL blk ltac:(apply in_or_app; right; apply in_or_app; right; exact HbL)) as INBk.
          destruct blk as [[bp bA] bn]. unfold to_ablock in INBk. cbn [fst snd] in INBk |- *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m6 bp bA bn P n HP6 INBk); lia.
      - exact CLP.
      - exact CLB.
      - clear - FR32. Z.div_mod_to_equations. lia.
      - clear - FR32. Z.div_mod_to_equations. lia.
      - clear - FBa IH. lia.
      - clear - FBa IH. lia.
      - left. clear - FBb S1c. lia.
      - left. clear - FBb S1c. lia.
      - left. lia.
      - intros a Ha. split.
        + unfold fp_strmA. clear - Ha DZF EPV ZSZ FS. lia.
        + intros (b & blk & Hb & HL & Hr). pose proof (LBK6 b blk HL) as HbL.
          assert (HbA : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          destruct (BF blk HbA) as (DBF & _).
          destruct blk as [[bp bA] bn]. unfold ab3_addr, ab3_size in Hr, DBF. cbn [fst snd] in Hr, DBF.
          clear - Ha Hr DBF FS. lia.
      - exact (loc_slice11 RNG1 m6 (ac_fr F) 26 FR32 AMB ltac:(lia) eq_refl U26 MAP6 RLP RSH).
      - exact (loc_slice11 RNG1 m6 (ac_fr F) 28 FR32 AMB ltac:(lia) eq_refl U28 MAP6 RLB RSH). }
    cbv beta. intros ms7 PO7. rewrite EDP in PO7. cbv beta iota in PO7.
    destruct PO7 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc7 & m7 & -> & FRM7
                     & RCR & MU67 & WM67 & MI7 & RT7 & ST7 & SZ7 & SREP7 & PNR & BTR & LP7 & LB7).
    rewrite (unsigned_lit (ac_s1 F)) in MU67, ST7, SZ7 by lia.
    cbn [app] in MU67.
    (* ---- the invariant after the call: ONE close over the call's write set (the two locals, the free stack) ---- *)
    set (W67 := [(ac_fr F + 208, ac_fr F + 208 + 4); (ac_fr F + 224, ac_fr F + 224 + 4); (ac_lo F + 4096, ac_s1 F)]) in *.
    assert (DJ : forall A n, (A + n <= ac_fr F + 208 \/ ac_fr F + 212 <= A) -> (A + n <= ac_fr F + 224 \/ ac_fr F + 228 <= A) ->
                   (A + n <= ac_lo F + 4096 \/ ac_s1 F <= A) -> disjoint_from W67 A n).
    { intros A n H1 H2 H3. subst W67. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (WA67 : warmLA F W67 []).
    { subst W67. apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_stk; [lia| lia|]. apply warmLA_nil. }
    assert (SI67 : scr_ivsA LA []) by (intros iv []).
    assert (ST7F : stk psegs m7 (ac_lo F) (ac_sp F)).
    { assert (STa' : stk psegs m7 (ac_lo F) (ac_lo F + 4096)).
      { eapply stk_transport_disjoint; [exact STa| exact MU67| exact WM67|]. apply DJ; clear - FBa FBb S1a S1c; lia. }
      assert (STc' : stk psegs m7 (ac_s1 F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact STH6| exact MU67| exact WM67|]. apply DJ; clear - FBa FBb S1a S1c ESPn; lia. }
      eapply stk_merge; [eapply stk_merge; [exact STa'| exact ST7| clear - S1a; lia]| exact STc'| clear - S1a ESPn; lia]. }
    assert (SO7 : stdout_file m7 (psa_so s1)).
    { eapply (A_hsiteA.stdout_file_munchA W67 m6 m7); [exact SO6| exact MU67| exact WM67| |];
        apply DJ; clear - FBa FBb S1a S1c AL; lia. }
    assert (SZ7F : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in SZS6 |- *. eapply bytes_at_transport; [exact SZS6| exact MU67|].
      rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia). rewrite shadow_of_div.
      apply DJ; unfold ARM_STACK_A, SHB in *; clear - FWIN AL AH ALO ALS AAB AB47 A32 ESPn S1a S1c;
        Z.div_mod_to_equations; lia. }
    assert (SCR7 : scratch_okA m7 d3 LA).
    { eapply (A_hsiteA.scratch_okA_munchA W67 m6 m7 d3 d3 LA); [exact SCR6| reflexivity| exact MU67| exact WM67| | | | |].
      1-4: apply DJ; clear - FBa FBb S1a S1c AL; lia.
      intros b Hb.
      destruct (BF b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (DBF & BBK).
      apply DJ; clear - DBF BBK FS S1c AL; lia. }
    assert (V7 : VAT psegs m7 (V_A F) c3).
    { unfold VAT in V6 |- *. eapply rw_cells_transport; [exact V6| exact MU67| exact WM67|]. rewrite vcells_size.
      apply DJ; unfold V_A, A_V_OFF, VSIZE; clear - FBa FBb S1a S1c; lia. }
    assert (MC7 : MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m7 c3).
    { apply (A_minvA.minvc_close_armLA LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full GS_FRAME
               ACI_FILE ACI_BUF F RNG1 d3 d3 s1 s1 m6 m7 W67 [] c3 c3 LA LBL errv MO AOKs MU67 WM67 WA67 SI67);
        [ exact MI7 | exact ST7F | exact SO7 | reflexivity | exact SZ7F | exact SCR7 | exact V7 | exact REL6 | exact WF6
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (PR67 : presFA AI F (winArmA F) m6 m7)
      by exact (A_minvA.presF_armLA AI F RNG1 s1 LA LBL m6 m7 W67 [] HP6 AOKs MU67 WM67 WA67 SI67).
    (* ---- the cells after the call ---- *)
    assert (KX : forall a, (ac_fr F + 32 <= a < ac_fr F + 208 \/ ac_fr F + 212 <= a < ac_fr F + 224
                            \/ ac_fr F + 228 <= a < ac_fr F + 480
                            \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) -> m7 (Mem.wa a) = m6 (Mem.wa a)).
    { intros a Ha. apply MU67.
      rewrite Mem.wa_unsigned by (rewrite SHD in Ha; unfold SHB in Ha; clear - Ha FBa FBb AH; Z.div_mod_to_equations; lia).
      subst W67. cbn [outside]. rewrite SHD in Ha. unfold SHB in Ha. clear - Ha FWIN FBa FBb S1a S1c AL AH.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (REST7 : A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m7).
    { apply (A_inllwA.loc_rest2_agreeA (ac_fr F) 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat m6 m7
               ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) REST6).
      intros a Ha. apply KX. unfold A_FK_LOC, A_FK_LOCSZ in Ha. lia. }
    assert (C26' : rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact C26|]. intros a Ha. apply KX. right; right; right.
      unfold shadow_of. cbn [cells_size csize] in Ha. lia. }
    assert (C28' : rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)]).
    { eapply A_hsiteA.rw_cells_agreeA; [exact C28|]. intros a Ha. apply KX. right; right; right.
      unfold shadow_of. cbn [cells_size csize] in Ha. lia. }
    assert (FRM7c : rw_cells psegs m7 (ac_s1 F) frame).
    { eapply rw_cells_transport; [exact FRM| exact MU67| exact WM67|].
      apply DJ; clear - FSZ FBa FBb S1a S1c ESPn; lia. }
    destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m7 c3) MC7) as (LA7 & LBL7 & errv7 & MO7).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply (KK m7 rcv pending bits LA7 LBL7 errv7 fc7);
      [ reflexivity | exact MO7 | exact FRM7c
      | eapply (ASpPres.presFA_trans AI F); [exact PR| exact PR67]
      | exact REST7 | exact C26' | exact C28' | exact LP7 | exact LB7 | exact RCR | exact PNR | exact BTR | exact FRM7 ].
  Qed.

  (* ===================================================================== *)
  (** ** STAGE 3 (r4): back from deflatePending: the frame word 240 (the handle's wb), deflateBound (DBOUND),
         compressBound (a REAL call in this image:       's leaf walk A_leavesA.compressBound_segA), the note's
         registers and the rc stacked at s1 - 16. The invariant is closed twice by       's A4_ubA.minvc_vw4u (a
         window of stack kind keeps V's window): over the frame word (the stream's facts for deflateBound are read at
         that memory) and over the free stack at the note's entry. Machine steps only: the model is any [k]. *)
  (* ===================================================================== *)
  Hypothesis DBOUND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.deflateBound_stmtA.

  (** r2 (         ): the stage starts back from deflatePending with the op index still in s4 (x20 = 11); r2's q11_pend
      parks it in the frame word 424 (11-15: 496, in stage 1) and stores the handle's wb in the frame word 248 (11-15:
      240), both in ONE store run: the frame after it by AFrameWA.aframe_setsA (words 53 and 31), the invariant by ONE
      minvc_vw4u over both words. r2's q11_cb reads the word 248 and stacks rc from s4; the note's entry: s4 = rc,
      &bits in s5, &pend in s8, V in s10 *)
  Lemma q11_c3A : forall {B : Type} (k : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
      (F : actxA) (RNG1 : footprint) (m7 : mem) (d3 : DS) (s1 : PStateA) (c3 : vmc) (LA7 LBL7 : list ablk3)
      (errv7 : word) (T : atrsA) (X : ascrA) (sn st h2 : word) (fsv : list cell)
      (slot : N) (hn pv slen rcv pend bits : Z) (z : zstrm) (ds : deflate_state)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR3 : bvmap 5 word) (fc7 : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m7 c3 LA7 LBL7 errv7 ->
    rw_cells psegs m7 (ac_s1 F) (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG1 -> cells_size fsv = 104%nat ->
    A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m7 ->
    rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m7 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m7 (ac_fr F + 208) [C4 (wz pend)] -> rw_cells psegs m7 (ac_fr F + 224) [C4 (wz bits)] ->
    (slot < 16)%N -> nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c3) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 -> 0 <= slen < 2^20 ->
    0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> frm0 fc7 ->
    (forall (m10 : mem) (LA10 LBL10 : list ablk3) (errv10 : word) (fc10 : bv 32) (t0' t1' t2' t3' t4' t5' t6' : word),
       MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m10 c3 LA10 LBL10 errv10 ->
       rw_cells psegs m10 (ac_s1 F)
         (aframe_cells (ac_fr F) T (AFrameWA.ascr_set248 (AFrameWA.ascr_set424 X (Z.of_N 11%N)) (DslZlib.WB_OF hn))
            (wz hn) sn st h2 fsv) ->
       presFA AI F (winVA F) m7 m10 ->
       A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m10 ->
       rw_cells psegs m10 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m10 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m10 (ac_fr F + 208) [C4 (wz pend)] -> rw_cells psegs m10 (ac_fr F + 224) [C4 (wz bits)] ->
       rw_cells psegs m10 (ac_s1 F - 16) [C8 (wz rcv)] ->
       0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.dboundA (d_t d3) ds slen < 2^64 -> frm0 fc10 ->
       implMDA RNG1 (k d3) s1 Q
         (MS (mkR (wz A_A11_walk.A11_RET_NOTE) (wz (ac_s1 F - 16)) x3 x4 t0' t1' t2' x8 (wz (ac_s1 F)) (wz (V_A F))
                  (wz A_A11_walk.A_FMT_def_query11) (wz (DslZlib.WB_OF hn)) (wz slen)
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.dboundA (d_t d3) ds slen))
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen)) (sx32 (wz pend)) (wz bits)
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.dboundA (d_t d3) ds slen)) (wz slen) (wz rcv)
                  (wz (ac_fr F + 224)) x22 x23 (wz (ac_fr F + 208)) x25 (wz (V_A F)) x27 t3' t4' t5' t6')
             FR3 (wz AddrA.f_dsl_note) fc10 None m10 (seg_rom psegs))) ->
    implMDA RNG1 (k d3) s1 Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz rcv) x11 x12 x13 x14 x15 x16 x17
               (wz pv) (wz slen) (wz (Z.of_N 11%N)) (wz (ac_fr F + 224)) x22 x23 (wz (ac_fr F + 208)) x25 (wz (V_A F))
               x27 x28 x29 x30 x31)
          FR3 (ret_pc (wz A_A11_walk.A11_RET_PEND)) fc7 None m7 (seg_rom psegs)).
  Proof.
    intros B k F RNG1 m7 d3 s1 c3 LA7 LBL7 errv7 T X sn st h2 fsv slot hn pv slen rcv pend bits z ds Q FR3 fc7
           y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x22 x23 x25 x27 x28 x29 x30 x31
           MO7 FRM7 AOK ESP FP1 FSV REST7 C26 C28 CLP CLB SLT NTH PWSL PVR HNR SLR PNR BTR FC7 KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO).
    unfold ARM_STACK_A in S1a.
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
    assert (LO1 : ac_lo F <= ac_s1 F) by (clear - S1a; lia).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & _ & _ & _ & FFR1 & FFRS1).
    pose proof MO7 as (V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37 & ERR7 & SPC7
                       & MI7 & STK7 & AUX7 & RT7 & SZS7 & SW7 & SZV7 & GS7 & VH7 & PEN7).
    (* ---- the frame's words the piece reads at m7 (r2: 248 = aflo_cells word 31, 424 = word 53) ---- *)
    pose proof FRM7 as FRMu. unfold aframe_cells in FRMu.
    assert (C248 : rw_cells psegs m7 (ac_s1 F + 248) [C8 (wz (ax_248 X))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FRMu)).
    assert (C424 : rw_cells psegs m7 (ac_s1 F + 424) [C8 (wz (ax_424 X))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 FRMu)).
    assert (C568 : rw_cells psegs m7 (ac_s1 F + 568) [C8 (wz hn)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 71 FRMu)).
    (* ==== q11_pend (r2): 424(s1) := s4 (the op index) ; s4 = rc ; 248(s1) := wb ; jal deflateBound ==== *)
    apply A_zallocA.implMDA_prefix.
    eapply (A_A11_walk.q11_pend FR3 fc7 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m7 pv hn (wz rcv) (wz slen)
              (wz (Z.of_N 11%N)) (wz (ax_248 X)) (wz (ax_424 X)));
      [ lia | lia | exact HNR | exact MI7 | exact C568 | exact C248 | exact C424
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia] | ].
    intros m8 MU8 WM8 MI8 N424 N248.
    (* ---- the frame after the two stores (r2: AFrameWA.aframe_setsA over the words 53 and 31) ---- *)
    set (X8 := AFrameWA.ascr_set248 (AFrameWA.ascr_set424 X (Z.of_N 11%N)) (DslZlib.WB_OF hn)).
    assert (AF8 : aframeA F T X8 (wz hn) sn st h2 fsv m8).
    { apply (AFrameWA.aframe_setsA F T X X8 (wz hn) sn st h2 fsv
               [(ac_s1 F + 424, ac_s1 F + 432); (ac_s1 F + 248, ac_s1 F + 256)] m7 m8
               [(53%nat, Z.of_N 11%N); (31%nat, DslZlib.WB_OF hn)]);
        [exact FSV| exact FRM7| exact MU8| exact WM8| | | | | ].
      - cbn [map fst]. constructor; [cbn [In]; intros [E|[]]; lia| constructor; [intros []| constructor]].
      - apply Forall_cons; [cbv beta; cbn [fst snd]; split; [lia|]|].
        { replace (ac_s1 F + 8 * Z.of_nat 53) with (ac_s1 F + 424) by lia. exact N424. }
        apply Forall_cons; [cbv beta; cbn [fst snd]; split; [lia|]|].
        { replace (ac_s1 F + 8 * Z.of_nat 31) with (ac_s1 F + 248) by lia. exact N248. }
        apply Forall_nil.
      - intros i Hi NI. cbn [map fst In] in NI. cbn [disjoint_from].
        assert (I53 : i <> 53%nat) by (intro E; subst i; apply NI; cbn [map fst In]; left; reflexivity).
        assert (I31 : i <> 31%nat) by (intro E; subst i; apply NI; cbn [map fst In]; right; left; reflexivity).
        repeat split; try exact I; lia.
      - cbn [disjoint_from]. repeat split; try exact I; lia.
      - reflexivity. }
    assert (STK8 : stk psegs m8 (ac_lo F) (ac_sp F)).
    { apply (AFrameWA.stk_frame_wA F T X8 (wz hn) sn st h2 fsv
               [(ac_s1 F + 424, ac_s1 F + 432); (ac_s1 F + 248, ac_s1 F + 256)] m7 m8
               FSV ESP LO1 STK7 MU8 WM8); [| exact AF8].
      cbn [disjoint_from]. split; [left; lia| split; [left; lia| exact I]]. }
    assert (V8 : VAT psegs m8 (V_A F) c3).
    { unfold VAT in V7 |- *. eapply rw_cells_transport; [exact V7| exact MU8| exact WM8|]. rewrite vcells_size.
      cbn [disjoint_from]. split; [left; clear - VLO S1a; lia| split; [left; clear - VLO S1a; lia| exact I]]. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_FRAME ACI_FILE ACI_BUF F RNG1 d3 d3 s1 m7 m8
                [(ac_s1 F + 424, ac_s1 F + 432); (ac_s1 F + 248, ac_s1 F + 256)] c3 c3 LA7 LBL7 errv7 MO7 AOKs MU8 WM8)
      as (MC8 & PR78).
    { apply warmA_cons_stk; [clear - S1a; lia| clear - ESPn; lia|].
      apply warmA_cons_stk; [clear - S1a; lia| clear - ESPn; lia| apply warmA_nil]. }
    { constructor; [right; cbn [fst snd]; clear - S1a ESPn; lia|].
      constructor; [right; cbn [fst snd]; clear - S1a ESPn; lia| constructor]. }
    { exact MI8. }
    { exact STK8. }
    { exact V8. }
    { exact REL7. }
    { exact WF7. }
    { exact (dkeepA_refl d3). }
    { reflexivity. }
    { reflexivity. }
    destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m8 c3) MC8) as (LA8 & LBL8 & errv8 & MO8).
    pose proof MO8 as (V8' & REL8 & WF8 & CH8 & SCR8 & HP8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & SPC8
                       & MI8' & STK8' & AUX8 & RT8 & SZS8 & SW8 & SZV8 & GS8 & VH8 & PEN8).
    fold (LBa F LA8 LBL8) in HP8.
    (* ---- the locals ride the store ---- *)
    assert (KX8 : forall a, (ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) ->
                  m8 (Mem.wa a) = m7 (Mem.wa a))
      by (intros a Ha; fkout11 MU8 Ha SHDs FBa FBb S1a S1c AL AH).
    destruct (loc_ride11 (ac_fr F) m7 m8 (wz pend) (wz bits)
                ltac:(intros a [Ha|[Ha _]]; apply KX8; [left| right]; exact Ha) REST7 CLP CLB) as (REST8 & CLP8 & CLB8).
    assert (C26_8 : rw_cells psegs m8 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)])
      by (apply (sh_ride11 (ac_fr F) m7 m8 _ 26 ltac:(intros a Ha; apply KX8; right; lia) C26)).
    assert (C28_8 : rw_cells psegs m8 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)])
      by (apply (sh_ride11 (ac_fr F) m7 m8 _ 28 ltac:(intros a Ha; apply KX8; right; lia) C28)).
    (* ==== deflateBound(s, len) (DBOUND): the stream's facts at m8 (      's A8_tailA.a8A_callpreA) ==== *)
    destruct LR8 as (HA & LX8).
    pose proof (A8_tailA.a8A_callpreA AI glob_shzA F RNG1 d3 s1 m8 c3 LA8 LBL8 errv8 HA slot z ds hn pv
                  (ac_s1 F) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.BOUND_STACK_A
                  (wz A_A11_walk.A11_RET_BOUND) fc7 AOKs FP1 MO8 LX8 SLT NTH PWSL
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.BOUND_STACK_A; lia)
                  ltac:(unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.BOUND_STACK_A in *; lia)
                  ltac:(lia)
                  ltac:(clear - A32 ESPn; Z.div_mod_to_equations; lia) ltac:(vm_compute; reflexivity) FC7)
      as (SR8 & _ & SA8 & ZF8).
    destruct (stk_split psegs m8 (ac_lo F) (ac_s1 F) (ac_sp F) STK8' ltac:(lia)) as [STL8 STH8].
    destruct (stk_split psegs m8 (ac_lo F) (ac_lo F + 4096) (ac_s1 F) STL8 ltac:(lia)) as [STG8 STL8'].
    pose proof LX8 as (_ & (TR8 & _) & _ & _ & _ & _ & HL8 & _ & _ & ZTI8 & _).
    destruct ZTI8 as (_ & _ & GZN & _).
    assert (IN8 : In (nth (N.to_nat slot) (d_h d3) h_empty) (d_h d3)) by (apply nth_In; rewrite HL8; lia).
    assert (EP8 : h_p (nth (N.to_nat slot) (d_h d3) h_empty) = Some (ZO_def z ds))
      by (rewrite <- nthN_nth, NTH; reflexivity).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (DBOUND RNG1 (bmapA (d_blocks d3) LBL8) HA LA8 (d_t d3) m8 FR3 fc7)
        with (lo := ac_lo F + 4096) (pv := pv) (slen := slen) (z := z) (ds := ds).
      - exact SR8.
      - exact TR8.
      - intros NZ. destruct (GZN _ _ _ IN8 EP8) as [E0|(IH & N1 & N2)]; [contradiction| exact (conj IH (conj N1 N2))].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.BOUND_STACK_A.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact MI8'|]. split; [exact RT8|]. split; [exact STL8'|]. split; [lia|].
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|].
        split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
        split.
        + unfold stk_shz0 in *.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m8 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZS8]; unfold ARM_STACK_A in *; lia.
        + split; [unfold A_A11_walk.A11_RET_BOUND; rewrite unsigned_lit by (cbn; lia); reflexivity| exact FC7].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.stk_apartA in SA8 |- *.
        eapply Forall_impl; [| exact SA8]. intros iv [X0|X0]; [left| right]; first [exact X0 | lia].
      - exact ZF8.
      - intros [[bp bA] bn] Hb.
        pose proof (In_LBa_l F LA8 LBL8 (bp, bA, bn) ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as INLA.
        unfold to_ablock in INLA. cbn [fst snd] in INLA |- *.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P0 n0 H1 H2 H3.
        eapply (A_ksiteA.blk_factsK AI _ _ _ _ m8 bp bA bn P0 n0 HP8 INLA); lia.
      - intros [[bp bA] bn] Hb. left.
        pose proof (A_ksiteA.blk_belowK AI F RNG1 m8 _ LA8 LBL8 (bp, bA, bn) HP8
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as BB.
        unfold ab3_addr, ab3_size in BB. cbn [fst snd] in BB |- *. clear - BB S1c. lia.
      - lia. }
    cbv beta.
    intros ms9 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc9 & m9 & -> & FRM9 & BDR
                & MU89 & WM89 & MI9 & RT9 & ST9 & SZ9).
    rewrite (unsigned_lit (ac_s1 F)) in MU89, ST9, SZ9 by lia.
    set (bnd := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.dboundA (d_t d3) ds slen) in *.
    (* ==== q11_bound ; compressBound(len) (the leaf) ==== *)
    eapply (A_A11_walk.q11_bound FR3 fc9 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m9 (wz bnd) (wz slen)).
    eapply (A_leavesA.compressBound_segA _ RNG1 slen m9 FR3 fc9); [exact SLR|]. intros k11 k12 k13.
    (* ---- what the last piece reads at m9: the locals, the frame word 248, 8 bytes of the free stack ---- *)
    assert (KX9 : forall a, (ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) ->
                  m9 (Mem.wa a) = m8 (Mem.wa a))
      by (intros a Ha; fkout11 MU89 Ha SHDs FBa FBb S1a S1c AL AH).
    destruct (loc_ride11 (ac_fr F) m8 m9 (wz pend) (wz bits)
                ltac:(intros a [Ha|[Ha _]]; apply KX9; [left| right]; exact Ha) REST8 CLP8 CLB8) as (REST9 & CLP9 & CLB9).
    assert (FRM9c : rw_cells psegs m9 (ac_s1 F) (aframe_cells (ac_fr F) T X8 (wz hn) sn st h2 fsv)).
    { eapply rw_cells_transport; [exact AF8| exact MU89| exact WM89|]. cbn [disjoint_from]. split; [lia| exact I]. }
    pose proof FRM9c as FRM9u. unfold aframe_cells in FRM9u.
    (* r2: the note reads the frame word 248 only (11-15: 496 and 240) *)
    assert (C248_9 : rw_cells psegs m9 (ac_s1 F + 248) [C8 (wz (DslZlib.WB_OF hn))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FRM9u)).
    destruct (stk_split psegs m9 (ac_lo F + 4096) (ac_s1 F - 8) (ac_s1 F) ST9 ltac:(lia)) as [ST9a ST9c].
    destruct (stk_carve psegs m9 (ac_lo F + 4096) (ac_s1 F - 8) 8 ST9a ltac:(lia)) as [ST9b (j16 & C16)].
    replace (ac_s1 F - 8 - Z.of_nat 8) with (ac_s1 F - 16) in C16, ST9b by lia.
    (* ==== q11_cb (r2): the note's registers ; sp := s1 - 16 ; 0(sp) := rc (from s4) ; jal dsl_note ==== *)
    eapply (A_A11_walk.q11_cb FR3 fc9 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m9 pend bits
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen)) (wz bnd) (wz slen) (wz rcv)
              (wz (DslZlib.WB_OF hn)) j16);
      [ exact AMB | lia | lia | lia | exact PNR | exact BTR | exact MI9 | exact CLP9 | exact CLB9 | exact C248_9
      | exact C16
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]
      | exact FIMG1 | ].
    intros m10 MU910 WM910 MI10 RC10.
    (* ---- the invariant at the note's entry: ONE close over the free stack (deflateBound's stack, the stacked rc) ---- *)
    set (W := [(ac_lo F + 4096, ac_s1 F)]).
    assert (MU910' : munch W m9 m10).
    { intros x Hx. apply MU910. subst W. cbn [outside] in Hx |- *. destruct Hx as (H1 & _). split; [lia| exact I]. }
    assert (MU810 : munch W m8 m10) by (eapply munch_trans; [exact MU89| exact MU910']).
    pose proof (wmono_trans psegs _ _ _ WM89 WM910) as WM810.
    assert (DW : forall A0 n0, ac_s1 F <= A0 \/ A0 + n0 <= ac_lo F + 4096 -> disjoint_from W A0 n0)
      by (intros A0 n0 H; subst W; cbn [disjoint_from]; split; [lia| exact I]).
    assert (S10g : stk psegs m10 (ac_lo F) (ac_lo F + 4096))
      by (eapply stk_transport_disjoint; [exact STG8| exact MU810| exact WM810| apply DW; lia]).
    assert (S10h : stk psegs m10 (ac_s1 F) (ac_sp F))
      by (eapply stk_transport_disjoint; [exact STH8| exact MU810| exact WM810| apply DW; lia]).
    assert (S10a : stk psegs m10 (ac_lo F + 4096) (ac_s1 F - 16))
      by (eapply stk_transport_disjoint; [exact ST9b| exact MU910| exact WM910| cbn [disjoint_from]; split; [lia| exact I]]).
    assert (S10c : stk psegs m10 (ac_s1 F - 8) (ac_s1 F))
      by (eapply stk_transport_disjoint; [exact ST9c| exact MU910| exact WM910| cbn [disjoint_from]; split; [lia| exact I]]).
    assert (S10b : stk psegs m10 (ac_s1 F - 16) (ac_s1 F - 8)).
    { pose proof (stk_of_rw_cells psegs m10 _ _ RC10) as X0. cbn [cells_size csize Nat.add] in X0.
      replace (ac_s1 F - 8) with (ac_s1 F - 16 + Z.of_nat 8) by lia. exact X0. }
    assert (ST10 : stk psegs m10 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact S10g| | clear - S1a ESPn; lia].
      eapply stk_merge; [exact S10a| | clear - S1a ESPn; lia].
      eapply stk_merge; [exact S10b| | clear - S1a ESPn; lia].
      eapply stk_merge; [exact S10c| exact S10h| clear - S1a ESPn; lia]. }
    assert (V10 : VAT psegs m10 (V_A F) c3).
    { unfold VAT in V8' |- *. eapply rw_cells_transport; [exact V8'| exact MU810| exact WM810|]. rewrite vcells_size.
      apply DW. right. clear - VLO. lia. }
    destruct (A4_ubA.minvc_vw4u AI glob_shzA GS_FRAME ACI_FILE ACI_BUF F RNG1 d3 d3 s1 m8 m10 W c3 c3
                LA8 LBL8 errv8 MO8 AOKs MU810 WM810) as (MC10 & PR810).
    { subst W. apply warmA_cons_stk; [clear; lia| clear - ESPn; lia| apply warmA_nil]. }
    { subst W. constructor; [right; cbn [fst snd]; clear - ESPn; lia| constructor]. }
    { exact MI10. }
    { exact ST10. }
    { exact V10. }
    { exact REL8. }
    { exact WF8. }
    { exact (dkeepA_refl d3). }
    { reflexivity. }
    { reflexivity. }
    destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m10 c3) MC10) as (LA10 & LBL10 & errv10 & MO10).
    (* ---- the frame and the locals at m10 ---- *)
    assert (FRM10 : rw_cells psegs m10 (ac_s1 F) (aframe_cells (ac_fr F) T X8 (wz hn) sn st h2 fsv)).
    { eapply rw_cells_transport; [exact AF8| exact MU810| exact WM810|]. apply DW. left. lia. }
    subst W.
    assert (KX10 : forall a, (ac_fr F + 32 <= a < ac_fr F + 480 \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60) ->
                   m10 (Mem.wa a) = m8 (Mem.wa a))
      by (intros a Ha; fkout11 MU810 Ha SHDs FBa FBb S1a S1c AL AH).
    destruct (loc_ride11 (ac_fr F) m8 m10 (wz pend) (wz bits)
                ltac:(intros a [Ha|[Ha _]]; apply KX10; [left| right]; exact Ha) REST8 CLP8 CLB8) as (REST10 & CLP10 & CLB10).
    assert (C26_10 : rw_cells psegs m10 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)])
      by (apply (sh_ride11 (ac_fr F) m8 m10 _ 26 ltac:(intros a Ha; apply KX10; right; lia) C26_8)).
    assert (C28_10 : rw_cells psegs m10 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)])
      by (apply (sh_ride11 (ac_fr F) m8 m10 _ 28 ltac:(intros a Ha; apply KX10; right; lia) C28_8)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply (KK m10 LA10 LBL10 errv10 fc9);
      [ exact MO10 | exact FRM10 | eapply (A_hsiteA.presFA_transA AI F); [exact PR78| exact PR810]
      | exact REST10 | exact C26_10 | exact C28_10 | exact CLP10 | exact CLB10 | exact RC10 | exact BDR | exact FRM9 ].
  Qed.
End P11C.
