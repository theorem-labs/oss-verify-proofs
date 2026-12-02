(*                      (row A_A20;    ): the r2 text, from           's e11 base of         D17b/DUA/Sp/A20_topCA.v, over
   my r2 walk                          (        , placed): the part starts at A_tr_20A.A20_ZS = target_run + 0x32a0
   (11-15: A20_K3) with the r2 registers (s4 = the op word, s5 = the stream, s6 = SHB, s10 = V); r2's a20A_s3d parks SIX
   scratch words at 128, 136, 144, 160, 176, 248 (11-15: 136, 144, 152, 160, 224, 240), so the frame after it is the
   r2 record X4 (ArmStmtA.ascrA's fields ax_128 ax_136 ax_144 ax_160 ax_176 ax_248) by my local aflo_set6_20 (11-15:
   A10_topCA.aflo_set6_10; the C8 -> CB conversion of the three words at 128: my c8x3_cb20, 11-15 A10_topCA.c8x4_cbA),
   and the cursor close A_ipushLA.cur_closeA is at the stack bound sp + 256 (11-15: sp + 248); s3d takes the op word
   and reads sc_in / sc_out as rw cells; after it s2 = the op word, s3 = n_in, s4 = cap, s6 = the flush, s8 = s + 32
   (the continuation's registers at inflate's return); the frame slots 488 / 472 (cells 61 / 59; 11-15: 464 / 448).
   The walk lemmas take F fc S1 vA FB (FB = ac_fr F). pay_arena_InA is cited from my placed A_refileIG (11-15: A_refileA's,
   the same statement and proof; A_refileA is not placed). Everything else as the 11-15 text. *)
(*                   (            's lane): ARM 20 [inf_push] OF THE ORIGINAL ASan IMAGE (dsl_step inlined in
   target_run), THE TOP's CALL PART: from target_run + 0x355c (A_tr_20A.A20_K3, after the three inlined reads) to
   inflate's return A20_RET_INF, at       's phase invariant with no new block. UNREAD. Nothing is called proved.
   THIS IS        's PATCHED-SHAPE A_ipushCA.p20A_callA (the mover's twin                      ) RESTATED FOR THE
   INLINED ARM, in the form       's A10_topCA.p10o_callA gave arm 10 (the deflate twin). WHAT DIFFERS FROM THE TWIN:
   (1) NO dsl_step FRAME AND NO FAKE FRAME OF ITS OWN: the context is F itself; sp = ac_sp F - 704 = target_run's
       frame base; the invariant's frame is target_run's whole frame `aframe_cells (ac_fr F) T X (wz hn) ..`. The
       cursor piece (A_tr_20A.a20A_s3d) writes SIX of its scratch words (136, 144, 152, 160, 224, 240) in one walk:
       the frame after it is the same cells at the scratch record X4 (      's A10_topCA.aflo_set6_10, cited).
   (2) the cursor close is        's A_ipushLA.cur_closeA (cited) at the stack bound sp + 248 (the twin's: sp + 88).
   (3) the walk is       's a20A_s3d; the 16-bit value is the two inlined bytes: cap = (b0 + 256 * b1) mod 16385.
   (4) the twin's helpers are cited from my re-pointed copy A20_kitPA (= the twin A_ipushPA but for one citation);
                         from       's ATopKitA (the twin cites A_infnewA's, which is not built here).
   The inflate call, its premises, the re-file after it and the model steps are the twin's, line for line, with F2 := F.
   Every proof is closed; nothing is assumed beyond the named Section hypotheses. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateCarDef GzHeader InflateHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateW0Frame.   (* the CARw package: w0_inflate_car *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateTabsCall InflateCarTabs.   (* r3: CARt after inflate() *)
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA ZtLawsA ZtLawsPfA ZtRepLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA ZiRepLawsA A_hookStmt A_irwStmt A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameOccA DKitDA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_zallocA A_hsiteS A_hsiteA A_refileIG A_refileIS A_refileIPS A_ksiteA ShadowKitA ArmFrameA RelroLawsA A_hclearA A_tr_20A A_ipushLA A_ipushHA A20_kitPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A_ipushMA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_closeA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zleafA.   (* LibRepA revision 8 (zlib 1.4): the call's leaf *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU Require ZtKeepQ.   (* LibRepA revision 8: the CARq / CARw steps *)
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
(** the two zlength's in scope (Prelim's and ZIface's) *)
Ltac zl := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength,
             OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.
(** a disjunctive fact kept out of every lia's case split until a goal unfolds it (the twin's) *)
Definition HIDE20 (P : Prop) : Prop := P.
Ltac hide20 H := let T := type of H in change (HIDE20 T) in H.
Ltac hlia := unfold HIDE20 in *; lia.

(* ===================================================================== *)
(** ** The model's table steps around the call (the twin's RunC)         *)
(* ===================================================================== *)
Section RunC.
  Context {rc : runConstT}.
  Lemma implMDA_hd_getA : forall {B} RNG (id : Z) (k : gz_header -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS) s Q ms,
    implMDA RNG (k (hd_lookup (zt_heads (d_t d)) id) d) s Q ms ->
    implMDA RNG (bindD (ZArmsGen.hd_get (St:=PStateA) (ptr:=aptrA) id) k d) s Q ms.
  Proof.
    intros B RNG id k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (hd_lookup (zt_heads (d_t d0)) id, d0))); [intros s0; reflexivity| exact H].
  Qed.
  Lemma implMDA_hd_put_syncA : forall {B} RNG (id : Z) (h : gz_header) (k : unit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B) (d : DS)
      s Q ms,
    implMDA RNG (k tt (A_refileIPS.hput_syncA d id h)) s Q ms ->
    implMDA RNG (bindD (ZArmsGen.hd_put_sync (St:=PStateA) (ptr:=aptrA) id h) k d) s Q ms.
  Proof.
    intros B RNG id h k d s Q ms H.
    apply (A_hsiteA.implMDA_run_bind RNG _ (fun d0 => (tt, A_refileIPS.hput_syncA d0 id h))); [| exact H].
    intros s0. unfold ZArmsGen.hd_put_sync, A_refileIPS.hput_syncA. destruct (id =? 0); reflexivity.
  Qed.
  (** the D-state after the call (the grant), hd_put_sync and the slot's hstore: the model frame of one allocation *)
  Lemma mfA_refile20 : forall (d : DS) nb n' id hd' slot z' st' hn, d_pc d <= d_fe d -> d_alloc_n d <= n' <= d_alloc_n d + 1 ->
    mfA 1 d (A_refileIS.refile_iA (A_refileIPS.hput_syncA (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n') id hd')
               slot z' st' hn).
  Proof.
    intros d nb n' id hd' slot z' st' hn PC AN. unfold A_refileIS.refile_iA, A_refileIPS.hput_syncA.
    destruct (id =? 0); constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
  Qed.
  Lemma arena_refile20 : forall (d : DS) nb n' id hd' slot z' st' hn,
    d_arena (A_refileIS.refile_iA (A_refileIPS.hput_syncA (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n') id hd')
               slot z' st' hn) = d_arena d.
  Proof.
    intros d nb n' id hd' slot z' st' hn. unfold A_refileIS.refile_iA, A_refileIPS.hput_syncA.
    destruct (id =? 0); reflexivity.
  Qed.
End RunC.

(** r2: three 8-byte words as byte cells (the 11-15 A10_topCA.c8x4_cbA's proof, three words) *)
Lemma c8x3_cb20 : forall segs (m : mem) A (a b c : word), rw_cells segs m A [C8 a; C8 b; C8 c] ->
  rw_cells segs m A [CB 8 (le8 a); CB 8 (le8 b); CB 8 (le8 c)].
Proof.
  intros segs m A a b c H.
  change [C8 a; C8 b; C8 c] with ([C8 a] ++ [C8 b] ++ [C8 c]) in H.
  change [CB 8 (le8 a); CB 8 (le8 b); CB 8 (le8 c)] with ([CB 8 (le8 a)] ++ [CB 8 (le8 b)] ++ [CB 8 (le8 c)]).
  apply Startup_kit.rw_cells_app in H. destruct H as [H1 H].
  apply Startup_kit.rw_cells_app in H. destruct H as [H2 H3].
  apply (proj2 (Startup_kit.rw_cells_app segs m A _ _)). split; [exact (ASegKitA.c8_cb8S _ _ _ _ H1)|].
  apply (proj2 (Startup_kit.rw_cells_app segs m _ _ _)). split; [exact (ASegKitA.c8_cb8S _ _ _ _ H2)|].
  exact (ASegKitA.c8_cb8S _ _ _ _ H3).
Qed.

(** r2: target_run's frame below the out slot after arm 20's cursor piece: the six scratch words r2's a20A_s3d parks
    (128, 136, 144, 160, 176, 248 = ArmStmtA.ascrA's ax_128 ax_136 ax_144 ax_160 ax_176 ax_248) under ONE munch (the
    11-15 A10_topCA.aflo_set6_10's proof at the r2 cells: 16 | 3 | 1 | 1 | 1 | 1 | 8 | 1 | 39 of the 71) *)
Lemma aflo_set6_20 : forall {rc : runConstT} (m m' : mem) (S1 FB : Z) (T : atrsA) (X : ascrA) (W : list (Z * Z))
    (v128 v136 v144 v160 v176 v248 : Z),
  rw_cells psegs m S1 (aflo_cells FB T X) -> munch W m m' ->
  (forall x, S1 <= x < S1 + 128 -> outside W x) -> (forall x, S1 + 152 <= x < S1 + 160 -> outside W x) ->
  (forall x, S1 + 168 <= x < S1 + 176 -> outside W x) -> (forall x, S1 + 184 <= x < S1 + 248 -> outside W x) ->
  (forall x, S1 + 256 <= x < S1 + 568 -> outside W x) ->
  rw_cells psegs m' (S1 + 128) [C8 (wz v128); C8 (wz v136); C8 (wz v144)] ->
  rw_cells psegs m' (S1 + 160) [C8 (wz v160)] -> rw_cells psegs m' (S1 + 176) [C8 (wz v176)] ->
  rw_cells psegs m' (S1 + 248) [C8 (wz v248)] ->
  rw_cells psegs m' S1
    (aflo_cells FB T (ASCRA (ax_112 X) (ax_120 X) v128 v136 v144 (ax_152 X) v160 (ax_168 X) v176 v248 (ax_424 X))).
Proof.
  intros rc m m' S1 FB T X W v128 v136 v144 v160 v176 v248 FLO MU O1 O2 O3 O4 O5 N128 N160 N176 N248.
  set (cs := aflo_cells FB T X) in *.
  assert (E : aflo_cells FB T (ASCRA (ax_112 X) (ax_120 X) v128 v136 v144 (ax_152 X) v160 (ax_168 X) v176 v248 (ax_424 X))
              = firstn 16 cs ++ [C8 (wz v128); C8 (wz v136); C8 (wz v144)] ++ firstn 1 (skipn 19 cs)
                ++ [C8 (wz v160)] ++ firstn 1 (skipn 21 cs) ++ [C8 (wz v176)] ++ firstn 8 (skipn 23 cs)
                ++ [C8 (wz v248)] ++ skipn 32 cs) by reflexivity.
  rewrite E. clear E.
  pose proof (A_tr_closeA.rw_cells_takeA m S1 cs 16 FLO) as P1.
  pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA m S1 cs 19 FLO)) as P2.
  pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA m S1 cs 21 FLO)) as P3.
  pose proof (A_tr_closeA.rw_cells_takeA _ _ _ 8 (A_tr_closeA.rw_cells_skipA m S1 cs 23 FLO)) as P4.
  pose proof (A_tr_closeA.rw_cells_skipA m S1 cs 32 FLO) as P5.
  change (Z.of_nat (cells_size (firstn 19 cs))) with 152 in P2.
  change (Z.of_nat (cells_size (firstn 21 cs))) with 168 in P3.
  change (Z.of_nat (cells_size (firstn 23 cs))) with 184 in P4.
  change (Z.of_nat (cells_size (firstn 32 cs))) with 256 in P5.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' S1 _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P1 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 16 cs))) with 128 in Hx. exact (O1 x Hx). }
  change (Z.of_nat (cells_size (firstn 16 cs))) with 128.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 128) _ _)). split; [exact N128|].
  change (Z.of_nat (cells_size [C8 (wz v128); C8 (wz v136); C8 (wz v144)])) with 24.
  replace (S1 + 128 + 24) with (S1 + 152) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 152) _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P2 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 1 (skipn 19 cs)))) with 8 in Hx. apply O2. lia. }
  change (Z.of_nat (cells_size (firstn 1 (skipn 19 cs)))) with 8. replace (S1 + 152 + 8) with (S1 + 160) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 160) _ _)). split; [exact N160|].
  change (Z.of_nat (cells_size [C8 (wz v160)])) with 8. replace (S1 + 160 + 8) with (S1 + 168) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 168) _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P3 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 1 (skipn 21 cs)))) with 8 in Hx. apply O3. lia. }
  change (Z.of_nat (cells_size (firstn 1 (skipn 21 cs)))) with 8. replace (S1 + 168 + 8) with (S1 + 176) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 176) _ _)). split; [exact N176|].
  change (Z.of_nat (cells_size [C8 (wz v176)])) with 8. replace (S1 + 176 + 8) with (S1 + 184) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 184) _ _)). split.
  { apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P4 MU). intros x Hx.
    change (Z.of_nat (cells_size (firstn 8 (skipn 23 cs)))) with 64 in Hx. apply O4. lia. }
  change (Z.of_nat (cells_size (firstn 8 (skipn 23 cs)))) with 64. replace (S1 + 184 + 64) with (S1 + 248) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegs m' (S1 + 248) _ _)). split; [exact N248|].
  change (Z.of_nat (cells_size [C8 (wz v248)])) with 8. replace (S1 + 248 + 8) with (S1 + 256) by lia.
  apply (ShadowKitA.rw_cells_munch psegs W m m' _ _ P5 MU). intros x Hx.
  change (Z.of_nat (cells_size (skipn 32 cs))) with 312 in Hx. apply O5. lia.
Qed.

Section P20oC.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation AX8 := (ax8A LIB LibRepA.hpA AI glob_shzA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrA.d___stack_chk_guard /\ AddrA.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrA.d_ofl_lock /\ (AddrA.d_stdin__buf + 0x20) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrA.img_lo /\ (AddrA.seg1_lo + 0x1000) <= snd iv.
  (** the zalloc hook's cells are client image data *)
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** the calls: inflate() (g-residue's A_infwStmt), the slot's re-file after it *)
  Hypothesis INFW : A_infwStmt.inflate_stmtA AI RESV.
  Hypothesis REFILE_P : A_refileIPS.refile_infPA_stmt SD SI ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA.
  (** the image tables a call reads through their shadow *)
  Hypothesis GS_FL20 : forall m, glob_shzA m -> shz psegs m A_tr_20A.A_FLUSHES20 20.
  Hypothesis GS_INF : forall m, glob_shzA m ->
    shz0 psegs m A_infwStmt.INF_LENFIX_A 2048 /\ shz0 psegs m A_infwStmt.INF_DISTFIX_A 128
    /\ shz psegs m A_infwStmt.INF_ORDER_A 38.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Hypothesis GS_IT : forall m, glob_shzA m ->
    shz psegs m AddrA.d_inflate_table__lbase 62 /\ shz psegs m AddrA.d_inflate_table__lext 62 /\ shz0 psegs m AddrA.d_inflate_table__dbase 64 /\ shz0 psegs m AddrA.d_inflate_table__dext 64.

  (** THE CALL, from A20_ZS (target_run + 0x32a0) to inflate's return *)
  Lemma p20o_callA : forall (F : actxA) (RNG0 RNG : footprint) (m0 : mem) (d0 d2 : DS) LA2 LBL ps K
      (d : DS) s m c errv (slot : N) (hn : Z) (z : zstrm) (ist : inflate_state) (pv : Z) (inb : list Z)
      (b0 b1 bb DI DO : Z) (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A3 A4 : Z)
      (T : atrsA) (X : ascrA) (sn stw h2 : word) (fsv : list cell)
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 y6 y7 x8 y10 y13 y14 y16 y17 x18 x19 x20 x23 x24 x25 x27 y28 y29 y30 y31 : word)
      (Q : Z * DS -> PStateA -> footprint -> machine_state -> Prop),
    let sp := ac_sp F - 704 in
    let X4 := ASCRA (ax_112 X) (ax_120 X) (Z.shiftr (pv + 24) 3 + SHB) (Z.shiftr pv 3 + SHB) (pv + 24) (ax_152 X)
                    (pv + 8) (ax_168 X) (Z.shiftr (pv + 32) 3 + SHB) (Z.shiftr (pv + 8) 3 + SHB) (ax_424 X) in
    actx_okA F -> fpA F RNG0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    cells_size fsv = 104%nat ->
    AX8 F RNG m0 d0 d2 LA2 LBL ps sp (aframe_cells (ac_fr F) T X (wz hn) sn stw h2 fsv) K d s m c [] errv ->
    0 <= K ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> d_alloc_n d + 1 < 2^31 ->
    (slot < 16)%N -> nthN slot (d_h d2) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |} ->
    nthN slot ps 0 = pv -> 0 <= hn < 2^64 ->
    LA2 = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)] ->
    zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb -> bytes_at psegs m DI (to_bytes inb) ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= bb < 256 -> frm0 fc ->
    (* the continuation at inflate's return, the slot re-filed *)
    (forall (ist' : inflate_state) (zr : ZRet) (hd' : gz_header) (d' : DS) (s' : PStateA) (RNG' : footprint) (m' : mem)
            (NL : list ablk3) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32),
       let d4 := A_refileIS.refile_iA (A_refileIPS.hput_syncA d' (is_head ist) hd') slot (zr_strm zr) ist' hn in
       let cap := (b0 + 256 * b1) mod 16385 in
       let fl := bb mod 5 in
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG' -> frm0 fc' -> mfA 1 d d4 ->
       AX8 F RNG' m0 d0 d4 LA2 (NL ++ LBL) ps sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv) (K + 1) d4 s' m' c []
         errv ->
       -2^31 <= zr_rc zr < 2^31 ->
       A_infwStmt.zi_cursorsA m' pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr)
         (DO + zlength (zr_output zr)) (cap - zlength (zr_output zr)) ->
       (exists junk', rw_cells psegs m' DO [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                            CB (Z.to_nat (cap - zlength (zr_output zr))) junk']) ->
       -4 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= cap ->
       Forall (fun b => 0 <= b < 256) (zr_output zr) ->
       implMDA RNG' (A_ipushMA.p20A_tailM RESV hn ist (zlength inb) cap (ASegKitA.inf_flushA fl) zr d4) s' Q
         (MS (mkR (wz A_tr_20A.A20_RET_INF) (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 (wz sp) (wz (zr_rc zr))
                  a1 a2 a3 a4 a5 a6 a7 x20 (wz (zlength inb)) (wz cap) (wz pv)
                  (wz (ASegKitA.inf_flushA fl)) x23 (wz (pv + 32)) x25 (wz (V_A F)) x27 t3 t4 t5 t6)
             FR' (ret_pc (wz A_tr_20A.A20_RET_INF)) fc' None m' (seg_rom psegs))) ->
    implMDA RNG (A_ipushMA.p20A_callM RESV slot hn z ist inb (Z.to_N ((b0 + 256 * b1) mod 16385)) (Z.to_N bb mod 5)%N d) s Q
      (MS (mkR y1 (wz sp) (wz (ac_gp F)) (wz RATP_A) (wz (zlength inb)) y6 y7 x8 (wz sp) y10 (wz b0) (wz (b1 * 256))
               y13 y14 (wz (bb mod 5)) y16 y17
               x18 x19 x20 (wz pv) (wz SHB) x23 x24 x25 (wz (V_A F)) x27 y28 y29 y30 y31)
          FR (wz A_tr_20A.A20_ZS) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG m0 d0 d2 LA2 LBL ps K d s m c errv slot hn z ist pv inb b0 b1 bb DI DO LA0 p1 p2 p3 p4 A3 A4
           T X sn stw h2 fsv FR fc y1 y6 y7 x8 y10 y13 y14 y16 y17 x18 x19 x20 x23 x24 x25 x27 y28 y29 y30 y31 Q
           sp X4 AOK FP FPLE FSV AX K0 RSV ROOM SLT NTH PWSL HNR ELA INL INB BYI B0R B1R BBR FC KC.
    pose proof (actx_okA_site F AOK) as AOK2.
    pose proof AX as (MO & FRM & FSZ & SPL4 & PR0 & EH & ET & EB & EA & MF & DI0 & PWS & LR2 & ABO2).
    assert (FP2 : fpA F RNG) by (fpAk FPLE; exact FP).
    cbn [app] in MO.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA2 LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB).
    hide20 FKR. hide20 RV.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FP2 as (FSTK2 & FSTKS2 & FIMG2 & FIMGS2 & FAKR2 & FV2 & FVS2 & FFR2 & FFRS2).
    destruct LR as (HA & LX).
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    rewrite PWS in LX, SLOTS, SAP, SWA, BTA, PL16.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (NTHd : nthN slot (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |})
      by (rewrite EH; exact NTH).
    assert (NTHi : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hn |})
      by (rewrite <- nthN_nth; exact NTHd).
    assert (PWSi : nth (N.to_nat slot) ps 0 = pv) by (rewrite <- nthN_nth; exact PWSL).
    pose proof (SLOTS (N.to_nat slot) SLT') as SR. rewrite NTHi, PWSi in SR.
    destruct SR as (_ & HPV & ((sblk & Hsblk & Epv & Hssz) & SRI)).
    (* ---- the z_stream: its block in the library arena, its cells, its shadow ---- *)
    assert (HsL : In sblk (ac_lb F ++ LA2 ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hsblk).
    pose proof (blkA_range AI _ _ _ F LA2 LBL m _ HP HsL) as (BKs & B1s & BTs).
    destruct sblk as [[psb Asb] ksb]. unfold ab3_addr, ab3_size in Epv, Hssz, BKs, B1s, BTs. cbn [fst snd] in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKs.
    assert (BKs0 : AddrA.img_hi <= Asb) by (clear - BKs; lia). hide20 BKs.
    pose proof SRI as (st0 & SEQ0 & S0 & W0 & h0 & ZS0 & _).
    destruct ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ZCUR & _ & _ & _ & _ & PVP & PV8 & _).
    destruct ZCUR as (ni0 & ai0 & no0 & ao0 & rs0 & CNI & CAI & CNO & CAO & _).
    rewrite Z.add_0_r in CNI.
    assert (C0 : rw_cells psegs m pv [C8 ni0; C4 ai0])
      by (apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m pv [C8 ni0] [C4 ai0]));
          split; [exact CNI| exact CAI]).
    assert (C24 : rw_cells psegs m (pv + 24) [C8 no0; C4 ao0])
      by (apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (pv + 24) [C8 no0] [C4 ao0]));
          split; [exact CNO| replace (pv + 24 + Z.of_nat (cells_size [C8 no0])) with (pv + 32) by (cbn; lia); exact CAO]).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m psb Asb ksb pv 112 HP (In_LBa_l _ _ _ _ HsL) ltac:(lia) ltac:(lia) ltac:(lia))
      as (SZP & AWP & RPV & WPV).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.DKitDA.shz_shz0D psegs m pv 112
                  ltac:(clear - PV8; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) SZP)
      as SZ0P.
    assert (SHP : forall k, 0 <= k < 14 -> u8ro psegs m (Z.shiftr (pv + 8 * k) 3 + SHB) [Z_to_bv 8 0])
      by (intros k Hk; exact (A20_kitPA.shz0_gran20 m pv 112 k SZ0P ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
    (* ---- the scratch: sc_in = DI (8208-byte block), sc_out = DO (16400-byte block) ---- *)
    pose proof SCR as (_ & _ & _ & _ & LA0' & q1 & q2 & q3 & q4 & B1 & B2 & B3s & B4s & k1 & k2 & k3 & ELA' & CIN & COUT & CDI
                       & CWI & J1 & J2 & J3).
    assert (EB12 : B1 = DI - 16 /\ B2 = DO - 16).
    { rewrite ELA in ELA'. apply (f_equal (@rev ablk3)) in ELA'. rewrite !rev_app_distr in ELA'. cbn [rev app] in ELA'.
      injection ELA'. intros. split; lia. }
    destruct EB12 as [EB1 EB2]. subst B1 B2.
    replace (DI - 16 + 16) with DI in CIN, J1 by lia. replace (DO - 16 + 16) with DO in COUT, J2 by lia.
    assert (HiL : In (p1, DI - 16, 8208) (ac_lb F ++ LA2 ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; right; left; reflexivity. }
    assert (HoL : In (p2, DO - 16, 16400) (ac_lb F ++ LA2 ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. rewrite ELA. apply in_or_app; right.
      right; right; left; reflexivity. }
    pose proof (blkA_range AI _ _ _ F LA2 LBL m _ HP HiL) as (BKi & _ & BTi).
    pose proof (blkA_range AI _ _ _ F LA2 LBL m _ HP HoL) as (BKo & _ & BTo).
    unfold ab3_addr, ab3_size in BKi, BTi, BKo, BTo. cbn [fst snd] in BKi, BTi, BKo, BTo.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKi, BKo.
    assert (BKi0 : AddrA.img_hi <= DI - 16) by (clear - BKi; lia). assert (BKo0 : AddrA.img_hi <= DO - 16) by (clear - BKo; lia).
    hide20 BKi. hide20 BKo.
    (* ---- the model: hd_get ; the flush and the cap as the machine's ---- *)
    unfold A_ipushMA.p20A_callM. cbv zeta.
    apply implMDA_hd_getA. cbv beta.
    set (hd := hd_lookup (zt_heads (d_t d)) (is_head ist)).
    rewrite (A20_kitPA.inf_flushes_eq20 bb BBR).
    pose proof (Z.mod_pos_bound (b0 + 256 * b1) 16385 ltac:(lia)) as CAPR. pose proof (Z.mod_pos_bound bb 5 ltac:(lia)) as FLR.
    rewrite Z2N.id by lia.
    set (cap := (b0 + 256 * b1) mod 16385) in *. set (fl := bb mod 5) in *.
    (* ---- target_run's frame: the words the cursor piece reads and overwrites (A10_topCA's form) ---- *)
    pose proof FRM as FRM0. unfold aframe_cells in FRM0.
    destruct (proj1 (Startup_kit.rw_cells_app psegs m sp (aflo_cells (ac_fr F) T X) _) FRM0) as [FLO FHI].
    rewrite aflo_cells_size in FHI. change (Z.of_nat 568) with 568 in FHI.
    assert (C488 : rw_cells psegs m (sp + 488) [C8 (wz A_tr_20A.A20_P514)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 61 FLO)).
    assert (C472 : rw_cells psegs m (sp + 472) [C8 (wz A_tr_20A.A20_P51C)])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 59 FLO)).
    assert (Q128 : rw_cells psegs m (sp + 128) [CB 8 (le8 (wz (ax_128 X))); CB 8 (le8 (wz (ax_136 X)));
                                                CB 8 (le8 (wz (ax_144 X)))])
      by exact (c8x3_cb20 psegs m (sp + 128) (wz (ax_128 X)) (wz (ax_136 X)) (wz (ax_144 X))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 3 (A_tr_closeA.rw_cells_skipA _ _ _ 16 FLO))).
    assert (Q160 : rw_cells psegs m (sp + 160) [CB 8 (le8 (wz (ax_160 X)))])
      by exact (ASegKitA.c8_cb8S psegs m (sp + 160) (wz (ax_160 X))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 20 FLO))).
    assert (Q176 : rw_cells psegs m (sp + 176) [CB 8 (le8 (wz (ax_176 X)))])
      by exact (ASegKitA.c8_cb8S psegs m (sp + 176) (wz (ax_176 X))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 22 FLO))).
    assert (Q248 : rw_cells psegs m (sp + 248) [CB 8 (le8 (wz (ax_248 X)))])
      by exact (ASegKitA.c8_cb8S psegs m (sp + 248) (wz (ax_248 X))
                  (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 31 FLO))).
    (* ---- the flush's shadow byte ---- *)
    destruct (A20_kitPA.flush_sh20 m fl (GS_FL20 m GS) FLR) as (kf & SHF & KF). hide20 KF.
    (* ==== a20A_s3d: the four cursors, the parked addresses, the cap, the flush ; jal inflate ==== *)
    assert (SPR : 2 ^ 32 <= sp /\ sp + 704 <= 2 ^ 47) by (subst sp; unfold ARM_STACK_A in *; lia).
    apply A_zallocA.implMDA_prefix.
    eapply (A_tr_20A.a20A_s3d FR fc sp (V_A F) (ac_fr F) _ RNG m pv (zlength inb) b0 b1 fl DI DO kf x20 ni0 ai0 no0 ao0
              (le8 (wz (ax_128 X))) (le8 (wz (ax_136 X))) (le8 (wz (ax_144 X))) (le8 (wz (ax_160 X)))
              (le8 (wz (ax_176 X))) (le8 (wz (ax_248 X)))).
    { unfold ASegKitA.zsblkS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
      subst sp. unfold ARM_STACK_A in *. clear - BKs Epv Hssz BTs AL AH ALO ALS AAB AB47. unfold HIDE20 in *.
      Z.div_mod_to_equations. lia. }
    { clear - SPR. lia. }
    { clear - SPR. lia. }
    { zl. clear - INL. lia. }
    { clear - B0R. lia. }
    { clear - B1R. lia. }
    { clear - FLR. lia. }
    { clear - BKi0 BTi AH. lia. }
    { clear - BKo0 BTo AH. lia. }
    { exact MI. }
    { exact C488. }
    { exact C472. }
    { exact CIN. }
    { exact COUT. }
    { exact SHF. }
    { unfold HIDE20 in KF. exact KF. }
    { exact C0. }
    { exact C24. }
    { pose proof (SHP 0 ltac:(lia)) as X0. rewrite Z.mul_0_r, Z.add_0_r in X0. exact X0. }
    { exact (SHP 1 ltac:(lia)). }
    { exact (SHP 3 ltac:(lia)). }
    { exact (SHP 4 ltac:(lia)). }
    { exact Q128. }
    { exact Q160. }
    { exact Q176. }
    { exact Q248. }
    { exact FIMG2. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RPV| lia| lia]. }
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng in WPV.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact WPV| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF,
          SHB; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVP PV8; Z.div_mod_to_equations; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK2| |]; subst sp; unfold ARM_STACK_A in *;
        clear - ALS TOP; lia. }
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FIMGS2| |];
        unfold shadow_of, A_tr_20A.A_FLUSHES20; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold SHB;
        clear - FLR; Z.div_mod_to_equations; lia. }
    intros m4 MU4 WM4 MI4 C0' C24' N128 N160 N176 N248 z12 z13 z14.
    replace (b1 * 256 + b0) with (b0 + 256 * b1) in C24' |- * by lia.
    change ((b0 + 256 * b1) mod 16385) with cap in C24' |- *.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    set (W4 := [(pv, pv + 12); (pv + 24, pv + 36); (sp + 128, sp + 152); (sp + 160, sp + 168); (sp + 176, sp + 184);
                (sp + 248, sp + 256)]) in MU4.
    (* ---- the frame after the stores: the six parked words (the scratch record X4), the rest kept ---- *)
    assert (OUTF : forall x, sp <= x -> ~ (sp + 128 <= x < sp + 152) -> ~ (sp + 160 <= x < sp + 168) ->
                             ~ (sp + 176 <= x < sp + 184) -> ~ (sp + 248 <= x < sp + 256) -> outside W4 x).
    { intros x H1 H2 H3 H4 H5. subst W4. cbn [outside]. subst sp. unfold ARM_STACK_A in *.
      clear - H1 H2 H3 H4 H5 Epv Hssz BTs ALO ALS AL. repeat split; try exact I; lia. }
    assert (FLO4 : rw_cells psegs m4 sp (aflo_cells (ac_fr F) T X4)).
    { apply (aflo_set6_20 m m4 sp (ac_fr F) T X W4 _ _ _ _ _ _ FLO MU4);
        [ intros x Hx; apply OUTF; lia | intros x Hx; apply OUTF; lia | intros x Hx; apply OUTF; lia
        | intros x Hx; apply OUTF; lia | intros x Hx; apply OUTF; lia
        | exact N128 | exact N160 | exact N176 | exact N248 ]. }
    assert (FHI4 : rw_cells psegs m4 (sp + 568) (C8 (wz hn) :: afhi_cells sn stw h2 fsv)).
    { apply (ShadowKitA.rw_cells_munch psegs W4 m m4 _ _ FHI MU4). intros x [Hx _]. apply OUTF; lia. }
    assert (FR4 : rw_cells psegs m4 sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)).
    { unfold aframe_cells. apply (proj2 (Startup_kit.rw_cells_app psegs m4 sp _ _)). split; [exact FLO4|].
      rewrite aflo_cells_size. change (Z.of_nat 568) with 568. exact FHI4. }
    assert (FSZ4 : sp + Z.of_nat (cells_size (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)) = ac_sp F).
    { rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). subst sp. lia. }
    (* ---- the cursor stores as a re-file in place (A_ipushLA.cur_closeA at sp + 256: the parked words below it) ---- *)
    assert (ZP : forall a, 0 <= a < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA2 LBL) (sp + 256) a ->
                 ~ LibRepA.cur_ivlA pv a ->
                 m4 (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m4 (Mem.wa a) <> None)).
    { intros a Ha AC NC. split; [| apply WM4].
      assert (NS : a < sp + 128 \/ sp + 256 <= a).
      { destruct AC as [AC|[AC|[AC|AC]]].
        - lia.
        - destruct AC as (iv & Hiv & I1 & I2).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X0.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X0. subst sp. unfold ARM_STACK_A in *. lia.
        - destruct AC as (b & Hb & R).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ b HP Hb) as (X1 & X2 & X3).
          subst sp. unfold ARM_STACK_A in *. lia.
        - destruct AC as (a' & Ha' & E). subst a.
          assert (A47 : 0 <= a' < 2 ^ 47).
          { destruct Ha' as [X0|[X0|X0]].
            - lia.
            - destruct X0 as (iv & Hiv & I1 & I2).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1. lia.
            - destruct X0 as (cls & A0 & n0 & Hb & R).
              pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb)
                as (X1 & X2 & X3).
              cbn in X1, X2, X3. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in X1. lia. }
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanEmbed.ASHOFF.
          rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. subst sp. unfold ARM_STACK_A in *.
          clear - A47 AL ALO ALS. Z.div_mod_to_equations. lia. }
      apply MU4. rewrite Mem.wa_unsigned by lia. subst W4. cbn [outside].
      unfold LibRepA.cur_ivlA in NC. lia. }
    assert (FW4 : Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_range CI (LBa F LA2 LBL)
                                      (ATOP + 4096) (fst iv) (snd iv - fst iv)) W4).
    { subst W4. constructor; [| constructor; [| constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]]]].
      - right; left. exists (to_ablock (psb, Asb, ksb)). split; [exact (In_LBa_l _ _ _ _ HsL)| cbn; lia].
      - right; left. exists (to_ablock (psb, Asb, ksb)). split; [exact (In_LBa_l _ _ _ _ HsL)| cbn; lia].
      - left; left. cbn [fst snd]. subst sp. unfold ARM_STACK_A in *. lia.
      - left; left. cbn [fst snd]. subst sp. unfold ARM_STACK_A in *. lia.
      - left; left. cbn [fst snd]. subst sp. unfold ARM_STACK_A in *. lia.
      - left; left. cbn [fst snd]. subst sp. unfold ARM_STACK_A in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m4 W4 HP MU4 WM4 FW4) as HP4.
    assert (AEF4 : aef_cells psegs PAEF_BLOCK PAEF_EXT m4 d).
    { apply (ATopKitA.aef_cells_munchNA W4 m m4 d AEF MU4 WM4). subst W4.
      constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; subst sp; unfold ARM_STACK_A in *; lia|
        constructor; [cbn; subst sp; unfold ARM_STACK_A in *; lia| constructor; [cbn; subst sp; unfold ARM_STACK_A in *; lia|
        constructor; [cbn; subst sp; unfold ARM_STACK_A in *; lia| constructor]]]]]]. }
    assert (RT4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m4).
    { apply (A_hclearA.rt_cellsA_munch W4 m m4 RT MU4 WM4). intros x Hx. unfold A_hclearA.A_rt_pages in Hx.
      subst W4. cbn [outside]. subst sp. unfold ARM_STACK_A in *.
      clear - Hx BKs0 Epv ALO ALS AL. repeat split; try exact I; lia. }
    assert (ST4 : stk psegs m4 (ac_lo F) (sp + 256)).
    { destruct (stk_split psegs m (ac_lo F) sp (ac_sp F) STK ltac:(subst sp; unfold ARM_STACK_A in *; lia)) as [S1 _].
      pose proof (stk_transport_disjoint psegs W4 m m4 (ac_lo F) sp S1 MU4 WM4) as S2.
      assert (S3 : stk psegs m4 (ac_lo F) sp).
      { apply S2. subst W4. cbn [disjoint_from]. subst sp. unfold ARM_STACK_A in *.
        clear - Epv Hssz BTs ALO ALS AL. repeat split; try exact I; lia. }
      exact (stk_release psegs m4 (ac_lo F) sp _ S3 (A_tr_closeA.rw_cells_takeA _ _ _ 32 FLO4)
               ltac:(subst sp; unfold ARM_STACK_A in *; lia)). }
    assert (CUR4 : exists ni ai no ao : word, LibRepA.zs_curwA m4 pv ni ai no ao).
    { exists (wz DI), (wz (zlength inb)), (wz DO), (wz cap). unfold LibRepA.zs_curwA. rewrite Z.add_0_r.
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m4 pv [C8 (wz DI)]
                         [C4 (wz (zlength inb))]) C0') as [X1 X2].
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m4 (pv + 24) [C8 (wz DO)]
                         [C4 (wz cap)]) C24') as [X3 Xq4].
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
      replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz DO)])) by (cbn; lia). exact Xq4. }
    destruct (A_ipushLA.cur_closeA AI glob_shzA GS_FRAME ACI_FILE ACI_BUF ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV
                ACI_SSP ACI_BUFH ACI_RSEG F RNG d s m m4 c LA2 LBL errv HA slot z ist hn pv (sp + 256)
                AOK2 MO ltac:(rewrite PWS; exact LX) DI0 SLT NTHd ltac:(rewrite PWS; exact PWSL)
                ltac:(subst sp; unfold ARM_STACK_A in *; lia)
                ltac:(subst sp; lia) ZP HP4 AEF4 MI4 RT4 ST4 CUR4)
      as (MO4 & PR4 & LX4).
    (* ==== inflate(s, flush) (A_infwStmt.inflate_stmtA) ==== *)
    pose proof MO4 as (V4 & REL4 & WF4 & CH4 & SCR4 & HPx & LR4 & AEFx & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                       & SPC4 & MIx & STK4 & AUX4 & RTx & SZS4 & SW4 & SZV4 & GS4 & VH4 & PEN4).
    cbn [app] in CH4, SCR4.
    pose proof LX4 as ((STA4 & FRA4) & (TR4 & SLOTS4) & LRL4 & PERM4 & SAP4 & LEN44 & HL164 & PL164 & SWA4 & ZTI4 & BTA4).
    rewrite PWS in SLOTS4, SAP4.
    pose proof (SLOTS4 (N.to_nat slot) SLT') as SR4. rewrite NTHi, PWSi in SR4.
    destruct SR4 as (_ & _ & (_ & SRI4)).
    pose proof ZTI4 as (HF4 & IBI4 & DG4 & IH4 & IV4 & FT4 & XL4 & RD4 & RI4 & WB4).
    assert (INE : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; lia).
    assert (HIN : is_head ist <> 0 -> In (is_head ist) (map fst (zt_heads (d_t d)))).
    { intros HN. destruct (IH4 _ z ist INE ltac:(rewrite NTHi; reflexivity)) as [X0|X0]; [contradiction| exact X0]. }
    assert (CARS0 : LibRepA.CARS ist) by exact (RI4 _ z ist INE ltac:(rewrite NTHi; reflexivity)).
    pose proof (LibRepA.cars_car _ CARS0) as CAR0.
    assert (HPP : exists hpp, A_infwStmt.head_atA HA ist hpp /\ (hpp <> 0 -> is_head ist <> 0)).
    { destruct (Z.eq_dec (is_head ist) 0) as [H0|HN].
      - exists 0. unfold A_infwStmt.head_atA. rewrite H0. cbn. split; [reflexivity| intros X0; exfalso; apply X0; reflexivity].
      - destruct (A20_kitPA.head_rep_lookup20 m4 (d_t d) LA2 HA (is_head ist) TR4 (HIN HN)) as (_ & (s0' & Es0 & _ & GC) & _).
        exists s0'. unfold A_infwStmt.head_atA. rewrite (proj2 (Z.eqb_neq _ _) HN). split; [exact Es0| intros _; exact HN]. }
    destruct HPP as (hpp & HAT & HPN).
    (* the heap's list in the shapes blk_apart_split20 reads *)
    set (T4 := [(p4, A4, 32784); (p3, A3, 32784); (p2, DO - 16, 16400); (p1, DI - 16, 8208)]) in *.
    assert (HPa : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA0 ++ T4 ++ LBL) ++ ac_fk F) m4).
    { unfold LBa in HP4. rewrite ELA, <- app_assoc in HP4. exact HP4. }
    assert (HPb : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock ((ac_lb F ++ LA0) ++ T4 ++ LBL ++ []) ++ ac_fk F) m4).
    { rewrite app_nil_r, <- app_assoc. exact HPa. }
    assert (HPc : AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA0 ++ (T4 ++ LBL) ++ []) ++ ac_fk F) m4).
    { rewrite app_nil_r. exact HPa. }
    rewrite ELA in Hsblk. rewrite A20_kitPA.pay_arena_tail20 in Hsblk.
    assert (HiT : In (p1, DI - 16, 8208) T4) by (right; right; right; left; reflexivity).
    assert (HoT : In (p2, DO - 16, 16400) T4) by (right; right; left; reflexivity).
    pose proof (A20_kitPA.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hsblk HiT) as DSI.
    pose proof (A20_kitPA.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hsblk HoT) as DSO.
    unfold ab3_addr, ab3_size in DSI, DSO. cbn [fst snd] in DSI, DSO. hide20 DSI. hide20 DSO.
    assert (DIO : DI - 16 + 8208 <= DO - 16 \/ DO - 16 + 16400 <= DI - 16).
    { assert (NE : to_ablock (p1, DI - 16, 8208) <> to_ablock (p2, DO - 16, 16400))
        by (intros E; injection E; clear; lia).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP4
                    (In_LBa_l _ _ _ _ HiL) (In_LBa_l _ _ _ _ HoL) NE) as D.
      cbn in D. clear - D. lia. }
    hide20 DIO.
    (* a stream block (in LBL) lies apart from the scratch blocks and the payload arena *)
    assert (DBT : forall b blk, LibRepA.bmapA (d_blocks d) LBL b = Some blk -> forall x, In x T4 ->
                  ab3_addr x + ab3_size x <= ab3_addr blk \/ ab3_addr blk + ab3_size blk <= ab3_addr x).
    { intros b blk E x Hx. exact (A20_kitPA.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPb Hx
                                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)). }
    assert (DBA : forall b blk, LibRepA.bmapA (d_blocks d) LBL b = Some blk -> forall x, In x LA0 ->
                  ab3_addr x + ab3_size x <= ab3_addr blk \/ ab3_addr blk + ab3_size blk <= ab3_addr x).
    { intros b blk E x Hx. exact (A20_kitPA.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPc Hx
                                    (in_or_app _ _ _ (or_intror (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)))). }
    assert (BLB : forall b blk, LibRepA.bmapA (d_blocks d) LBL b = Some blk ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (ab3_addr blk) (ab3_addr blk + ab3_size blk)
                  /\ 1 <= ab3_size blk /\ ab3_addr blk + ab3_size blk <= ATOP).
    { intros b blk E. apply (blkA_range AI _ _ _ F LA2 LBL m4 _ HP4).
      apply in_or_app; right; apply in_or_app; right. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E). }
    (* the output's cells: sc_out's payload, cap bytes of it *)
    pose proof SCR4 as (_ & _ & _ & _ & LA0'' & r1 & r2 & r3 & r4 & E1 & E2 & E3 & E4 & i1 & i2 & i3 & ELA'' & CIN4 & COUT4
                        & CDI4 & CWI4 & J14 & J24 & J34).
    assert (EO4 : E2 = DO - 16).
    { rewrite ELA in ELA''. apply (f_equal (@rev ablk3)) in ELA''. rewrite !rev_app_distr in ELA''. cbn [rev app] in ELA''.
      injection ELA''. intros. lia. }
    subst E2. replace (DO - 16 + 16) with DO in COUT4, J24 by lia.
    pose proof (rw_cells_split_CB psegs m4 DO [] 16384 i2 [] [Z.to_nat cap; Z.to_nat (16384 - cap)] J24
                  ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia;
                        replace (cap + (16384 - cap)) with 16384 by lia; reflexivity)) as JO.
    cbn [mk_CB_cells app] in JO.
    change (rw_cells psegs m4 DO ([CB (Z.to_nat cap) (firstn (Z.to_nat cap) i2)]
                                  ++ [CB (Z.to_nat (16384 - cap)) (firstn (Z.to_nat (16384 - cap)) (skipn (Z.to_nat cap) i2))]))
      in JO.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app in JO. destruct JO as [JO1 _].
    assert (ZC4 : A_infwStmt.zi_cursorsA m4 pv DI (zlength inb) DO cap).
    { unfold A_infwStmt.zi_cursorsA. rewrite Z.add_0_r.
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m4 pv [C8 (wz DI)]
                         [C4 (wz (zlength inb))]) C0') as [X1 X2].
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m4 (pv + 24) [C8 (wz DO)]
                         [C4 (wz cap)]) C24') as [X3 Xq4].
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
      replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz DO)])) by (cbn; lia). exact Xq4. }
    assert (BY4 : bytes_at psegs m4 DI (to_bytes inb)).
    { eapply ShadowKitA.bytes_at_munch; [exact BYI| exact MU4|]. intros i Hi. subst W4. cbn [outside].
      assert (LI : length (to_bytes inb) = length inb) by (unfold to_bytes; apply length_map).
      unfold zlength in INL. subst sp. unfold ARM_STACK_A in *. clear - Hi LI INL DSI Epv Hssz BTi ALO ALS AL. hlia. }
    destruct (A20_kitPA.arena_chain_cellA20 m4 _ _ LA2 p1 (DI - 16) 8208 CH4
                ltac:(rewrite ELA; apply in_or_app; right; exact HiT)) as (nx & CCH).
    pose proof (A20_kitPA.pad0_20 m4 (DI - 16) nx CCH) as PAD.
    replace (DI - 16 + 16 - 4) with (DI - 4) in PAD by lia.
    pose proof RTx as (SHB4 & UAR4 & _).
    assert (USP : bv_unsigned (wz sp) = sp) by (rewrite unsigned_lit by (subst sp; unfold ARM_STACK_A in *; lia); reflexivity).
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { (* LibRepA revision 8 (zlib 1.4): the call's LEAF is kept (A_zleafA), for CARq / CARw across inflate() *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply (INFW (ac_L F) RNG d s (ac_lb F ++ LA2) LBL (ac_fk F) HA m4)
        with (lo := ac_lo F) (pv := pv) (inp := DI) (outp := DO) (out_cap := cap) (hp := hpp) (inb := inb) (z := z)
             (ist := ist) (hd := hd) (junk := firstn (Z.to_nat cap) i2).
      all: try rewrite USP.
      - exact (A_ipushHA.zi_hook_pre_ofA AI glob_shzA RESV HCI F RNG d s m4 c LA2 LBL errv HA sp
                 (wz A_tr_20A.A20_RET_INF) (wz RATP_A) fc A_infwStmt.INFW_STACK_A AOK2 FP2 MO4 LX4 DI0 RSV ROOM
                 ltac:(unfold A_infwStmt.INFW_STACK_A; lia)
                 ltac:(subst sp; unfold A_infwStmt.INFW_STACK_A, ARM_STACK_A; lia)
                 ltac:(subst sp; lia)
                 ltac:(subst sp; clear - A32; Z.div_mod_to_equations; lia) eq_refl
                 ltac:(unfold A_tr_20A.A20_RET_INF; rewrite unsigned_lit by (cbn; lia); reflexivity) FC).
      - subst sp. unfold ARM_STACK_A in *. lia.
      - exact (atraces_inA _ _ (proj2 (proj2 (proj2 VAB))) (or_introl eq_refl)).
      - exact UZ1.
      - exact UAR4.
      - exact SHB4.
      - rewrite <- app_assoc. exact (ArmFrameA.sm_free_LBa F LA2 LBL 0 (proj1 (proj2 VAB))).
      - exact FAKR2.
      - exact FKR.
      - exact SRI4.
      - exact PV8.
      - exists (psb, Asb, ksb). split; [rewrite <- app_assoc; exact HsL| unfold ab3_addr, ab3_size; cbn; lia].
      - unfold A_irwStmt.zi_apartA, A_irwStmt.strm_ivlsIA. rewrite USP. constructor.
        + right. cbn [fst snd]. lia.
        + unfold A_irwStmt.blk_ivlsIA. apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv.
          destruct Hiv as (b & _ & Hb). destruct (LibRepA.bmapA (d_blocks d) LBL b) as [blk|] eqn:E; [| destruct Hb].
          destruct Hb as [<-|[]]. right. cbn [fst snd]. destruct (BLB b blk E) as (_ & _ & X0).
          lia.
      - split.
        + exact (A20_kitPA.blk_slice20 AI _ _ _ _ _ m4 (psb, Asb, ksb) pv 112 HP4 HsL ltac:(unfold ab3_addr; cbn; lia)
                   ltac:(unfold ab3_addr, ab3_size; cbn; lia)).
        + intros b blk _ E. exact (A20_kitPA.blk_slice20 AI _ _ _ _ _ m4 blk (ab3_addr blk) (ab3_size blk) HP4
                                     (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror
                                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ E)))))
                                     ltac:(lia) ltac:(lia)).
      - exact CAR0.
      - exact ZC4.
      (* the input, with its pad *)
      - exact BY4.
      - exact INB.
      - zl. lia.
      - exact PAD.
      - clear - BKi0. lia.
      - unfold amem_rng, HIGHMEM_LO, SHB. zl. clear - BKi BTi AH INL. hlia.
      - exists (p1, DI - 16, 8208). split; [rewrite <- app_assoc; exact HiL| unfold ab3_addr, ab3_size; cbn; zl; lia].
      - left. zl. clear - BTi ALO INL. lia.
      - exact (A20_kitPA.blk_slice20 AI _ _ _ _ _ m4 (p1, DI - 16, 8208) (DI - 4) (zlength inb + 4) HP4 HiL
                 ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size in *; zl; cbn; lia)).
      - intros a Ha. split.
        + unfold LibRepA.fp_strmA. zl. clear - Ha DSI Epv Hssz INL. hlia.
        + intros (b & blk & Hb & E & R). destruct (DBT b blk E (p1, DI - 16, 8208) HiT) as [X0|X0];
            unfold ab3_addr, ab3_size in *; zl; cbn in X0; lia.
      (* the output: cap bytes of sc_out's payload *)
      - exact JO1.
      - lia.
      - clear - BKo0. lia.
      - clear - BKo0. lia.
      - left. clear - BTo ALO CAPR. lia.
      - destruct (A_ksiteA.blk_factsK AI _ _ _ _ m4 p2 (DO - 16) 16400 DO 16384 HP4 (In_LBa_l _ _ _ _ HoL)
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RDO & _).
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact RDO| lia| lia].
      - unfold amem_rng, HIGHMEM_LO, SHB. clear - BKo BTo AH CAPR. hlia.
      - intros _. split; [unfold amem_rng, HIGHMEM_LO, SHB; clear - BKo BTo AH CAPR; hlia|]. split.
        + exists (p2, DO - 16, 16400). split; [rewrite <- app_assoc; exact HoL| unfold ab3_addr, ab3_size; cbn; lia].
        + exact (A20_kitPA.blk_slice20 AI _ _ _ _ _ m4 (p2, DO - 16, 16400) DO cap HP4 HoL
                   ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia)).
      - intros a Ha. split; [| split; [| split; [| split]]].
        + unfold LibRepA.fp_strmA. clear - Ha DSO Epv Hssz CAPR. hlia.
        + intros (b & blk & Hb & E & R). destruct (DBT b blk E (p2, DO - 16, 16400) HoT) as [X0|X0];
            unfold ab3_addr, ab3_size in X0, R; cbn in X0; lia.
        + zl. clear - Ha DIO INL CAPR. hlia.
        + intros HN (r & Hr & Ra).
          destruct (A20_kitPA.head_ranges_arena20 _ _ _ _ _ _
                      (A20_kitPA.head_rep_lookup20 m4 (d_t d) LA2 HA (is_head ist) TR4 (HIN (HPN HN))) Hr)
            as (b & Hb & B1 & B2 & B3).
          rewrite ELA, A20_kitPA.pay_arena_tail20 in Hb.
          destruct (A20_kitPA.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hb HoT) as [X0|X0];
            destruct b as [[pb Ab] kb]; unfold ab3_addr, ab3_size in X0, B1, B2; cbn [fst snd] in X0, B1, B2; lia.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK. clear - Ha BKo0. lia.
      - intros _. split; [| split].
        + clear - DSO Epv Hssz BKo0. hlia.
        + zl. clear - DIO INL BKo0. hlia.
        + intros (b & blk & _ & E & R). destruct (DBT b blk E (p2, DO - 16, 16400) HoT) as [X0|X0];
            unfold ab3_addr, ab3_size in X0, R; cbn in X0; lia.
      - assert (C : fl = 0 \/ fl = 1 \/ fl = 2 \/ fl = 3 \/ fl = 4) by lia.
        destruct C as [E|[E|[E|[E|E]]]]; rewrite E; cbn; unfold Z_NO_FLUSH, Z_TREES; lia.
      (* the header record the state names *)
      - exact HAT.
      - intros HN. exact (A20_kitPA.hrep_of_head20 _ _ _ _ _
                            (A20_kitPA.head_rep_lookup20 m4 (d_t d) LA2 HA (is_head ist) TR4 (HIN (HPN HN)))).
      - intros HN. exact (FT4 _ z ist INE ltac:(rewrite NTHi; reflexivity) HN).
      - intros HN r Hr.
        destruct (A20_kitPA.head_ranges_arena20 _ _ _ _ _ _
                    (A20_kitPA.head_rep_lookup20 m4 (d_t d) LA2 HA (is_head ist) TR4 (HIN HN)) Hr)
          as (b & Hb & B1 & B2 & B3).
        assert (HbL : In b (ac_lb F ++ LA2 ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hb).
        pose proof (blkA_range AI _ _ _ F LA2 LBL m4 _ HP4 HbL) as (BKb & _ & BTb).
        destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in B1, B2, BKb, BTb. cbn [fst snd] in B1, B2, BKb, BTb.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BKb.
        split; [exists (pb, Ab, kb); split; [rewrite <- app_assoc; exact HbL| unfold ab3_addr, ab3_size; cbn; lia]|].
        split; [unfold amem_rng, HIGHMEM_LO, SHB; clear - BKb BTb B1 B2 B3 AH; lia|].
        split; [clear - BKb B1; lia|].
        split; [left; clear - BTb B2 ALO; lia|].
        exact (A20_kitPA.blk_slice20 AI _ _ _ _ _ m4 (pb, Ab, kb) (fst r) (snd r) HP4 HbL
                 ltac:(unfold ab3_addr; cbn; lia) ltac:(unfold ab3_addr, ab3_size; cbn; lia)).
      - intros HN. exact (A20_kitPA.head_ranges_apart20 m4 (d_t d) LA2 HA (is_head ist) TR4 (HIN HN)).
      - intros HN a (r & Hr & Ra).
        destruct (A20_kitPA.head_ranges_arena20 _ _ _ _ _ _
                    (A20_kitPA.head_rep_lookup20 m4 (d_t d) LA2 HA (is_head ist) TR4 (HIN HN)) Hr)
          as (b & Hb & B1 & B2 & B3).
        rewrite ELA, A20_kitPA.pay_arena_tail20 in Hb.
        split; [| split].
        + intros Fs. apply (SAP4 (N.to_nat slot) a SLT' ltac:(rewrite NTHi; reflexivity) ltac:(rewrite PWSi; exact Fs)).
          exact (A20_kitPA.head_ranges_tfp20 (d_t d) LA2 HA (is_head ist) r a (HIN HN) Hr Ra).
        + intros (b' & blk & Hb' & E & R). destruct (DBA b' blk E b Hb) as [X0|X0];
            destruct b as [[pb Ab] kb]; unfold ab3_addr, ab3_size in X0, B1, B2, R; cbn [fst snd] in X0, B1, B2; lia.
        + intros Hin. destruct (A20_kitPA.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hb HiT) as [X0|X0];
            destruct b as [[pb Ab] kb]; unfold ab3_addr, ab3_size in *; zl; cbn [fst snd] in X0, B1, B2; lia.
      (* the tables *)
      - exact (proj1 (GS_INF m4 GS4)).
      - exact (proj1 (proj2 (GS_INF m4 GS4))).
      - exact (proj2 (proj2 (GS_INF m4 GS4))).
      - exact (GS_CK m4 GS4).
      - exact (proj1 (GS_IT m4 GS4)).
      - exact (proj1 (proj2 (GS_IT m4 GS4))).
      - exact (proj1 (proj2 (proj2 (GS_IT m4 GS4)))).
      - exact (proj2 (proj2 (proj2 (GS_IT m4 GS4)))). }
    (* ==== back from inflate: the post ==== *)
    intros [[[st' zr] hd'] d'] s' RNG' ms' [PO LEAF20]. cbv beta. cbn [fst snd].
    assert (CQW' : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARq st'
                   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarReq.CARw st').
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF20) as (g20 & EZL20).
      cbv beta in EZL20. cbn [fst] in EZL20.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.ihm_carq _ _ _ _ _ _ _ _ _ _ _ _ EZL20 (LibRepA.cars_carq _ CARS0))
             | (* r3 (                 , over the carrier package InflateCarReq         , as        's U_infpush e2):
                  (a) W0 is CARw's THIRD conjunct (CARt is the fourth); (b) ZtKeepQ.ihm_carw takes `CARt s'`, given
                  by InflateTabsCall.inflate_hm_tabs from TABS at the call (InflateCarTabs.carw_tabs), turned back
                  into CARt by InflateCarTabs.cart_tabs *)
               exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.ZtKeepQ.ihm_carw _ _ _ _ _ _ _ _ _ _ _ _ EZL20
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateW0Frame.w0_inflate_car _ _ _ _ _ _ _ _ _ _ _
                           EZL20 eq_refl (LibRepA.cars_car _ CARS0) (proj1 (proj2 (proj2 (LibRepA.cars_carw _ CARS0)))))
                        (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarTabs.cart_tabs _)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateTabsCall.inflate_hm_tabs _ _ _ _ _ _ _ _ _ _ _
                              EZL20 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateCarTabs.carw_tabs _
                                       (LibRepA.cars_carw _ CARS0))))
                        (LibRepA.cars_carw _ CARS0))]. }
    destruct PO as (FPLE' & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m' & nb & NL
                    & EMS & FC' & ED' & AN' & NBF & NBND & LNB & HP' & SO' & AEF' & MI' & RT' & ST' & SZ' & FRR & RCR
                    & PERM' & SR' & CUR' & OUT' & ZCR & ZOR & OUTB & HREP' & CAR' & HID' & SB').
    subst ms'.
    rewrite USP in ST', SZ', FRR.
    (* ==== the slot re-filed (A_refileIPS (P)) ==== *)
    pose proof OUT' as (junk' & OUTc).
    destruct (REFILE_P F RNG RNG' d d' s s' m4 m' c LA2 LBL NL errv HA slot z (zr_strm zr) ist st' hd hd' hn pv sp DO cap
                hpp nb AOK2 MO4 LX4 DI0 SLT NTHd ltac:(rewrite PWS; exact PWSL) COUT4 ltac:(clear - BKo0 BTo AH; lia)
                ltac:(lia) HAT eq_refl
                ltac:(subst sp; unfold ARM_STACK_A in *; lia)
                ltac:(subst sp; lia) FPLE'
                ltac:(intros a Ha AC NX; apply FRR; [exact Ha| rewrite <- app_assoc; exact AC| exact NX])
                ED' AN' ltac:(lia) NBF NBND LNB
                (A20_kitPA.out_cells20 m' DO (zr_output zr) cap junk'
                   ltac:(zl; split; [lia| exact ZOR]) OUTc)
                ltac:(rewrite <- app_assoc in HP'; exact HP') SO' AEF' MI' RT' ST' SR' PERM'
                (conj CAR' CQW') HID' ltac:(intros HN; split; [exact (HREP' HN)| exact SB']))
      as (MO5 & PR5 & DI5 & LX5).
    (* ==== the model: hd_put_sync, hstore ==== *)
    rewrite A_ipushMA.p20A_postM_split.
    apply implMDA_hd_put_syncA. cbv beta.
    unfold ZArmsGen.hstore. apply A_hsiteA.implMDA_modify_bind. cbv beta.
    set (d4 := A_refileIS.refile_iA (A_refileIPS.hput_syncA d' (is_head ist) hd') slot (zr_strm zr) st' hn) in *.
    change (sd_h (A_refileIPS.hput_syncA d' (is_head ist) hd')
              (set_nthN slot (d_h (A_refileIPS.hput_syncA d' (is_head ist) hd'))
                 {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) st'); h_n := hn |})) with d4.
    (* ---- the model frame of the call ---- *)
    assert (PCd : d_pc d <= d_fe d) by (pose proof (mfa_pc _ _ _ MF); pose proof (mfa_fe _ _ _ MF); lia).
    assert (MF1 : mfA 1 d d4).
    { unfold d4. remember (d_alloc_n d') as n' eqn:EN'. rewrite ED'. apply mfA_refile20; [exact PCd|].
      rewrite ED' in EN'. cbn in EN'. lia. }
    assert (AR4 : d_arena d4 = d_arena d).
    { unfold d4. remember (d_alloc_n d') as n' eqn:EN'. rewrite ED'. apply arena_refile20. }
    (* ---- the frame: kept by the call (its frame rule: target_run's frame lies at and above sp) ---- *)
    assert (HRP : is_head ist <> 0 -> ZtRepA.head_repA m4 LA2 HA (is_head ist, hd))
      by (intros HN; exact (A20_kitPA.head_rep_lookup20 m4 (d_t d) LA2 HA (is_head ist) TR4 (HIN HN))).
    assert (FRM' : rw_cells psegs m' sp (aframe_cells (ac_fr F) T X4 (wz hn) sn stw h2 fsv)).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.LibRepAP.rw_cells_keepA; [exact FR4|]. intros x Rx Hx.
      rewrite FSZ4 in Hx. apply FRR; [exact Rx| left; lia|].
      intros [X0|[X0|[X0|[X0|X0]]]].
      - unfold LibRepA.fp_strmA in X0. subst sp. unfold ARM_STACK_A in *. clear - X0 Hx Epv Hssz BTs ALO ALS AL. lia.
      - destruct X0 as (b & blk & _ & E & R). destruct (BLB b blk E) as (_ & _ & X1).
        subst sp. unfold ARM_STACK_A in *. clear - X1 R Hx ALO ALS AL. lia.
      - subst sp. unfold ARM_STACK_A in *. clear - X0 Hx BTo CAPR ALO ALS AL. lia.
      - destruct X0 as (HN & r & Hr & Ra). apply (A20_kitPA.head_ranges_kept20 HA (is_head ist) hd hd' r SB') in Hr.
        destruct (A20_kitPA.head_ranges_arena20 _ _ _ _ _ _ (HRP (HPN HN)) Hr) as (b & Hb & B1 & B2 & B3).
        assert (HbL : In b (ac_lb F ++ LA2 ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hb).
        pose proof (blkA_range AI _ _ _ F LA2 LBL m4 _ HP4 HbL) as (_ & _ & BTb).
        subst sp. unfold ARM_STACK_A in *. clear - BTb B2 Ra Hx ALO ALS AL. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_hookStmt.hook_XA, PAEF_BLOCK in X0.
        subst sp. unfold ARM_STACK_A in *. clear - X0 Hx ALO ALS AL. lia. }
    (* ==== the continuation ==== *)
    eapply (KC st' zr hd' d' s' RNG' m' NL t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR' fc' FPLE' FC' MF1).
    - split; [exact MO5|]. split; [exact FRM'|]. split; [exact FSZ4|]. split; [exact SPL4|].
      split; [eapply A_hsiteA.presFA_transA; [exact PR0|]; eapply A_hsiteA.presFA_transA; [exact PR4| exact PR5]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (mfA_trans K 1 d0 d d4 MF MF1 K0 ltac:(lia))|].
      split; [exact DI5|]. split; [exact PWS|].
      split; [exists HA; rewrite <- PWS; exact LX5|].
      unfold arena_blocks_ofA. rewrite AR4. cbn in EA. rewrite EA. exact ABO2.
    - exact RCR.
    - exact CUR'.
    - exact OUT'.
    - exact ZCR.
    - exact ZOR.
    - exact OUTB.
  Qed.
End P20oC.
