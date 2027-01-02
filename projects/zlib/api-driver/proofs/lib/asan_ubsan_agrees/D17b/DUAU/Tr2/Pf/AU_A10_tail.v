(*                          (                                  ; the             via                    /       ;          's
   package       ): AU_A10 PIECE (b), PHASE D of THE CORE TAIL of arm 10 (def_push) of target_run on the AU image: from the
   CALL to deflate (target_run+0x1df4) over dsl_hset and the def_push dsl_note to back from that note (target_run+0x1e80,
   AU_A10_base.P10_RET_NOTE): Lemma p10cutD : Pf/AU_A10_cutS.p10cutD_stmt RESV AI glob_shzA (         's cut statement ED.2,
   157552e1), given phase R as the LAST Section hypothesis CUTR : Pf/AU_A10_cutRS.p10cutR_stmt RESV AI glob_shzA
   (              's statement,         ). The tail's split (the            ; one lemma per seat, each in the closed form
   `<its sites> -> <the next phase's statement> -> <its statement>`): D (here) -> R (              , p10cutR_of) -> C
   (         , p10cutC_of) -> E (         , p10cutE);          's head and row compose them.
   ROUTE: the tail of          's Pf/AU_A20_proof (f10e163c, arm 20 inf_push: p20cutD / p20cutA), with arm 10's calls
   (         's walk Pf/AU_A10_walkP / S5 / S5c) and sites: DPUSH (sites/au deflate_push_siteA_r2 ed.2) for IPUSH; HSETm
   (sites/au hset_siteA_r2_munch, the sibling with dsl_hset's write set;            's                     ) for the inline
   hstore; K_DEF / ZO_def for K_INF / ZO_inf. The D-state meter: the cut's MF2 (mfA 6), 0 for the three u8 draws and the
   hstore, +1 for the note: mf 7 at back-from-note.
   QED CUT (   , 2.0 s per sentence): p10cutD (cut -> deflate -> dsl_hset -> the s5 walks -> hstore) ends
   `exact (p10cutA ..)`; p10cutA (the note's call -> its post -> p10cutR's premises -> `exact (CUTR ..)`) has the proof state at
   the cut as its statement (         's                  , as AU_A20's p20cutA; the AU layout bounds written back by name).
   SECTION HYPOTHESES (         's order; each lemma takes only those it uses): LR_FRAMEc GS_FRAME LAWS (acct_post_r2 /
   AsanLawsA_r2, as AU_A20 l.571-574); DPUSH; HSETm; note_siteA_r2 HEAPFK (as AU_A20 l.583-601); CUTR.
   LOCAL LEMMAS: from AU_A20_proof (named with their source line), and cur_closeDA, the K_DEF twin of the placed
   Sp/A_ipushLA.cur_closeA (A_refileA.refile_defA and ZdRepLawsA.srep_defA_cur_frame for refile_infGA and
   srep_infA_cur_frame). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateGz ZApiMisc GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import Strings.String.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_notemsgS A_minvA A_ksiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA ZtRepLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP MsgsTopA A_kcurDS A_refileS A_refileA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require stage_siteAo_r2 note_siteA_r2 acct_post_r2 acct_tailK_r2
  report_siteGP_r2 note_counters_siteA_r2 deflate_push_siteA_r2 hset_siteA_r2 hset_siteA_r2_munch.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmBudA StackA ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA A_zallocA AFpZoneA ArmKit25A A_ksiteA A_cstrWA ASpKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFpZone AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A16_proof AU_A15_hn AU_A15_exit AU_A02_proof
  AU_A26_frame AU_A13_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_base AU_A10_cutS AU_A10_walkP AU_A10_walkS5
  AU_A10_walkS5c AU_A10_walkS10 AU_A10_walkS10c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_cutRS.   (* phase R's statement (              ,         ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_okitA RelroCellsA A_refileIG A_wdsiteA A_hclearA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require inflate_push_siteA_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 acct_tailK_r2_proof acct_post_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ASpPres ArmReadA A_hsiteS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
                                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.
Local Notation wz z := (Z_to_bv 64 z).

(* ===================================================================== *)
(** * local lemmas copied from          's                 (        )       *)
(* ===================================================================== *)

(** AU_A20_proof l.229-270: one munch over two window lists, as two munches through an intermediate memory *)
Lemma outside_dec10 : forall (W : list (Z * Z)) (x : Z), {outside W x} + {~ outside W x}.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside].
  - left; exact I.
  - destruct (IH x) as [H|H].
    + destruct (Z_lt_le_dec x lo) as [L|L]; [left; split; [lia| exact H]|].
      destruct (Z_lt_le_dec x hi) as [L2|L2]; [right; intros [X _]; lia| left; split; [lia| exact H]].
    + right; intros [_ X]; exact (H X).
Qed.

Lemma outside_app10 : forall (W1 W2 : list (Z * Z)) x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 x; cbn [outside app].
  - tauto.
  - rewrite IH. tauto.
Qed.

Lemma wview_ext10 : forall segs (m1 m2 : word -> option byte) x, m1 x = m2 x -> wview segs m1 x = wview segs m2 x.
Proof. intros segs m1 m2 x H. unfold wview. rewrite H. reflexivity. Qed.

Lemma munch_split10 : forall segs (W1 W2 : list (Z * Z)) (m m' : word -> option byte),
  munch (W1 ++ W2) m m' -> wmono segs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv segs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv segs m' ->
  exists m1, munch W1 m m1 /\ munch W2 m1 m' /\ munch W2 m' m1 /\ wmono segs m m1 /\ wmono segs m1 m'
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv segs m1.
Proof.
  intros segs W1 W2 m m' MU WM MI MI'.
  exists (fun x => if outside_dec10 W1 (bv_unsigned x) then m x else m' x).
  split; [| split; [| split; [| split; [| split]]]].
  - intros x Hx. cbv beta. destruct (outside_dec10 W1 (bv_unsigned x)) as [_|N]; [reflexivity| contradiction].
  - intros x Hx. cbv beta. destruct (outside_dec10 W1 (bv_unsigned x)) as [O|_]; [| reflexivity].
    exact (MU x (proj2 (outside_app10 W1 W2 _) (conj O Hx))).
  - intros x Hx. cbv beta. destruct (outside_dec10 W1 (bv_unsigned x)) as [O|_]; [| reflexivity].
    symmetry. exact (MU x (proj2 (outside_app10 W1 W2 _) (conj O Hx))).
  - intros x Hx. destruct (outside_dec10 W1 (bv_unsigned x)) as [O|N] eqn:E.
    + rewrite (wview_ext10 segs _ m x) by (cbv beta; rewrite E; reflexivity). exact Hx.
    + rewrite (wview_ext10 segs _ m' x) by (cbv beta; rewrite E; reflexivity). exact (WM x Hx).
  - intros x Hx. destruct (outside_dec10 W1 (bv_unsigned x)) as [O|N] eqn:E.
    + rewrite (wview_ext10 segs _ m x) in Hx by (cbv beta; rewrite E; reflexivity). exact (WM x Hx).
    + rewrite (wview_ext10 segs _ m' x) in Hx by (cbv beta; rewrite E; reflexivity). exact Hx.
  - intros a b H. cbv beta in H. destruct (outside_dec10 W1 (bv_unsigned a)); [exact (MI a b H)| exact (MI' a b H)].
Qed.

(** AU_A20_proof l.329-347: five words as one cell list, split *)
Lemma words5_split10 {rc : runConstT} : forall (m : word -> option byte) A (a b c d e : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a; C8 b; C8 c; C8 d; C8 e] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 8) [C8 b]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 16) [C8 c]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 24) [C8 d]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 32) [C8 e].
Proof.
  intros m A a b c d e H.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A [C8 a] _) H) as [H0 R0].
  change (Z.of_nat (cells_size [C8 a])) with 8 in R0.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 8) [C8 b] _) R0) as [H1 R1].
  change (Z.of_nat (cells_size [C8 b])) with 8 in R1. replace (A + 8 + 8) with (A + 16) in R1 by lia.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 16) [C8 c] _) R1) as [H2 R2].
  change (Z.of_nat (cells_size [C8 c])) with 8 in R2. replace (A + 16 + 8) with (A + 24) in R2 by lia.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 24) [C8 d] _) R2) as [H3 H4].
  change (Z.of_nat (cells_size [C8 d])) with 8 in H4. replace (A + 24 + 8) with (A + 32) in H4 by lia.
  split; [exact H0|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3| exact H4].
Qed.

(** AU_A20_proof l.350-362: one granule of a zero-shadow run *)
Lemma shz0_gran10A : forall (m : word -> option byte) P len k, shz0 psegs m P len -> P mod 8 = 0 -> 0 <= P -> P + len <= 2 ^ 60 ->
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

(** AU_A20_proof l.408-423: a word cell's low byte as a one-byte cell *)
Lemma c8_lo10 : forall (m : word -> option byte) A v, 0 <= v < 2^64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 (wz v)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C1 (Z_to_bv 8 (v mod 256))].
Proof.
  intros m A v Hv H.
  assert (H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A
                 ([C1 (Z_to_bv 8 (bv_unsigned (wz v)))] ++ [CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned (wz v)) 8))])).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| | |].
    - cbn. split; [exact I| split; [reflexivity| exact I]].
    - cbn [app cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    - reflexivity. }
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_app in H2. destruct H2 as [H3 _].
  replace (Z_to_bv 8 (v mod 256)) with (Z_to_bv 8 (bv_unsigned (wz v))); [exact H3|].
  rewrite (MState.unsigned_lit v) by lia. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** AU_A20_proof l.426-434: two words as one cell list *)
Lemma words2_10 : forall (m : word -> option byte) A (a b : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 8) [C8 b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a; C8 b].
Proof.
  intros m A a b H0 H1.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A [C8 a] _)).
  split; [exact H0| exact H1].
Qed.

(* ===================================================================== *)
(** * arm 10's own local lemmas                                          *)
(* ===================================================================== *)

(** the four cursor cells as deflate_push_siteA_r2 reads them (AU_A20_proof's zi_cur20, over that site's zs_curwA) *)
Lemma zd_cur10 : forall (m : word -> option byte) pv a b c e,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m pv [C8 (wz a); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz b)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (pv + 24)
    [C8 (wz c); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz e)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.zs_curwA m pv (wz a) (wz b) (wz c) (wz e).
Proof.
  intros m pv a b c e H1 H2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.zs_curwA.
  rewrite ?Z.add_0_r.
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m pv [C8 (wz a)]
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz b)]) H1) as [X1 X2].
  destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (pv + 24) [C8 (wz c)]
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz e)]) H2) as [X3 X4].
  split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
  replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz c)])) by (cbn; lia). exact X4.
Qed.

(**          's D17b/DU/Tr2/Seg/U_A10_proof l.765-772 (lor256_u64O): hn | DEF_USED stays a word *)
Lemma lor256_u64_10 : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h H.
  assert (E : Z.lor h 256 = Z.land (Z.lor h 256) (Z.ones 64)).
  { rewrite Z.land_lor_distr_l. rewrite (Z.land_ones h 64) by lia. rewrite Z.mod_small by lia.
    change (Z.land 256 (Z.ones 64)) with 256. reflexivity. }
  split; [apply Z.lor_nonneg; lia|]. rewrite E, Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

(**            's Pf/AU_A15_proof l.731-742 (lr_swa_A): occupied slots hold distinct words *)
Lemma lr_swa_10 : forall sd si tr tf (m : mem) (d : DS) ps LA LBL i j,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA sd si tr tf m d ps LA LBL -> (i < 16)%N -> (j < 16)%N -> i <> j ->
  h_kind (nthN i (d_h d) h_empty) <> 0 -> h_kind (nthN j (d_h d) h_empty) <> 0 -> nthN i ps 0 <> nthN j ps 0.
Proof.
  intros sd si tr tf m d ps LA LBL i j [HA LX] Hi Hj Hij Ki Kj.
  pose proof LX as (_ & (_ & SLOTS) & _ & _ & _ & _ & _ & _ & SWA & _).
  rewrite !KitFacts.nthN_nth in *.
  assert (NN : forall k, (k < 16)%nat -> h_kind (nth k (d_h d) h_empty) <> 0 -> h_p (nth k (d_h d) h_empty) <> None).
  { intros k Hk K E. pose proof (SLOTS k Hk) as (KK & _). rewrite KK, E in K. apply K. reflexivity. }
  apply SWA; [lia| lia| intros X; apply Hij; apply N2Nat.inj; exact X| apply NN; [lia| exact Ki]| apply NN; [lia| exact Kj]].
Qed.

(** the slot's z_stream shadow: ZdRepA.dsk_shA's first conjunct (srep_defA_at_hz's last) at p_strm = pv *)
Lemma srep_defA_shz0_10 : forall m L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds -> shz0 psegs m pv 112.
Proof.
  intros m L HA pv z ds (ds' & _ & (S & p & gh & AT) & _).
  destruct AT as (_ & EP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SH).
  destruct SH as (SP & _). rewrite EP in SP. exact SP.
Qed.

(** the first five shadow bytes of a zero-shadowed z_stream (the walk's u8ro .. z5, AU_A10_base.z5) *)
Lemma z5_of_shz0_10 : forall m P, shz0 psegs m P 112 -> P mod 8 = 0 -> 0 <= P -> P + 112 <= 2^60 ->
  u8ro psegs m (Z.shiftr P 3 + SHB) [Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0; Z_to_bv 8 0].
Proof.
  intros m P SZ P8 P0 PT.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs m P 112 P 40 P0
                ltac:(lia) ltac:(lia) ltac:(lia) PT SZ) as S1.
  unfold shz0 in S1.
  assert (N5 : nshz P 40 = 5%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 40 - 1) / 8) with (P / 8 + 4) by (clear - P8 P0; Z.div_mod_to_equations; lia).
    replace (P / 8 + 4 - P / 8 + 1) with 5 by lia. reflexivity. }
  rewrite N5 in S1. unfold shadow_of in S1. exact S1.
Qed.

(**          's U_A10_proof l.1087-1091 (rw_cells_C8_CB10): a word cell as its 8 bytes *)
Lemma rw_cells_C8_CB_10 : forall m A w, rw_cells psegs m A [C8 w] -> rw_cells psegs m A [CB 8 (le8 w)].
Proof.
  intros m A w H. pose proof (rw_cells_merge psegs m A [] [C8 w] [] H) as X.
  cbn [cells_size csize cells_bytes cbytes app Nat.add] in X.
  rewrite app_nil_r in X. exact X.
Qed.

(** AU_A20_proof l.486-489 (arg_i20A): a %d argument in a register *)
Lemma arg_i10A : forall x i, -2^31 <= i < 2^31 -> x = i ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA (wz x)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i i).
Proof. intros x i R ->. split; [exact R|]. rewrite MState.unsigned_lit_wrap. apply AU_A16_proof.mod64_mod32SD. Qed.

(** arm 10's note line: its length and bytes (AU_A20_proof l.445-468's ipush_line_len20 / bytes20, "def_push") *)
Lemma dpush_line_len10 : forall wb flush inn cap rc left,
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength
         (DslBytes.s "def_push wb=" ++ sdecZ wb ++ DslBytes.s " flush=" ++ sdecZ flush ++ DslBytes.s " in=" ++ udecZ inn
          ++ DslBytes.s " cap=" ++ udecZ cap ++ DslBytes.s " rc=" ++ sdecZ rc ++ DslBytes.s " left=" ++ udecZ left
          ++ DslZlib.nl) <= 239.
Proof.
  intros. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (AU_A16_proof.sdecZ_lengthSD wb) as L1. pose proof (AU_A16_proof.sdecZ_lengthSD flush) as L2.
  pose proof (AU_A16_proof.udecZ_lengthSD inn) as L3. pose proof (AU_A16_proof.udecZ_lengthSD cap) as L4.
  pose proof (AU_A16_proof.sdecZ_lengthSD rc) as L5. pose proof (AU_A16_proof.udecZ_lengthSD left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rc). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add String.length]. lia.
Qed.
Lemma dpush_line_bytes10 : forall wb flush inn cap rc left,
  Forall (fun ch => 0 <= ch < 256)
    (DslBytes.s "def_push wb=" ++ sdecZ wb ++ DslBytes.s " flush=" ++ sdecZ flush ++ DslBytes.s " in=" ++ udecZ inn
     ++ DslBytes.s " cap=" ++ udecZ cap ++ DslBytes.s " rc=" ++ sdecZ rc ++ DslBytes.s " left=" ++ udecZ left ++ DslZlib.nl).
Proof.
  intros. unfold DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

(** the slot's hstore as a meter step (AU_A20_proof l.493-509's mfA_refile20A, no grant: the handles only) *)
Lemma mfA_hstore10 : forall (d : DS) hs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA 0 d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d hs).
Proof. intros d hs PC. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.

(** a deflate slot's VM relation reads only the payload word (                     's K_DEF twin) *)
Lemma hpA_defA : forall z ds z' ds' pv, LibRepA.hpA (Some (ZO_def z ds)) pv -> LibRepA.hpA (Some (ZO_def z' ds')) pv.
Proof. intros z ds z' ds' pv H. exact H. Qed.

(** re-filing a K_DEF slot with the entry it holds changes nothing (                           's K_DEF twin) *)
Lemma refile_d_sameA : forall (d : DS) (slot : N) z ds hn, (slot < 16)%N -> length (d_h d) = 16%nat ->
  nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
  A_refileS.refile_dA d slot z ds hn = d.
Proof.
  intros d slot z ds hn SL LEN E. unfold A_refileS.refile_dA. rewrite <- E.
  rewrite set_nthN_set_nth, nthN_nth.
  replace (set_nth (N.to_nat slot) (d_h d) (nth (N.to_nat slot) (d_h d) h_empty)) with (d_h d).
  - destruct d; reflexivity.
  - symmetry. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.set_nth_nth_errorA.
    apply nth_error_nth'. lia.
Qed.

(** an empty range's shadow fact, from the first granule's (AU_A20_proof          l.511-535's shz_nil20, word for word) *)
Lemma shz_nil10 : forall (m : word -> option byte) P, 0 <= P -> shz psegs m P 8 -> shz psegs m P 0.
Proof.
  intros m P P0 (r & SL & U). exists 0. split; [left; reflexivity|].
  unfold shz_bytes in *.
  destruct (Z.eq_dec (P mod 8) 0) as [A|A].
  - assert (N8 : nshz P 8 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 8 - 1) / 8 - P / 8 + 1) with 1 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    assert (N0 : nshz P 0 = 0%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 0 - 1) / 8 - P / 8 + 1) with 0 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    rewrite N8 in U. rewrite N0. cbn [Nat.pred repeat app] in U |- *.
    unfold shz_last_ok in SL. destruct SL as [E| (R1 & R2)]; [subst r; exact U|].
    exfalso. replace ((P + 8 - 1) mod 8) with 7 in R2 by (clear - A P0; Z.div_mod_to_equations; lia). lia.
  - assert (N8 : nshz P 8 = 2%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 8 - 1) / 8 - P / 8 + 1) with 2 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    assert (N0 : nshz P 0 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      replace ((P + 0 - 1) / 8 - P / 8 + 1) with 1 by (clear - A P0; Z.div_mod_to_equations; lia). reflexivity. }
    rewrite N8 in U. rewrite N0. cbn [Nat.pred repeat app] in U |- *.
    change [Z_to_bv 8 0; Z_to_bv 8 r] with ([Z_to_bv 8 0] ++ [Z_to_bv 8 r]) in U.
    unfold u8ro in *. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_app in U. destruct U as [U _]. exact U.
Qed.

Section P10L.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation SD := ZdRepA.srep_defA.
  #[local] Abbreviation SI := ZiRepA.srep_infA.
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  (* the hypotheses of Sp/A_ipushLA's Section P20L, in its order *)
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= RAUXV_CELL /\ RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.

  (** the cursor stores on a K_DEF slot (                       's K_DEF twin): the re-file with the same entry by
      A_refileA.refile_defA, the stream kept by ZdRepLawsA.srep_defA_cur_frame *)
  Lemma cur_closeDA : forall F RNG (d : DS) s m m' c LA LBL errv HA (slot : N) z ds hn pv sp,
    actx_siteA F -> A_minvA.MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m c LA LBL errv -> LIBX m d (pws c) LA LBL HA -> dinv d ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= sp -> sp <= ac_sp F ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (A_minvA.LBa F LA LBL) sp a ->
       ~ LibRepA.cur_ivlA pv a ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    AHEAPa (ac_L F) RNG (psa_m s) (A_minvA.LBa F LA LBL) m' -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d ->
    mem_inv psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> stk psegs m' (ac_lo F) sp ->
    (exists ni ai no ao : word, LibRepA.zs_curwA m' pv ni ai no ao) ->
    A_minvA.MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG d s m' c LA LBL errv /\ presFA AI F (winVA F) m m'
    /\ LIBX m' d (pws c) LA LBL HA.
  Proof.
    intros F RNG d s m m' c LA LBL errv HA slot z ds hn pv sp AOK MO LX DI SLT NTH PWS SPL SPS ZP HP' AEF' MI' RT' ST' CUR'.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (A_minvA.LBa F LA LBL) in HP.
    set (i := N.to_nat slot).
    assert (HI : (i < 16)%nat) by (unfold i; lia).
    assert (NTHi : nth i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (unfold i; rewrite <- nthN_nth; exact NTH).
    assert (PWi : nth i (pws c) 0 = pv) by (unfold i; rewrite <- nthN_nth; exact PWS).
    pose proof LX as ((STA & FR1) & (TR & SLOTS) & LRL & PERM & SAP & LEN4 & HL16 & PL16 & SWA & ZTI & BTA).
    pose proof (SLOTS i HI) as SRi. unfold LibRepA.slot_repA in SRi. rewrite NTHi in SRi.
    cbn [h_kind h_p h_n LibRepA.kind_ofA] in SRi.
    destruct SRi as (_ & HPV & ILA & SR).
    rewrite PWi in SR.
    destruct ILA as (bi & Hbi & Epi & Hni). rewrite PWi in Epi.
    assert (INB : forall b, In b (LA ++ LBL) -> In (to_ablock b) (A_minvA.LBa F LA LBL)).
    { intros b Hb. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Hb. }
    assert (CLB : forall b a, In b (LA ++ LBL) -> ab3_addr b <= a < ab3_addr b + ab3_size b ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (A_minvA.LBa F LA LBL) sp a).
    { intros [[p A] n] a Hb Ha. right; right; left. exists (to_ablock (p, A, n)). split; [exact (INB _ Hb)|].
      unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha. cbn. lia. }
    assert (BB : forall b, In b (LA ++ LBL) ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= ab3_addr b /\ 0 <= ab3_size b
                 /\ ab3_addr b + ab3_size b <= ATOP).
    { intros [[p A] n] Hb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (INB _ Hb))
        as (B0 & Bs & B1).
      cbn in B0, Bs, B1. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    assert (BIA : In bi (LA ++ LBL))
      by (apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hbi).
    pose proof (BB bi BIA) as (BI0 & BIs & BI1).
    assert (LBLI : forall b blk', LibRepA.bmapA (d_blocks d) LBL b = Some blk' -> In blk' LBL)
      by (intros b blk' E; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In; exact E).
    assert (LBI : forall b blk', LibRepA.bmapA (d_blocks d) LBL b = Some blk' -> In blk' (LA ++ LBL))
      by (intros b blk' E; apply in_or_app; right; exact (LBLI _ _ E)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (NDL : List.NoDup (map to_ablock LA ++ map to_ablock LBL)).
    { unfold A_minvA.LBa in ND. apply NoDup_app_remove_r in ND. rewrite !map_app in ND.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_lA _ _ ND). }
    assert (LALBL : forall b1 b2, In b1 LA -> In b2 LBL -> b1 <> b2).
    { intros b1 b2 H1 H2 ->. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.nodup_app_disjA;
        [exact NDL| apply in_map; exact H1| apply in_map; exact H2]. }
    assert (DJ : forall b1 b2, In b1 (LA ++ LBL) -> In b2 (LA ++ LBL) -> b1 <> b2 ->
                 ab3_addr b1 + ab3_size b1 <= ab3_addr b2 \/ ab3_addr b2 + ab3_size b2 <= ab3_addr b1).
    { intros [[p1 A1] n1] [[p2 A2] n2] H1 H2 NE.
      assert (NE' : to_ablock (p1, A1, n1) <> to_ablock (p2, A2, n2))
        by (intros E; apply NE; apply A_refileIG.to_ablock_injA; exact E).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                    (INB _ H1) (INB _ H2) NE') as D.
      unfold ab3_addr, ab3_size. cbn in D |- *. lia. }
    assert (BIL : In bi LA) by (apply A_refileIG.pay_arena_InA; exact Hbi).
    assert (KBS : forall b a', In b (LA ++ LBL) -> ab3_addr b <= a' < ab3_addr b + ab3_size b ->
                  m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))
                  /\ (wview psegs m (Mem.wa (shadow_of a')) <> None -> wview psegs m' (Mem.wa (shadow_of a')) <> None)).
    { intros [[p A] n] a' Hb Ha. unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p A n a' HP
                  (INB _ Hb) HP' (INB _ Hb) Ha) as [E W].
      split; [exact E| intros _; exact W]. }
    (* the stream at m': the cursor frame law (deflate's) *)
    assert (SR' : ZdRepA.srep_defA m' (LibRepA.bmapA (d_blocks d) LBL) HA pv z ds).
    { apply (ZdRepLawsA.srep_defA_cur_frame m m' (LibRepA.bmapA (d_blocks d) LBL) HA pv z ds SR); [| exact CUR'].
      intros a Ha0 Ha.
      destruct Ha as [[Hs NC]|[(b' & blk' & Hb' & E' & Hr')|(a' & HA' & ->)]].
      - apply ZP; [exact Ha0| exact (CLB bi a BIA ltac:(unfold LibRepA.fp_strmA in Hs; lia))| exact NC].
      - apply ZP; [exact Ha0| exact (CLB blk' a (LBI _ _ E') Hr')|].
        intros C. unfold LibRepA.cur_ivlA in C.
        destruct (DJ bi blk' BIA (LBI _ _ E') (LALBL bi blk' BIL (LBLI _ _ E'))) as [D|D]; lia.
      - destruct HA' as [Hs|(b' & blk' & Hb' & E' & Hr')].
        + exact (KBS bi a' BIA ltac:(unfold LibRepA.fp_strmA in Hs; lia)).
        + exact (KBS blk' a' (LBI _ _ E') Hr'). }
    (* the re-file with the same entry (A_refileA.refile_defA) *)
    pose proof (A_refileA.refile_defA SD SI ZtRepA.trepA ZtRepA.tfpA AI ZtRepLawsA.trepA_fp ACI_DSLC LibRepA.hpA glob_shzA
                  LibRepFullA.rep_lawsA_full hpA_defA GS_FRAME ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  ACI_SSP ACI_BUFH ACI_RSEG F RNG d s m m' c LA LBL errv HA slot z z ds ds hn hn pv sp
                  AOK MO LX DI SLT NTH PWS SPL SPS) as RG.
    destruct RG as (MO' & PR' & DI' & LX').
    - intros a Ha0 HC NX. apply ZP; [exact Ha0| exact HC|].
      intros C; apply NX; left; unfold LibRepA.fp_strmA; unfold LibRepA.cur_ivlA in C; lia.
    - exact HP'.
    - exact AEF'.
    - exact MI'.
    - exact RT'.
    - exact ST'.
    - exact SR'.
    - reflexivity.
    - left; reflexivity.
    - intros X; exact X.
    - rewrite (refile_d_sameA d slot z ds hn SLT (vw_h_len _ WF) NTH) in MO', LX'.
      split; [exact MO'|]. split; [exact PR'| exact LX'].
  Qed.
End P10L.

(* ===================================================================== *)
(** * the tail                                                           *)
(* ===================================================================== *)

Section Arm10T.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Hypothesis LR_FRAMEc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.lr_frame_lawA LIBA.
  Hypothesis GS_FRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.gs_frame_lawA AI glob_shzA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** deflate(s, flush): the AU site (         's sites/au deflate_push_siteA_r2 ed.2,         ) *)
  Hypothesis DPUSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.deflate_push_siteA_r2_stmt
                       LIBA HPA AI glob_shzA.
  (** dsl_hset(V, K_DEF, s, s, hn | DEF_USED): the AU site's sibling with dsl_hset's write set (sites/au
      hset_siteA_r2_munch         ;            's                      on                       ) *)
  Hypothesis HSETm : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2_munch.hset_siteA_r2_stmtm LIBA HPA AI glob_shzA.
  (** the def_push note's site and the heap / fake-region law, as AU_A20's (l.583-601) *)
  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Hypothesis HEAPFK : forall L RNG st LB m p A n,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB ->
    A + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L
    \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ <= A.
  (** phase R (              's p10cutR_stmt, Pf/AU_A10_cutRS.v         ), LAST: the row discharges it by p10cutR_of (         
                /                         , the closed form of          's p10cutC_of) *)
  Hypothesis CUTR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_cutRS.p10cutR_stmt RESV AI glob_shzA.

  (**     Qed cut of p10cutD (         's                  ,          's copy, +                   ; AB.KLS and the ATOP bounds
      written back by name): the statement is the proof state at the def_push note's call (printed by a       build, round
      k19), its proof the original tactics *)
  Lemma p10cutA :
    forall (F : actxA),
    forall (RNG : ExecF.footprint),
    forall (d : DS),
    forall (s : PStateA),
    forall (s0 : word),
    forall (m : mem),
    forall (AOK : actx_okA F),
    forall (ES1 : ac_s1 F = ac_sp F),
    forall (S1T : ac_s1 F + 536 <= ABase.al_top (ac_L F)),
    forall (c : vmc),
    forall (ROOM0 : arm_room d),
    forall (PRG : 0 < zlength (d_prog d)),
    forall (ARS : AMalloc_iface.aresv_ok (ac_L F) RESV),
    forall (NOK : d_n_ok d < d_budget d),
    forall (NLE : d_n_liberr d < d_budget d),
    forall (NSK : d_n_skip d < d_budget d),
    forall (NB0 : d_nbits d = 0),
    forall (A32 : ac_sp F mod 32 = 0),
    forall (ALO : ATOP + 4096 <= ac_lo F),
    forall (LOS : ac_lo F + 131072 <= ac_sp F),
    forall (SPAB : ac_sp F + 536 <= ac_ab F),
    forall (AB47 : ac_ab F <= 2 ^ 47),
    forall (FR32 : ac_fr F mod 32 = 0),
    forall (STOP : ac_sp F <= ABase.al_top (ac_L F)),
    forall (cfk : Z),
    forall (INFK : In {| AU_A15_exit.TK.AB.ab_kind := ABase.ABFake cfk; AU_A15_exit.TK.AB.ab_addr := ac_fr F; AU_A15_exit.TK.AB.ab_size := AFake_iface.fk_fsize cfk |} (ac_fk F)),
    forall (VSZ : A_V_OFF + A_V_SIZE <= AFake_iface.fk_fsize cfk),
    forall (SMF3x : FrameOccA.sm_free (ac_L F) (ac_fk F) 3),
    forall (VIM : AddrAU.seg3_hi <= V_A F),
    forall (VAB : V_A F + A_V_SIZE <= ac_ab F),
    forall (SMF0 : FrameOccA.sm_free (ac_L F) (ac_fk F) 0),
    forall (SMF32 : sm_free2A (ac_L F) (ac_fk F) 3),
    forall (AOKs : actx_siteA F),
    forall (LA : list ablk3),
    forall (V : VAT psegs m (V_A F) c),
    forall (IB1 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F),
    forall (IB3 : ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (SCB1 : ASpFrame.A_SCI_BASE + 1192 = AddrAU.d_sc_in),
    forall (SCB2 : ASpFrame.A_SCO_BASE + 1216 = AddrAU.d_sc_out),
    forall (SCB3 : ASpFrame.A_SCD_BASE + 1240 = AddrAU.d_sc_dict),
    forall (SCB4 : ASpFrame.A_SCW_BASE + 1264 = AddrAU.d_sc_win),
    forall (T1 : zt_in_ok (d_t d) = true),
    forall (T2 : zt_out_ok (d_t d) = true),
    forall (T3 : zt_dict_ok (d_t d) = true),
    forall (T4 : zt_win_ok (d_t d) = true),
    forall (LA0 : list ablk3),
    forall (p1 p2 p3 p4 : aptrA),
    forall (A1 A2 A3 A4 : Z),
    forall (ELA : LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]),
    forall (C4 : rw_cells psegs m AddrAU.d_sc_win [C8 (wz (A4 + 16))]),
    forall (BK1 : AddrAU.seg3_hi <= A1 /\ A1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A1 /\ A1 + 8208 <= ATOP),
    forall (BT1 : A1 + 8208 <= ATOP),
    forall (BK2 : AddrAU.seg3_hi <= A2 /\ A2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= A2 /\ A2 + 16400 <= ATOP),
    forall (BT2 : A2 + 16400 <= ATOP),
    forall (BK1' : AddrAU.seg3_hi <= A1),
    forall (BK2' : AddrAU.seg3_hi <= A2),
    forall (m1 : mem),
    forall (WM1 : wmono psegs m m1),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : DS),
    forall (st2 : PStateA),
    forall (RNG2 : ExecF.footprint),
    forall (m2 : mem),
    forall (c2 : vmc),
    forall (pv : Z),
    forall (MF2 : A_ksiteS.mfA 6 d d2),
    forall (HSK : ac_sp F + 504 <> 0 -> m2 (wa (shadow_of (ac_sp F + 504))) = m1 (wa (shadow_of (ac_sp F + 504))) /\ (wview psegs m1 (wa (shadow_of (ac_sp F + 504))) <> None -> wview psegs m2 (wa (shadow_of (ac_sp F + 504))) <> None)),
    forall (PVP : 0 < pv < 2 ^ 64),
    forall (SLT : (slot < 16)%N),
    forall (HNR : 0 <= hnv < 2 ^ 64),
    forall (NTH2 : nthN slot (d_h d2) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS2 : nthN slot (pws c2) 0 = pv),
    forall (TOP : ac_s1 F + 536 <= 2 ^ 47),
    forall (w2 : word),
    forall (HW2 : w2 = wz hnv),
    forall (FPK2 : AFpZone.fpk (ac_L F) RNG RNG2),
    forall (LA2 LBL2 : list ablk3),
    forall (HP2 : AMalloc_iface.AHEAP AI (ac_L F) RNG2 (psa_m st2) (map to_ablock (ac_lb F ++ LA2 ++ LBL2) ++ ac_fk F) m2),
    forall (IB12 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F),
    forall (IB32 : ac_pay F + zlength (d_prog d2) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (T12 : zt_in_ok (d_t d2) = true),
    forall (T22 : zt_out_ok (d_t d2) = true),
    forall (T32 : zt_dict_ok (d_t d2) = true),
    forall (T42 : zt_win_ok (d_t d2) = true),
    forall (LA02 : list ablk3),
    forall (r1 r2 r3 r4 : aptrA),
    forall (B1 B2 B3 B4 : Z),
    forall (ELA2 : LA2 = LA02 ++ [(r4, B4, 32784); (r3, B3, 32784); (r2, B2, 16400); (r1, B1, 8208)]),
    forall (IN2L2 : In (r2, B2, 16400) (ac_lb F ++ LA2 ++ LBL2)),
    forall (BK12 : AddrAU.seg3_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (BT12 : B1 + 8208 <= ATOP),
    forall (BK22 : AddrAU.seg3_hi <= B2 /\ B2 + 16400 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B2 /\ B2 + 16400 <= ATOP),
    forall (BT22 : B2 + 16400 <= ATOP),
    forall (BK12' : AddrAU.seg3_hi <= B1),
    forall (BK22' : AddrAU.seg3_hi <= B2),
    forall (m3 : mem),
    forall (WM3 : wmono psegs m2 m3),
    forall (H360 : rw_cells psegs m3 (ac_sp F + 360) [C8 (wz (Z.of_N 10))]),
    forall (inb : list Z),
    forall (d3 : DS),
    forall (RNG3 : ExecF.footprint),
    forall (FR3 : bvmap 5 word),
    forall (m4 : mem),
    forall (c3 : vmc),
    forall (EH3 : mv_h c3 = mv_h c2),
    forall (EA3 : mv_arena c3 = mv_arena c2),
    forall (MF23 : A_ksiteS.mfA 0 d2 d3),
    forall (ILEN : zlength inb <= Z.of_N (stage_siteAo_r2.scr_capA 0)),
    forall (PR23 : presFA AI F (winVA F) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (FPK23 : AFpZone.fpk (ac_L F) RNG2 RNG3),
    forall (FP3 : fpA F RNG3),
    forall (KP3 : d_prog d3 = d_prog d2),
    forall (PRG3 : 0 < zlength (d_prog d3)),
    forall (m5 : mem),
    forall (PR45 : presFA AI F (winVA F) m4 m5),
    forall (WM5 : wmono psegs m4 m5),
    forall (PRG5 : 0 < zlength (d_prog (A_hsiteS.u8DA d3).2)),
    forall (m6 : mem),
    forall (PR56 : presFA AI F (winVA F) m5 m6),
    forall (WM6 : wmono psegs m5 m6),
    forall (PRG6 : 0 < zlength (d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2)),
    forall (m7 : mem),
    let c7 : vmc := set_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3)))) (U_u8.u8_pc (set_pc (set_pc c3 (U_u8.u8_pc c3)) (U_u8.u8_pc (set_pc c3 (U_u8.u8_pc c3))))) in
    let dC : DS := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).2 in
    forall (PR67 : presFA AI F (winVA F) m6 m7),
    forall (WM7 : wmono psegs m6 m7),
    forall (MI7 : mem_inv psegs m7),
    forall (KHA : d_h (A_hsiteS.u8DA d3).2 = d_h d3),
    forall (KTA : d_t (A_hsiteS.u8DA d3).2 = d_t d3),
    forall (KNA : d_alloc_n (A_hsiteS.u8DA d3).2 = d_alloc_n d3),
    forall (KPA : d_prog (A_hsiteS.u8DA d3).2 = d_prog d3),
    forall (KBA : d_blocks (A_hsiteS.u8DA d3).2 = d_blocks d3),
    forall (KHB : d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_h (A_hsiteS.u8DA d3).2),
    forall (KTB : d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_t (A_hsiteS.u8DA d3).2),
    forall (KNB : d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_alloc_n (A_hsiteS.u8DA d3).2),
    forall (KPB : d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_prog (A_hsiteS.u8DA d3).2),
    forall (KBB : d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2 = d_blocks (A_hsiteS.u8DA d3).2),
    forall (KHC : d_h dC = d_h (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KTC : d_t dC = d_t (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KNC : d_alloc_n dC = d_alloc_n (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KPC : d_prog dC = d_prog (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (KBC : d_blocks dC = d_blocks (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2),
    forall (LOR : 0 <= (A_hsiteS.u8DA d3).1 < 256),
    forall (HIR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1 < 256),
    forall (BBR : 0 <= (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 < 256),
    forall (VT : V_A F + A_V_SIZE <= ATOP),
    forall (NWs : forall a : Z, ac_s1 F <= a < ac_s1 F + 536 -> ~ winVA F a),
    forall (NWf : forall a : Z, ac_fr F + 32 <= a < ac_fr F + 480 -> ~ winVA F a),
    forall (PSL7 : pslotsA F m7),
    forall (PSC7 : pscratchA F m7),
    forall (PRA7 : presFA AI F (winArmA F) m m7),
    forall (WM47 : wmono psegs m4 m7),
    forall (DVB : B1 + 8208 <= ac_fr F \/ ac_fr F + AFake_iface.fk_fsize cfk <= B1),
    forall (LA7 LBL7 : list ablk3),
    forall (IB17 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB27 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB37 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (LEN47 : (4 <= length LA7)%nat),
    forall (HL167 : length (d_h dC) = 16%nat),
    forall (PL167 : length (pws c7) = 16%nat),
    forall (KH3 : d_h d3 = d_h d2),
    forall (KT3 : d_t d3 = d_t d2),
    forall (KB3 : d_blocks d3 = d_blocks d2),
    forall (KN3 : d_alloc_n d3 = d_alloc_n d2),
    forall (NTHC : nthN slot (d_h dC) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWS3 : nthN slot (pws c3) 0 = pv),
    forall (PWS7 : nthN slot (pws c7) 0 = pv),
    forall (SLTi : (N.to_nat slot < 16)%nat),
    forall (NTHi : nth (N.to_nat slot) (d_h dC) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (PWi : nth (N.to_nat slot) (pws c7) 0 = pv),
    forall (Asb ksb : Z),
    forall (LA07 : list ablk3),
    forall (r17 r27 r37 r47 : aptrA),
    forall (B27 B37 B47 : Z),
    forall (Epi : pv = Asb + 16),
    forall (Hni : 16 + 112 <= ksb),
    forall (PVP7 : 0 < pv),
    forall (PV87 : pv mod 8 = 0),
    forall (PVT7 : pv + 2 ^ 8 <= 2 ^ 64),
    forall (BKs : AddrAU.seg3_hi <= Asb /\ Asb + ksb <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= Asb /\ Asb + ksb <= ATOP),
    forall (B1s : 1 <= ksb),
    forall (BTs : Asb + ksb <= ATOP),
    forall (AR : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN) <= ATOP <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX)),
    forall (IL : Z.of_nat (length inb) <= 8192),
    let FLV : Z := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7 in
    forall (FLR : 0 <= FLV < 7),
    forall (kf : Z),
    forall (KF : kf = 0 \/ 1 <= kf <= 7 /\ (AU_A10_base.P10_FLUSHES + 4 * FLV) mod 8 + 3 < kf),
    forall (mZ : mem),
    forall (WMz : wmono psegs m7 mZ),
    forall (MIz : mem_inv psegs mZ),
    let CAPV : Z := ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385 in
    forall (SPK' : rw_cells psegs mZ (ac_sp F + 136) [C8 (wz ((Z.shiftr pv 3) + SHB)); C8 (wz (pv + 24)); C8 (wz (pv + 8)); C8 (wz ((Z.shiftr (pv + 32) 3) + SHB)); C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (S232' : rw_cells psegs mZ (ac_sp F + 232) [C8 (wz (pv + 32))]),
    forall (m8 : mem),
    forall (MU8Z : munch [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m8 mZ),
    forall (WM78 : wmono psegs m7 m8),
    forall (WM8Z : wmono psegs m8 mZ),
    forall (MI8 : mem_inv psegs m8),
    forall (HP8 : AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m st2) (A_minvA.LBa F LA7 LBL7) m8),
    forall (PR78 : presFA AI F (winVA F) m7 m8),
    forall (BT17 : B1 + 8208 <= ATOP),
    forall (BK17 : AddrAU.seg3_hi <= B1 /\ B1 + 8208 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS) \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= B1 /\ B1 + 8208 <= ATOP),
    forall (ELA7 : LA7 = LA07 ++ [(r47, B47, 32784); (r37, B37, 32784); (r27, B27, 16400); (r17, B1, 8208)]),
    forall (DSI : Asb + ksb <= B1 \/ B1 + 8208 <= Asb),
    forall (CAPR : 0 <= CAPV <= 16384),
    forall (FLB : 0 <= FLV <= 6),
    forall (OPR : 0 <= B2 + 16 < 2 ^ 64),
    forall (IPR : 0 <= B1 + 16 < 2 ^ 64),
    forall (ILZ : zlength inb <= 8192),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (EDG : DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t dC)) (ds_gzhead ds)) ds {| zc_input := inb; zc_avail_out := CAPV; zc_strm := z |} FLV = (ds', zr)),
    forall (t5' t6' : word),
    forall (fc5 : bv 32),
    forall (m9 : mem),
    forall (FRM5 : frm0 fc5),
    forall (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31),
    forall (CNS : 0 <= zr_consumed zr <= zlength inb),
    forall (OLN : 0 <= zlength (zr_output zr) <= CAPV),
    forall (OBY : Forall (fun b : Z => 0 <= b < 256) (zr_output zr)),
    let e' : handle zobj := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |} in
    let d9 : DS := sd_h dC (set_nthN slot (d_h dC) e') in
    forall (DI9 : dinv d9),
    forall (OUT9 : bytes_at psegs m9 (B2 + 16) (to_bytes (zr_output zr))),
    forall (SO9 : rw_cells psegs m9 AddrAU.d_sc_out [C8 (wz (B2 + 16))]),
    forall (PRZ9 : presFA AI F (winVA F) mZ m9),
    forall (IB19 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB29 : ac_cfg F + zlength (d_cfg dC) <= ac_pay F),
    forall (IB39 : ac_pay F + zlength (d_prog dC) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (MI9 : mem_inv psegs m9),
    forall (CLs : forall A k : Z, ac_sp F <= A -> A + k <= ac_sp F + 536 -> forall a : Z, A <= a < A + k -> aclientA AI F (winVA F) a),
    forall (g5 g6 g7 g28 g29 : word),
    forall (m10 : mem),
    let c10 : vmc := set_h c7 (set_nth (N.to_nat slot) (mv_h c7) (h_kind e', pv, h_n e')) in
    forall (MC10 : MemInvAc LIBA HPA AI glob_shzA F RNG3 d9 st2 m10 c10),
    forall (PWS10 : pws c10 = pws c7),
    forall (PR910 : presFA AI F (winVA F) m9 m10),
    forall (MU910 : munch [(V_A F + 192, V_A F + 576); (ac_sp F - 16, ac_sp F)] m9 m10),
    forall (WM910 : wmono psegs m9 m10),
    forall (IB110 : ab3_addr (ac_buf F) <= ac_cfg F),
    forall (IB210 : ac_cfg F + zlength (d_cfg d9) <= ac_pay F),
    forall (IB310 : ac_pay F + zlength (d_prog d9) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)),
    forall (MI10 : mem_inv psegs m10),
    forall (NTH10 : nth (N.to_nat slot) (d_h d9) h_empty = e'),
    forall (Asb10 ksb10 : Z),
    forall (Epi10 : pv = Asb10 + 16),
    forall (Hni10 : 16 + 112 <= ksb10),
    forall (W160 : rw_cells psegs mZ (ac_sp F + 136 + 24) [C8 (wz ((Z.shiftr (pv + 32) 3) + SHB))]),
    forall (W168 : rw_cells psegs mZ (ac_sp F + 136 + 32) [C8 (wz ((Z.shiftr (pv + 8) 3) + SHB))]),
    forall (SB0 : 0 <= ac_sp F),
    forall (SBB : ac_sp F + 536 <= 2 ^ 64),
    forall (PB : pv + 112 <= 2 ^ 64),
    forall (SH0 : 0 <= (Z.shiftr pv 3) + SHB),
    forall (SHT : (Z.shiftr pv 3) + SHB + 5 <= 2 ^ 64),
    forall (AOR : 0 <= CAPV - zlength (zr_output zr) < 2 ^ 31),
    ImplA.implMDA RNG3 ((znote psa_so set_so_psa (DslBytes.s "def_push wb=" ++ sdecZ (WB_OF hnv) ++ DslBytes.s " flush=" ++ sdecZ FLV ++ DslBytes.s " in=" ++ udecZ (zlength inb) ++ DslBytes.s " cap=" ++ udecZ CAPV ++ DslBytes.s " rc=" ++ sdecZ (zr_rc zr) ++ DslBytes.s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl);;; zreport psa_so set_so_psa (DslBytes.s "def_push") (zr_rc zr) (zr_output zr);;; ZArmsGen.note_counters psa_so set_so_psa (zr_strm zr);;; ZArmsGen.note_msg psa_so set_so_psa (zr_strm zr);;; ZArmsD.keepD (amallocD RESV) afreeD K_ZBUF (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d9) st2 (fun (r : Z * DS) (s' : PStateA) (RNG' : ExecF.footprint) (ms'0 : machine_state) => ImplA.implMDA RNG' (accountD (Z.of_N 10) r.1 r.2) s' (fun (r0 : unit * DS) (s'0 : PStateA) (RNG'0 : ExecF.footprint) (ms'1 : machine_state) => AFpZone.fpk (ac_L F) RNG RNG'0 /\ arm_postA LIBA HPA AI glob_shzA F 10 d m (wz (ac_gp F)) (wz RATP_A) s0 r0 s'0 RNG'0 ms'1) ms'0) (MS (mkR (wz AU_A10_base.P10_RET_NOTE) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) g5 g6 g7 s0 (wz (ac_sp F)) (wz (V_A F)) (wz AU_A10_base.P10_FMT_PUSH) (wz (hnv mod 256 - 64)) (wz FLV) (wz (zlength inb)) (wz CAPV) (wz (zr_rc zr)) (wz (zlength inb - zr_consumed zr)) (wz pv) (wz CAPV) (wz (CAPV - (CAPV - zlength (zr_output zr)))) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (zlength inb)) (wz (shadow_of (ac_fr F))) (wz (zr_rc zr)) (wz FLV) (wz (V_A F)) (wz (V_A F + 576)) g28 g29 t5' t6') FR3 (wz AddrAU.f_dsl_note) fc5 None m10 (seg_rom psegs)).
  Proof.
    intros F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 FR3 m4 c3 EH3 EA3 MF23 ILEN PR23 WM4 FPK23 FP3 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 c7 dC PR67 WM7 MI7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLV FLR kf KF mZ WMz MIz CAPV SPK' S232' m8 MU8Z WM78 WM8Z MI8 HP8 PR78 BT17 BK17 ELA7 DSI CAPR FLB OPR IPR ILZ ds' zr EDG t5' t6' fc5 m9 FRM5 RCR CNS OLN OBY e' d9 DI9 OUT9 SO9 PRZ9 IB19 IB29 IB39 MI9 CLs g5 g6 g7 g28 g29 m10 c10 MC10 PWS10 PR910 MU910 WM910 IB110 IB210 IB310 MI10 NTH10 Asb10 ksb10 Epi10 Hni10 W160 W168 SB0 SBB PB SH0 SHT AOR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (* ---- the D-state meter d -> d9 (ArmKit25A.mf; want_def ed.3 gives mfA 6, the cut's MF2) ---- *)
    assert (MF02 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 6 d d3).
    { replace 6 with (6 + 0) by reflexivity.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
        [exact (AU_A16_proof.mf_of_mfA _ _ _ MF2)| exact (AU_A16_proof.mf_of_mfA _ _ _ MF23)| clear; lia| clear; lia]. }
    assert (PC3 : d_pc d3 <= d_fe d3) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF02).
    assert (MF3C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 d3 dC).
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_mf; [| exact PC3].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_trans;
        [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep|].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.prstep_trans;
        [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep
        | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.u8D_prstep]. }
    assert (PCC : d_pc dC <= d_fe dC) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF3C).
    assert (MFC9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 0 dC d9)
      by exact (AU_A16_proof.mf_of_mfA _ _ _ (mfA_hstore10 dC _ PCC)).
    assert (MF09 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 6 d d9).
    { replace 6 with ((6 + 0) + 0) by reflexivity.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans;
        [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF02| exact MF3C| clear; lia| clear; lia]
        | exact MFC9| clear; lia| clear; lia]. }
    assert (PC9 : d_pc d9 <= d_fe d9) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF09).
    assert (OB9 : d_out_bytes d9 + 239 < 2^63).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF09) as X.
      pose proof ROOM0 as (_ & _ & RM3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. clear - X RM3. lia. }
    (* ==== dsl_note(V, "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n", ..) (the AU note site, AU_A20 l.3149-3210) ==== *)
    assert (WBR : -2^31 <= DslZlib.WB_OF hnv < 2^31).
    { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hnv (2^8) ltac:(apply Z.ltb_lt; reflexivity)) as Hm8. clear - Hm8. lia. }
    assert (EWB : hnv mod 256 - 64 = DslZlib.WB_OF hnv).
    { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
    match goal with |- context [znote _ _ (DslBytes.s _ ++ sdecZ ?w ++ DslBytes.s _ ++ sdecZ ?f ++ DslBytes.s _ ++ udecZ ?i
                                          ++ DslBytes.s _ ++ udecZ ?cp ++ DslBytes.s _ ++ sdecZ ?r ++ DslBytes.s _ ++ udecZ ?lf ++ _)] =>
      pose (ARGS := [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i w;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i f;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu i;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu cp;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i r;
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_lu lf]) end.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (note_siteA_r2 F RNG3 d9 st2 m10 c10 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_push_wb _
                ARGS AU_A10_base.P10_FMT_PUSH (ac_sp F) []).
      - exact AOKs.
      - exact FP3.
      - exact MC10.
      - first [exact SMF0 | exact SMF3x | exact SMF32].
      - first [exact SMF3x | exact SMF0 | exact SMF32].
      - clear - LOS. unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A in *. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. clear. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [u64s map app]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil.
        clear - SPAB AB47 LOS ALO AR. unfold ARM_STACK_A in *. lia.
      - vm_compute. reflexivity.
      - unfold ARGS. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app].
        split; [apply arg_i10A; [exact WBR| exact EWB]|].
        split; [apply arg_i10A; [clear - FLR; lia| reflexivity]|].
        split; [split; [clear - ILZ; unfold ZIface.zlength, Prelim.zlength in *; lia
                       | apply MState.unsigned_lit; clear - ILZ; unfold ZIface.zlength, Prelim.zlength in *; lia]|].
        split; [split; [clear - CAPR; lia| apply MState.unsigned_lit; clear - CAPR; lia]|].
        split; [apply arg_i10A; [exact RCR| reflexivity]|].
        split; [split; [clear - ILZ CNS; unfold ZIface.zlength, Prelim.zlength in *; lia
                       | apply MState.unsigned_lit; clear - ILZ CNS; unfold ZIface.zlength, Prelim.zlength in *; lia]| exact I].
      - unfold ARGS, DslZlib.nl. apply A10_zlines.zline_def_push.
        + exact WBR.
        + clear - FLR. lia.
        + clear - ILZ. unfold ZIface.zlength, Prelim.zlength in *. lia.
        + clear - CAPR. lia.
        + exact RCR.
        + clear - ILZ CNS. unfold ZIface.zlength, Prelim.zlength in *. lia.
      - vm_compute. reflexivity.
      - apply dpush_line_len10.
      - apply dpush_line_bytes10.
      - exact OB9.
      - exact FRM5. }
    cbv beta. intros [[] d11] st11 RNG11 ms11 (FPLE11 & PO11).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO11.
    destruct PO11 as (nq0 & nq1 & nq2 & nq3 & nq4 & nq5 & nq6 & nq7 & nq8 & nq9 & nq10 & nq11 & nq12 & nq13 & nq14 & FR11 & fc11 & m11
                      & -> & FRM11 & Ed11 & MC11 & PR1011 & MU11 & WM11 & KP11).
    cbn [snd] in Ed11. subst d11. cbn [fst snd].
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_NOTE) by (unfold AU_A10_base.P10_RET_NOTE; first [lia | reflexivity]).
    (* ---- the meter after the note: mf 7 (6 + the def_push note; AU_A20 l.3340-3351's MF010 / OB10, arm 20 has 3 + 1) ---- *)
    match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d9] =>
      set (d11 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d9) in * end.
    assert (MF011 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf 7 d d11).
    { replace 7 with (6 + 1) by reflexivity.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_trans; [exact MF09| | clear; lia| clear; lia].
      subst d11. match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d9] =>
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d9)
          with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l d9) end.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_mf;
        [first [exact (proj2 (dpush_line_len10 _ _ _ _ _ _)) | apply dpush_line_len10]| exact PC9]. }
    assert (PC11 : d_pc d11 <= d_fe d11) by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_pcfe _ _ _ MF011).
    assert (OB11 : d_out_bytes d11 + 239 < 2^63).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.mf_out_bytes _ _ _ MF011) as X.
      pose proof ROOM0 as (_ & _ & RM3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in RM3. clear - X RM3. lia. }
    (* ---- dinv after the note (DPUSH's post gives DI9 : dinv d9; AU_A20 l.2012-2018's DIN step; p10cutC ed.2's DI13 chain) ---- *)
    assert (DI11 : dinv d11).
    { subst d11. match goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true ?l d9] =>
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true l d9)
          with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d true l d9) end.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKit25A.vnote_d_dinv;
        [first [exact (proj2 (dpush_line_len10 _ _ _ _ _ _)) | apply dpush_line_len10]| exact OB9| exact DI9]. }
    (* ==== p10cutR's note-post facts (AU_A20 f10e163c l.3211-3338 carried to arm 10: m9 -HSETm-> m10 -note-> m11) ==== *)
    (* ---- the frame facts m9 -> m11, composed over HSETm and the note ---- *)
    assert (PR911 : presFA AI F (winVA F) m9 m11)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans; [exact PR910| exact PR1011]).
    assert (WM911 : wmono psegs m9 m11) by (intros x Hx; apply WM11; apply WM910; exact Hx).
    (* ---- pslotsA, pscratchA, presFA over winArmA: m7 -> m8 -> mZ -> m9 -> m11 (AU_A20 l.3212-3260) ---- *)
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m7 m8 ES1 TOP NWs PR78 PSL7) as PSL8.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m7 m8 AOK ES1 TOP NWs NWf PR78 PSC7) as PSC8.
    assert (W2z : Forall (AU_A26_frame.win26 F) [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)]).
    { constructor; [unfold AU_A26_frame.win26; cbn [fst snd]; right; left; clear - ES1; lia|].
      constructor; [unfold AU_A26_frame.win26; cbn [fst snd]; right; right; left; clear - ES1; lia| constructor]. }
    pose proof (AU_A26_frame.pslotsA_munch26 F _ m8 mZ ES1 MU8Z WM8Z W2z PSL8) as PSLZ.
    pose proof PSC8 as ((j18 & SC18) & _ & (j38 & SC38) & _).
    unfold ASpFrame.A_SCR1 in SC18. rewrite ES1 in SC18.
    destruct (AU_A26_frame.cb64_words26 m8 _ _ SC18) as (u112 & u120 & u128 & u136 & u144 & u152 & u160 & u168
              & R112 & R120 & R128 & _ & _ & _ & _ & _).
    assert (OWS : forall A k, ac_sp F + 112 <= A -> A + k <= ac_sp F + 136 ->
                  forall x, A <= x < A + k -> outside [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] x).
    { intros A k H1 H2 x Hx. cbn [outside]. clear - H1 H2 Hx. split; [lia| split; [lia| exact I]]. }
    assert (Z112 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 112) [C8 u112]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ R112 MU8Z).
      intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply (OWS (ac_sp F + 112) 8); clear - Hx; lia. }
    assert (Z120 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 112 + 8) [C8 u120]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ R120 MU8Z).
      intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply (OWS (ac_sp F + 112 + 8) 8); clear - Hx; lia. }
    assert (Z128 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 112 + 16) [C8 u128]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ R128 MU8Z).
      intros x Hx; cbn [cells_size csize Nat.add] in Hx; apply (OWS (ac_sp F + 112 + 16) 8); clear - Hx; lia. }
    destruct (words5_split10 mZ _ _ _ _ _ _ SPK') as (Z136 & Z144 & Z152 & _ & _).
    destruct (AU_A26_frame.words_cb64_26 mZ (ac_sp F + 112) u112 u120 u128 _ _ _ _ _ Z112 Z120 Z128
                ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact Z136| ring])
                ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact Z144| ring])
                ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact Z152| ring])
                ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact W160| ring])
                ltac:(eapply AU_A02_proof.rw_cells_eqaddrA; [exact W168| ring])) as (j1z & SC1Z).
    destruct (AU_A26_frame.c8_cb8_26 mZ _ _ S232') as (j2z & SC2Z).
    assert (SC3Z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_s1 F + ASpFrame.A_SCR3) [CB 8 j38]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m8 mZ _ _ SC38 MU8Z).
      intros x Hx. unfold ASpFrame.A_SCR3 in Hx. rewrite ES1 in Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
      clear - Hx. split; [lia| split; [lia| exact I]]. }
    pose proof (AU_A26_frame.pscratchA_munch26 F _ m8 mZ j1z j2z j38 AOK ES1 TOP MU8Z WM8Z W2z
                  ltac:(unfold ASpFrame.A_SCR1; rewrite ES1; exact SC1Z) ltac:(unfold ASpFrame.A_SCR2; rewrite ES1; exact SC2Z)
                  SC3Z PSC8) as PSCZ.
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) mZ m9 ES1 TOP NWs PRZ9 PSLZ) as PSL9.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) mZ m9 AOK ES1 TOP NWs NWf PRZ9 PSCZ) as PSC9.
    pose proof (AU_A21_libF.pslotsA_presFA AI F (winVA F) m9 m11 ES1 TOP NWs PR911 PSL9) as PSL11.
    pose proof (AU_A21_libF.pscratchA_presFA AI F (winVA F) m9 m11 AOK ES1 TOP NWs NWf PR911 PSC9) as PSC11.
    assert (PRA11 : presFA AI F (winArmA F) m m11).
    { pose proof (fun m' m'' P => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_weaken AI F _ _ m' m'' P
                                    (AU_A21_libF.winVA_arm F)) as WK.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans; [| exact (WK _ _ PR911)].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans; [| exact (WK _ _ PRZ9)].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans;
        [| exact (AU_A26_frame.presFA_munch26 AI F _ m8 mZ RNG3 (psa_m st2) (ac_lb F ++ LA7 ++ LBL7) AOK ES1 HP8
                    (incl_appl _ (incl_refl _)) MU8Z WM8Z W2z)].
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_trans; [exact PRA7| exact (WK _ _ PR78)]. }
    (* ---- the invariant at m11 (the note's post) ---- *)
    match type of MC11 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c11 := cc) in * end.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG11 d11 st11 m11 c11)
                MC11) as (LA11 & LBL11 & errv11 & MO11).
    pose proof MO11 as (V11 & REL11 & WF11 & CH11 & SCR11 & HP11 & LR11 & AEF11 & SOx11 & PAY11 & CFG11 & IB111 & IB211 & IB311 & ERR11
                        & SPC11 & MI11 & STK11 & AUX11 & RT11 & SZS11 & SW11 & SZV11 & GS11 & VH11 & PEN11).
    assert (FP11 : fpA F RNG11)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AFpZoneA.fpA_fpk_minvc AI LIBA HPA glob_shzA F RNG3 RNG11 RNG11 _ st11 m11 _
                  AOKs MC11 FPLE11 FP3).
    pose proof FP11 as (FSTK11 & FSTKS11 & FIMG11 & FIMGS11 & FFK11 & FV11' & FVS11 & FFR11 & FFRS11).
    (* ---- sc_out's block (B2): apart from the fake region, V's frame and the stack; HSETm and the note keep its bytes and cell ---- *)
    assert (IN2B : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap r2) B2 16400)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA2 LBL2))
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L2).
    pose proof (HEAPFK _ _ _ _ _ _ _ _ HP2 IN2B) as HFK2.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP2)
      as (_ & _ & _ & _ & _ & _ & FKL1 & FKL2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2 IN2B
                  (in_or_app _ _ _ (or_intror INFK)) ltac:(intros E; discriminate E)) as DVB2.
    cbn in DVB2.
    assert (OWN : forall A k, B2 <= A -> A + k <= B2 + 16400 ->
                  forall x, A <= x < A + k -> outside (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA F (ac_sp F)) x).
    { intros A k H1 H2 x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA. cbn [outside].
      clear - H1 H2 Hx HFK2 FKL1 FKL2 DVB2 VSZ BT22 BK22 BK22' ALO LOS AR SPAB AB47.
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    (* HSETm's write set (hset_siteA_r2_munch l.74) misses the block too *)
    assert (OWH : forall A k, B2 <= A -> A + k <= B2 + 16400 ->
                  forall x, A <= x < A + k -> outside [(V_A F + 192, V_A F + 576); (ac_sp F - 16, ac_sp F)] x).
    { intros A k H1 H2 x Hx. cbn [outside].
      clear - H1 H2 Hx HFK2 FKL1 FKL2 DVB2 VSZ BT22 BK22 BK22' ALO LOS AR SPAB AB47.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
      repeat split; try exact I; lia. }
    (* ---- the output bytes and sc_out's cell at m11 (DPUSH's post OUT9 / SO9 at m9, through MU910 then MU11) ---- *)
    assert (LOUT : Z.of_nat (length (to_bytes (zr_output zr))) = zlength (zr_output zr))
      by (unfold to_bytes, ZIface.zlength, Prelim.zlength; rewrite length_map; reflexivity).
    assert (BYO10h : bytes_at psegs m10 (B2 + 16) (to_bytes (zr_output zr))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact OUT9| exact MU910|].
      intros i Hi. apply (OWH (B2 + 16) 16384); [clear - B2; lia| clear - B2; lia|].
      clear - Hi LOUT OLN CAPR. unfold ZIface.zlength, Prelim.zlength in *. lia. }
    assert (BYO11 : bytes_at psegs m11 (B2 + 16) (to_bytes (zr_output zr))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact BYO10h| exact MU11|].
      intros i Hi. apply (OWN (B2 + 16) 16384); [clear - B2; lia| clear - B2; lia|].
      clear - Hi LOUT OLN CAPR. unfold ZIface.zlength, Prelim.zlength in *. lia. }
    assert (SO10h : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m10 AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m9 m10 _ _ SO9 MU910).
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
      clear - Hx FKL1 FKL2 LOS ALO AR SPAB AB47 VIM VSZ.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
      repeat split; try exact I; lia. }
    assert (SO11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m11 AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m10 m11 _ _ SO10h MU11).
      intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.noteWA. cbn [outside].
      clear - Hx FKL1 FKL2 LOS ALO AR SPAB AB47 VIM.
      unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, V_A, A_V_OFF, A_V_SIZE,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ARM_STACK_A in *.
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. repeat split; try exact I; lia. }
    (* sc_out's block in LA11 is B2's (the d_sc_out cell); its footprint and shadow at m11 (AU_A20 l.3312-3338) *)
    pose proof SCR11 as (_ & _ & _ & _ & LA011 & tb1 & tb2 & tb3 & tb4 & Eb1 & Eb2 & Eb3 & Eb4 & ib1 & ib2 & ib3 & ELA11 & _ & SO11x & _).
    assert (IN2L11 : In (tb2, Eb2, 16400) (ac_lb F ++ LA11 ++ LBL11)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA11; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA11 LBL11 m11 _ HP11 IN2L11)
      as (BK2x & _ & BT2x).
    unfold ab3_addr, ab3_size in BK2x, BT2x. cbn [fst snd] in BK2x, BT2x.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK2x.
    assert (EB2 : Eb2 = B2).
    { pose proof (inflate_push_siteA_r2_proof.rw_cells_C8_eqA _ _ _ _ _ SO11x SO11) as E. apply (f_equal bv_unsigned) in E.
      rewrite (MState.unsigned_lit (Eb2 + 16)) in E by (clear - BK2x BT2x AR; lia).
      rewrite (MState.unsigned_lit (B2 + 16)) in E by (clear - BK22' BT22 AR; lia). exact (proj1 (Z.add_cancel_r _ _ _) E). }
    subst Eb2.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m11 tb2 B2 16400 (B2 + 16) 16384 HP11
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L11)
                ltac:(clear - B2; lia) ltac:(clear - B2; lia) ltac:(clear - B2; lia)) as (_ & _ & RDO & WDO).
    assert (SZP11 : shz psegs m11 (B2 + 16) (zlength (zr_output zr))).
    { destruct (Z.eq_dec (zlength (zr_output zr)) 0) as [Z0|NZ].
      - rewrite Z0. apply shz_nil10; [clear - BK22'; lia|].
        exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m11 tb2 B2 16400 (B2 + 16) 8 HP11
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L11)
                        ltac:(clear - B2; lia) ltac:(clear - B2; lia) ltac:(clear - B2; lia))).
      - exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m11 tb2 B2 16400 (B2 + 16)
                        (zlength (zr_output zr)) HP11
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ IN2L11)
                        ltac:(clear - B2; lia) ltac:(clear - OLN CAPR; unfold ZIface.zlength, Prelim.zlength in *; lia)
                        ltac:(clear - NZ; unfold ZIface.zlength, Prelim.zlength in *; lia))). }
    exact (CUTR F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ
      SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1
      BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 RNG2 m2 c2 pv HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 IB12
      IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 m4
      c3 EH3 EA3 ILEN PR23 WM4 FPK23 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 KHA KTA KNA KPA KBA KHB KTB KNB
      KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf WM47 DVB LA7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC
      PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ
      WMz m8 MU8Z WM78 WM8Z SPK' S232' PR78 BT17 BK17 ELA7 DSI FLB OPR ILZ zr RNG3
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl (ac_L F) RNG3) m9 RCR ds' EDG PRZ9
      ltac:(clear - CNS; lia) (proj2 OLN) OBY IB19 IB29 IB39 NTH10 Asb10 ksb10 Epi10 Hni10 CLs
      ltac:(first [reflexivity | vm_compute; reflexivity]) PC3 PCC PC9 OB9 WBR EWB st11 RNG11 FPLE11 nq0 nq1 nq2 nq3 nq4 nq5
      nq6 nq7 nq8 nq9 nq10 nq11 nq12 nq13 nq14 FR11 fc11 m11 FRM11 MC11 PR911 WM911 PSL11 PSC11 PRA11 LA11 IB111 IB211 IB311
      MI11 FP11 FSTK11 FIMG11 IN2B HFK2 FKL1 FKL2 DVB2 OWN CAPR LOUT BYO11 SO11 LA011 tb1 tb2 tb3 tb4 Eb1 Eb3 Eb4 BT2x BK2x
      ELA11 RDO WDO SZP11 MF011 DI11 OB11).
  Qed.

  Lemma p10cutD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_cutS.p10cutD_stmt RESV AI glob_shzA.
  Proof using LR_FRAMEc GS_FRAME LAWS DPUSH HSETm note_siteA_r2 HEAPFK CUTR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_cutS.p10cutD_stmt.
    intros F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x U2 U1 VIM VAB SMF0 SMF32 ATR AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HC2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 MU3 WM3 H360 inb d3 RNG3 y0 y1 y2 b6 b7 y3 y4 y5 y6 FR3 fc3 m4 c3 FRM3 EH3 EA3 MF23 DI3 ILEN IBY PR23 WM4 FPK23 FP3 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 MC7 PR67 WM7 MI7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 errv7 MO7 SCR7 HP7 HA7 LX7 AEF7 IB17 IB27 IB37 STK7 RT7 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi psb Asb ksb Hbi Epi Hni PVP7 PV87 PVT7 HbL BKs B1s BTs AR SI7 SO7' IL BY7 FLR kf KF mZ MUz WMz MIz C0' C24' SPK' S232' y12 y13 y14 y15.
    match type of MC7 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c7 := cc) in * end.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    match type of MC7 with MemInvAc _ _ _ _ _ _ ?dd _ _ _ => set (dC := dd) in * end.
    set (CAPV := ((A_hsiteS.u8DA d3).1 + 256 * (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) mod 16385) in *.
    set (FLV := (A_hsiteS.u8DA (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).2).1 mod 7) in *.
    (* ---- (AU_A20 l.3588-3644) the stores as two steps: the cursors (m7 -> m8), then the parked words (m8 -> mZ) ---- *)
    destruct (munch_split10 psegs [(pv, pv + 12); (pv + 24, pv + 36)]
                [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] m7 mZ MUz WMz MI7 MIz)
      as (m8 & MU78 & MU8Z & MUZ8 & WM78 & WM8Z & MI8).
    assert (OW2 : forall x, pv <= x < pv + 36 ->
                  outside [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] x).
    { intros x Hx. cbn [outside]. clear - Hx Epi Hni BTs ALO LOS AR. unfold ARM_STACK_A in *.
      split; [lia| split; [lia| exact I]]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ mZ m8 _ _ C0' MUZ8
                  ltac:(intros x Hx; apply OW2; cbn [cells_size csize Nat.add] in Hx; lia)) as C08.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ mZ m8 _ _ C24' MUZ8
                  ltac:(intros x Hx; apply OW2; cbn [cells_size csize Nat.add] in Hx; lia)) as C248.
    pose proof LAWS as [LWsf LWff LWgs LWfile LWbuf LWrseg LWbufh LWdslc LWerrno LWrt LWspine LWauxv LWssp].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA _
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA _
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.dinv_u8DA _ DI3))) as DIC.
    assert (HP8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG3 (psa_m st2)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA7 LBL7) m8).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame; [exact HP7| exact MU78| exact WM78|].
      constructor; [| constructor; [| constructor]]; cbn [fst snd];
        right; left; eexists; (split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ HbL)|]);
        cbn; clear - Epi Hni; lia. }
    assert (AEF8 : aef_cells psegs PAEF_BLOCK PAEF_EXT m8 dC).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_wdsiteA.wd_aef_cells_munch _ m7 m8 dC AEF7 MU78 WM78).
      constructor; [cbn; clear - Epi BKs; lia| constructor; [cbn; clear - Epi BKs; lia| constructor]]. }
    assert (RT8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m8).
    { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hclearA.rt_cellsA_munch _ m7 m8 RT7 MU78 WM78).
      intros x Hx. cbn [outside]. clear - Hx Epi BKs. split; [lia| split; [lia| exact I]]. }
    assert (ST8 : stk psegs m8 (ac_lo F) (ac_sp F)).
    { eapply ASpPres.stk_munchA; [exact STK7| exact MU78| exact WM78|].
      cbn [disjoint_from]. clear - Epi Hni BTs ALO. split; [lia| split; [lia| exact I]]. }
    assert (CUR8 : exists ni ai no ao : word, LibRepA.zs_curwA m8 pv ni ai no ao).
    { do 4 eexists. unfold LibRepA.zs_curwA. rewrite Z.add_0_r.
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m8 pv [C8 _]
                         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 _]) C08) as [X1 X2].
      destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m8 (pv + 24) [C8 _]
                         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 _]) C248) as [X3 X4].
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|].
      replace (pv + 32) with (pv + 24 + Z.of_nat (cells_size [C8 (wz (B2 + 16))])) by (cbn; lia). exact X4. }
    assert (ZP : forall a, 0 <= a < 2^64 ->
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA7 LBL7) (ac_sp F) a ->
                 ~ LibRepA.cur_ivlA pv a ->
                 m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)
                 /\ (wview psegs m7 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None ->
                     wview psegs m8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)).
    { intros a Ha _ NC. split; [| apply WM78].
      apply MU78. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by (clear - Ha; lia).
      unfold LibRepA.cur_ivlA in NC. cbn [outside]. clear - NC. split; [lia| split; [lia| exact I]]. }
    destruct (cur_closeDA AI glob_shzA GS_FRAME
                LWfile LWbuf LWdslc LWerrno OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.got_std_lawA_ok
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroCellsA.stdc_lawA_ok LWauxv LWssp LWbufh LWrseg
                F RNG3 dC st2 m7 m8 c7 LA7 LBL7 errv7 HA7 slot z ds hnv pv (ac_sp F)
                AOKs MO7 LX7 DIC SLT NTHC PWS7 ltac:(clear - LOS; unfold ARM_STACK_A in *; lia) ltac:(clear; lia)
                ZP HP8 AEF8 MI8 RT8 ST8 CUR8)
      as (MO8 & PR78 & LX8).
    (* ---- (AU_A20 l.3645-3655) the parked words (m8 -> mZ): the invariant by A_okitA.minvc_rfA ---- *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_okitA.minvc_rfA LIBA HPA AI glob_shzA LR_FRAMEc GS_FRAME
                  F RNG3 dC st2 m8 mZ c7 LA7 LBL7 errv7
                  [(ac_sp F + 136, ac_sp F + 176); (ac_sp F + 232, ac_sp F + 240)] (ac_sp F + 136) (ac_sp F + 240)
                  MO8 AOK MU8Z WM8Z MIz
                  ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKitB.win_rf,
                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpKit.win_in;
                        clear - LOS ALO AR SPAB AB47 ES1;
                        constructor; [cbn; lia| constructor; [cbn; lia| constructor]])
                  ltac:(clear - LOS ALO AR SPAB AB47 ES1; lia) ltac:(clear - LOS ALO AR SPAB AB47 ES1; lia)
                  ltac:(clear - SPAB; lia) VIM ltac:(clear - VT ALO; lia)) as MOZ.
    (* ---- the site's premises at mZ ---- *)
    pose proof MOZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZSZ & SWZ & _).
    destruct (AU_A16_proof.stk_room_subA mZ (ac_sp F) ARM_STACK_A ZcDeflStmtA.DEFL_STACK_A
                ltac:(clear - LOS; unfold ARM_STACK_A, ZcDeflStmtA.DEFL_STACK_A in *; lia)
                ltac:(clear - LOS ALO AR; unfold ARM_STACK_A in *; lia)
                ltac:(clear - SPAB AB47; lia)
                SZSZ SWZ) as (SZDF & SWDF).
    assert (SIZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ AddrAU.d_sc_in [C8 (wz (B1 + 16))]).
    { eapply rw_cells_transport; [exact SI7| exact MUz| exact WMz|].
      cbn [cells_size csize Nat.add disjoint_from]. clear - Epi BKs LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
    assert (SOZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ AddrAU.d_sc_out [C8 (wz (B2 + 16))]).
    { eapply rw_cells_transport; [exact SO7'| exact MUz| exact WMz|].
      cbn [cells_size csize Nat.add disjoint_from]. clear - Epi BKs LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
    (* sc_in's block in LA7 is B1's (the d_sc_in cell), apart from the stream's block (AU_A20 l.3670-3693) *)
    pose proof SCR7 as (_ & _ & _ & _ & LA07 & r17 & r27 & r37 & r47 & B17 & B27 & B37 & B47 & k17 & k27 & k37 & ELA7 & SI7x & _).
    assert (IN17 : In (r17, B17, 8208) (ac_lb F ++ LA7 ++ LBL7)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA7; apply in_or_app; right; right; right; right; left; reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA7 LBL7 m7 _ HP7 IN17)
      as (BK17 & _ & BT17).
    unfold ab3_addr, ab3_size in BK17, BT17. cbn [fst snd] in BK17, BT17.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK17.
    assert (EB17 : B17 = B1).
    { pose proof (inflate_push_siteA_r2_proof.rw_cells_C8_eqA _ _ _ _ _ SI7x SI7) as E. apply (f_equal bv_unsigned) in E.
      rewrite (MState.unsigned_lit (B17 + 16)) in E by (clear - BK17 BT17 AR; lia).
      rewrite (MState.unsigned_lit (B1 + 16)) in E by (clear - BK12' BT12 AR; lia). exact (proj1 (Z.add_cancel_r _ _ _) E). }
    subst B17.
    rewrite ELA7, inflate_push_siteA_r2_proof.pay_arena_tail20 in Hbi.
    pose proof HP7 as HPa. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa in HPa.
    rewrite ELA7, <- app_assoc in HPa.
    pose proof (inflate_push_siteA_r2_proof.blk_apart_split20 AI _ _ _ _ _ _ _ _ _ _ _ HPa Hbi
                  (or_intror (or_intror (or_intror (or_introl eq_refl))))) as DSI.
    unfold ab3_addr, ab3_size in DSI. cbn [fst snd] in DSI.
    assert (BYZ : bytes_at psegs mZ (B1 + 16) (to_bytes inb)).
    { eapply ASpPres.bytes_at_munchD; [exact BY7| exact MUz|].
      unfold to_bytes. rewrite length_map. cbn [disjoint_from].
      clear - IL DSI Epi Hni BT12 LOS ALO AR. unfold ARM_STACK_A in *. repeat split; lia. }
    pose proof (zd_cur10 _ _ _ _ _ _ C0' C24') as ZCZ.
    assert (CAPR : 0 <= CAPV <= 16384) by (unfold CAPV; match goal with |- 0 <= ?x mod 16385 <= _ => pose proof (Z.mod_pos_bound x 16385 ltac:(lia)); lia end).
    assert (FLB : 0 <= FLV <= 6) by (clear - FLR; unfold FLV in *; lia).
    assert (OPR : 0 <= B2 + 16 < 2^64) by (clear - BK22' BT22 AR; lia).
    assert (IPR : 0 <= B1 + 16 < 2^64) by (clear - BK12' BT12 AR; lia).
    assert (ILZ : zlength inb <= 8192) by (cbv beta delta [ZIface.zlength Prelim.zlength]; exact IL).
    (* ==== target_run+0x1df4: deflate(s, flush), the AU site DPUSH ==== *)
    pose proof (DPUSH F RNG3 dC st2 mZ c7 slot z ds hnv inb CAPV FLV (B1 + 16) (B2 + 16)
                  (wz AU_A10_base.P10_RET_DEFLATE) y0 y1 y2 s0 (wz (ac_sp F)) y12 y13 y14 y15 b6 b7 (wz pv) (wz CAPV)
                  (wz (AU_A10_base.P10_FLUSHES + 4 * FLV)) (wz ((Z.shiftr (pv + 24) 3) + SHB)) (wz (zlength inb))
                  (wz (shadow_of (ac_fr F))) (wz (A_hsiteS.u8DA (A_hsiteS.u8DA d3).2).1) (wz FLV) (wz (V_A F))
                  (wz (V_A F + 576)) y3 y4 y5 y6 FR3 fc3) as DP.
    rewrite PWS7 in DP. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.A_DEFLATE_r2 in DP.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { apply DP.
      - exact AOKs.
      - exact FP3.
      - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG3 dC st2 mZ c7)).
        exists LA7, LBL7, errv7. exact MOZ.
      - exact DIC.
      - exact SLT.
      - exact NTHC.
      - exact SIZ.
      - exact SOZ.
      - exact IPR.
      - exact OPR.
      - exact ZCZ.
      - exact BYZ.
      - exact IBY.
      - exact ILZ.
      - exact CAPR.
      - exact FLB.
      - exact SZDF.
      - unfold AU_A10_base.P10_RET_DEFLATE. rewrite Z_to_bv_unsigned. vm_compute. reflexivity.
      - exact FRM3. }
    intros ms5 PO5.
    (* ---- DPUSH's post: the machine back at +0x1df8 (a0 = rc), the invariant MemInvAcR at the re-filed d9 ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.dpush_postA_r2 in PO5.
    revert PO5.
    destruct (DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t dC)) (ds_gzhead ds)) ds
                {| zc_input := inb; zc_avail_out := CAPV; zc_strm := z |} FLV) as [ds' zr] eqn:EDG.
    intros PO5. cbv zeta in PO5.
    destruct PO5 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc5 & m9 & -> & FRM5
                     & RCR & CNS & OLN & OBY & MR9 & DI9 & CUR9 & OUT9 & SI9 & SO9 & PRZ9).
    rewrite PWS7 in CUR9.
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_DEFLATE) by (unfold AU_A10_base.P10_RET_DEFLATE; first [lia | reflexivity]).
    set (e' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) in *.
    set (d9 := sd_h dC (set_nthN slot (d_h dC) e')) in *.
    pose proof MR9 as MR9'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR in MR9'.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff
                       (fun m0 _ ps LA0 LBL0 => LIBA m0 d9 ps LA0 LBL0) HPA AI glob_shzA F RNG3 dC st2 m9 c7) MR9')
      as (LA9 & LBL9 & errv9 & MO9).
    pose proof MO9 as (V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & LR9 & AEF9 & SOx9 & PAY9 & CFG9 & IB19 & IB29 & IB39 & ERR9 & SPC9 & MI9
                       & STK9 & AUX9 & RT9 & SZS9 & SW9 & SZV9 & GS9 & VH9 & PEN9).
    pose proof FP3 as (FSTK3 & FSTKS3 & FIMG3 & FIMGS3 & FFK3 & FV3' & FVS3 & FFR3 & FFRS3).
    (* ---- the hn word (s1 + 504) carried to m9 (AU_A20 l.3751-3767) ---- *)
    assert (CLs : forall A k, ac_sp F <= A -> A + k <= ac_sp F + 536 ->
                  forall a, A <= a < A + k -> aclientA AI F (winVA F) a).
    { intros A k H1 H2 a Ha. apply AU_A21_libF.aclient_stk; [clear - Ha H1 H2 SPAB AB47; lia| apply NWs; clear - Ha H1 H2 ES1; lia]. }
    assert (HN3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m3 (ac_sp F + 504) [C8 w2]).
    { eapply rw_cells_transport; [exact HC2| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. split; [lia| exact I]. }
    assert (CL504 : forall a, ac_sp F + 504 <= a < ac_sp F + 504 + Z.of_nat (cells_size [C8 w2]) -> aclientA AI F (winVA F) a)
      by (intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 504) 8); clear - Ha; lia).
    assert (HN7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m7 (ac_sp F + 504) [C8 w2]).
    { apply (AU_A21_libF.rw_cells_presFA AI F _ m6 m7 _ _ PR67 CL504).
      apply (AU_A21_libF.rw_cells_presFA AI F _ m5 m6 _ _ PR56 CL504).
      apply (AU_A21_libF.rw_cells_presFA AI F _ m4 m5 _ _ PR45 CL504).
      exact (AU_A21_libF.rw_cells_presFA AI F _ m3 m4 _ _ PR23 CL504 HN3). }
    assert (HNZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs mZ (ac_sp F + 504) [C8 w2]).
    { eapply rw_cells_transport; [exact (AU_A21_libF.rw_cells_presFA AI F _ m7 m8 _ _ PR78 CL504 HN7)| exact MU8Z| exact WM8Z|].
      cbn [cells_size csize Nat.add disjoint_from]. clear - ES1. split; [lia| split; [lia| exact I]]. }
    pose proof (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9 CL504 HNZ) as HN9.
    rewrite HW2 in HN9.
    (* ==== target_run+0x1df8: s8 := rc ; dsl_hset(V, K_DEF, s, s, hn | DEF_USED) (au10_s4) ==== *)
    eapply (AU_A10_walkP.au10_s4 FR3 fc5 _ RNG3 m9 (ac_sp F) (V_A F) pv hnv);
      [ clear - ALO AR LOS; unfold ARM_STACK_A in *; lia
      | clear - SPAB AB47; lia
      | exact HNR
      | exact MI9
      | exact HN9
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| clear - ALO LOS AR; unfold ARM_STACK_A in *; lia
                                                                   | clear - SPAB S1T ES1 STOP; lia]
      | ].
    (* the slot's word is the first of its kind (FIRST, AU_A15_proof l.632-635's form) *)
    pose proof MO7 as (_ & _ & _ & _ & _ & _ & LR7 & _).
    assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h dC) h_empty) = h_kind e' -> nthN j (pws c7) 0 <> pv).
    { intros j Hj Hk. rewrite <- PWS7.
      apply (lr_swa_10 _ _ _ _ m7 dC (pws c7) LA7 LBL7 j slot LR7);
        [clear - Hj SLT; lia| exact SLT| clear - Hj; lia| rewrite Hk; unfold e', K_DEF; cbn [h_kind]; clear; lia|].
      rewrite NTHC. cbn [h_kind]. unfold K_DEF. clear; lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ LibRepFullA.rep_lawsA_full) as LL.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (HSETm F RNG3 dC st2 m9 c7 slot e' pv).
      - exact AOKs.
      - exact FP3.
      - exact MR9.
      - exact SLT.
      - exact PWS7.
      - rewrite NTHC. reflexivity.
      - exact FIRST.
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_hp_someA _ _ LL _ pv PVP).
      - clear - PVP. lia.
      - unfold e'. cbn [h_n]. change DEF_USED with 256. exact (lor256_u64_10 hnv HNR).
      - unfold e', K_DEF. cbn [h_kind]. clear. lia.
      - unfold AU_A10_base.P10_RET_HSET. vm_compute. reflexivity.
      - exact FRM5. }
    intros ms6 PO6. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2_munch.hset_postA_r2m in PO6. cbv zeta in PO6.
    destruct PO6 as (g1 & g5 & g6 & g7 & g10 & g11 & g15 & g16 & g17 & g28 & g29 & m10 & -> & MC10 & PWS10 & PR910
                     & MU910 & WM910).
    rewrite (MState.ret_pc_even AU_A10_base.P10_RET_HSET) by (unfold AU_A10_base.P10_RET_HSET; first [lia | reflexivity]).
    change (sd_h dC (set_nthN slot (d_h dC) e')) with d9 in MC10.
    match type of MC10 with MemInvAc _ _ _ _ _ _ _ _ _ ?cc => set (c10 := cc) in * end.
    (* ---- the invariant at m10; the slot's stream (shadow, footprint) ---- *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff LIBA HPA AI glob_shzA F RNG3 d9 st2 m10 c10) MC10)
      as (LA10 & LBL10 & errv10 & MO10).
    pose proof MO10 as (V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & LR10 & AEF10 & SOx10 & PAY10 & CFG10 & IB110 & IB210 & IB310 & ERR10
                        & SPC10 & MI10 & STK10 & AUX10 & RT10 & SZS10 & SW10 & SZV10 & GS10 & VH10 & PEN10).
    destruct LR10 as (HA10 & LX10).
    pose proof LX10 as (_ & (_ & SLOTS10) & _).
    assert (NTH10 : nth (N.to_nat slot) (d_h d9) h_empty = e').
    { unfold d9. cbn [d_h sd_h]. rewrite <- nthN_nth. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.nthN_set_nthN_sameA.
      rewrite (vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DIC)). clear - SLTi. lia. }
    pose proof (SLOTS10 (N.to_nat slot) SLTi) as SR10. unfold LibRepA.slot_repA in SR10.
    rewrite NTH10, PWS10, PWi in SR10. unfold e' in SR10. cbn [h_kind h_p h_n LibRepA.kind_ofA] in SR10.
    destruct SR10 as (_ & _ & ILA10 & SRS10).
    destruct ILA10 as ([[psb10 Asb10] ksb10] & Hbi10 & Epi10 & Hni10). unfold ab3_addr, ab3_size in Epi10, Hni10. cbn [fst snd] in Epi10, Hni10.
    assert (HbL10 : In (psb10, Asb10, ksb10) (ac_lb F ++ LA10 ++ LBL10))
      by (apply in_or_app; right; apply in_or_app; left; apply A_refileIG.pay_arena_InA; exact Hbi10).
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI _ _ _ _ m10 psb10 Asb10 ksb10 pv 112 HP10
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ HbL10)
                ltac:(clear - Epi10; lia) ltac:(clear - Epi10 Hni10; lia) ltac:(clear; lia)) as (_ & _ & RPV10 & WPV10).
    pose proof (srep_defA_shz0_10 _ _ _ _ _ _ SRS10) as SZP10.
    pose proof (z5_of_shz0_10 m10 pv SZP10 PV87 ltac:(clear - PVP7; lia) ltac:(clear - Epi BTs AR Hni; lia)) as USH10.
    assert (RSH10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG3 (Z.shiftr pv 3 + SHB) 5).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in WPV10.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact WPV10| |];
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB;
        clear - PVP7 PV87; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
    (* ---- the stack words at m10: the parked shadow pointers, s + 32, hn (presFA through HSET) ---- *)
    assert (TRS : forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 A cs -> ac_sp F <= A ->
                  A + Z.of_nat (cells_size cs) <= ac_sp F + 536 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m10 A cs).
    { intros A cs H H1 H2. apply (AU_A21_libF.rw_cells_presFA AI F _ m9 m10 _ _ PR910); [| exact H].
      intros a Ha. exact (CLs A (Z.of_nat (cells_size cs)) H1 H2 a Ha). }
    pose proof (TRS _ _ HN9 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as HN10.
    destruct (words5_split10 mZ _ _ _ _ _ _ SPK') as (_ & _ & _ & W160 & W168).
    assert (S1609 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 160) [C8 (wz ((Z.shiftr pv 3 + SHB) + 4))]).
    { replace ((Z.shiftr pv 3 + SHB) + 4) with (Z.shiftr (pv + 32) 3 + SHB)
        by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVP7; Z.div_mod_to_equations; lia).
      eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| eapply AU_A02_proof.rw_cells_eqaddrA; [exact W160| ring]].
      intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 160) 8); clear - Ha; lia. }
    assert (S1689 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 168) [C8 (wz ((Z.shiftr pv 3 + SHB) + 1))]).
    { replace ((Z.shiftr pv 3 + SHB) + 1) with (Z.shiftr (pv + 8) 3 + SHB)
        by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; clear - PVP7; Z.div_mod_to_equations; lia).
      eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| eapply AU_A02_proof.rw_cells_eqaddrA; [exact W168| ring]].
      intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 168) 8); clear - Ha; lia. }
    assert (S2329 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 (ac_sp F + 232) [C8 (wz (pv + 32))]).
    { eapply (AU_A21_libF.rw_cells_presFA AI F _ mZ m9 _ _ PRZ9); [| exact S232'].
      intros a Ha; cbn [cells_size csize Nat.add] in Ha; apply (CLs (ac_sp F + 232) 8); clear - Ha; lia. }
    pose proof (TRS _ _ S1609 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as S16010.
    pose proof (TRS _ _ S1689 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as S16810.
    pose proof (TRS _ _ S2329 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as S23210.
    (* ---- the cursor cells at m10 (DPUSH's values, through dsl_hset's write set) ---- *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.zs_curwA in CUR9.
    rewrite ?Z.add_0_r in CUR9. destruct CUR9 as (NI9 & AI9 & NO9 & AO9).
    assert (TRC : forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m9 A cs -> pv <= A ->
                  A + Z.of_nat (cells_size cs) <= pv + 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m10 A cs).
    { intros A cs H H1 H2.
      assert (IN2B' : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap psb10) Asb10 ksb10)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA10 LBL10))
        by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.In_LBa_l _ _ _ _ HbL10).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP10 IN2B'
                    (in_or_app _ _ _ (or_intror INFK)) ltac:(intros E; discriminate E)) as DVBs.
      cbn in DVBs.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.blkA_range AI _ _ _ F LA10 LBL10 m10 _ HP10 HbL10) as (BKs10 & _ & BTs10).
      unfold ab3_addr, ab3_size in BKs10, BTs10. cbn [fst snd] in BKs10, BTs10.
      eapply rw_cells_transport; [exact H| exact MU910| exact WM910|].
      cbn [disjoint_from]. clear - H1 H2 Epi10 Hni10 DVBs BTs10 VSZ ALO LOS AR.
      unfold V_A, A_V_OFF, A_V_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ, ARM_STACK_A in *.
      repeat split; try exact I; lia. }
    pose proof (TRC _ _ AO9 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as AO10.
    pose proof (TRC _ _ AI9 ltac:(clear; lia) ltac:(cbn [cells_size csize Nat.add]; clear; lia)) as AI10.
    assert (SB0 : 0 <= ac_sp F) by (clear - ALO AR LOS; unfold ARM_STACK_A in *; lia).
    assert (SBB : ac_sp F + 536 <= 2^64) by (clear - SPAB AB47; lia).
    assert (PB : pv + 112 <= 2^64) by (clear - Epi Hni BTs AR; lia).
    assert (SH0 : 0 <= Z.shiftr pv 3 + SHB)
      by (clear - PVP7; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (SHT : Z.shiftr pv 3 + SHB + 5 <= 2^64)
      by (clear - PVP7 PB; unfold SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (RSK : forall A n, ac_sp F <= A -> A + n <= ac_sp F + 536 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG3 A n).
    { intros A n H1 H2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK3| |];
        clear - H1 H2 ALO LOS AR S1T ES1; unfold ARM_STACK_A in *; lia. }
    assert (RPK : forall A n, pv <= A -> A + n <= pv + 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG3 A n).
    { intros A n H1 H2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RPV10| clear - H1; lia| clear - H2; lia]. }
    assert (AOR : 0 <= CAPV - zlength (zr_output zr) < 2^31) by (clear - OLN CAPR; lia).
    (* ==== target_run+0x1e18 .. +0x1e4c: back from dsl_hset, the two shadow checks (au10_s5a / s5b) ==== *)
    eapply (AU_A10_walkS5.au10_s5a FR3 fc5 _ RNG3 m10 (ac_sp F) pv hnv (Z.shiftr pv 3 + SHB) FLV);
      [ exact SB0 | exact SBB | clear - PVP7; lia | exact PB | exact HNR | exact FLR | exact SH0 | exact SHT | exact MI10
      | exact S23210 | apply RSK; clear; lia | exact S16010 | apply RSK; clear; lia
      | apply rw_cells_C8_CB_10; exact HN10 | apply RSK; clear; lia | exact USH10 | exact RSH10 | ].
    eapply (AU_A10_walkS5.au10_s5b FR3 fc5 _ RNG3 m10 (ac_sp F) pv (CAPV - zlength (zr_output zr)) (Z.shiftr pv 3 + SHB));
      [ exact SB0 | exact SBB | clear - PVP7; lia | exact PB | exact AOR | exact SH0 | exact SHT | exact MI10
      | exact S16810 | apply RSK; clear; lia | exact AO10 | apply RPK; clear; lia | exact USH10 | exact RSH10 | ].
    (* ==== target_run+0x1e4c: the note's arguments ; produced ; jal dsl_note (au10_s5c) ==== *)
    eapply (AU_A10_walkS5c.au10_s5c FR3 fc5 _ RNG3 m10 (V_A F) pv hnv (zlength inb) CAPV (CAPV - zlength (zr_output zr))
              (zlength inb - zr_consumed zr) FLV (wz (zr_rc zr)));
      [ clear - PVP7; lia | exact PB | exact HNR | clear - OLN; lia | clear - CAPR; lia
      | clear - CNS ILZ; unfold ZIface.zlength, Prelim.zlength in *; lia | exact FLR
      | clear - ILZ; unfold ZIface.zlength, Prelim.zlength in *; lia | exact MI10 | exact AI10 | apply RPK; clear; lia | ].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    (* ---- the model: hstore slot K_DEF (z', ds') (hn | DEF_USED), at the re-filed d9 ---- *)
    unfold ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteA.implMDA_modify_bind. cbv beta.
    change (sd_h dC _) with d9.
    exact (p10cutA F RNG d s s0 m AOK ES1 S1T c ROOM0 PRG ARS NOK NLE NSK NB0 A32 ALO LOS SPAB AB47 FR32 STOP cfk INFK VSZ SMF3x VIM VAB SMF0 SMF32 AOKs LA V IB1 IB2 IB3 SCB1 SCB2 SCB3 SCB4 T1 T2 T3 T4 LA0 p1 p2 p3 p4 A1 A2 A3 A4 ELA C4 BK1 BT1 BK2 BT2 BK1' BK2' m1 WM1 slot hnv z ds d2 st2 RNG2 m2 c2 pv MF2 HSK PVP SLT HNR NTH2 PWS2 TOP w2 HW2 FPK2 LA2 LBL2 HP2 IB12 IB22 IB32 T12 T22 T32 T42 LA02 r1 r2 r3 r4 B1 B2 B3 B4 ELA2 IN2L2 BK12 BT12 BK22 BT22 BK12' BK22' m3 WM3 H360 inb d3 RNG3 FR3 m4 c3 EH3 EA3 MF23 ILEN PR23 WM4 FPK23 FP3 KP3 PRG3 m5 PR45 WM5 PRG5 m6 PR56 WM6 PRG6 m7 PR67 WM7 MI7 KHA KTA KNA KPA KBA KHB KTB KNB KPB KBB KHC KTC KNC KPC KBC LOR HIR BBR VT NWs NWf PSL7 PSC7 PRA7 WM47 DVB LA7 LBL7 IB17 IB27 IB37 LEN47 HL167 PL167 KH3 KT3 KB3 KN3 NTHC PWS3 PWS7 SLTi NTHi PWi Asb ksb LA07 r17 r27 r37 r47 B27 B37 B47 Epi Hni PVP7 PV87 PVT7 BKs B1s BTs AR IL FLR kf KF mZ WMz MIz SPK' S232' m8 MU8Z WM78 WM8Z MI8 HP8 PR78 BT17 BK17 ELA7 DSI CAPR FLB OPR IPR ILZ ds' zr EDG t5' t6' fc5 m9 FRM5 RCR CNS OLN OBY DI9 OUT9 SO9 PRZ9 IB19 IB29 IB39 MI9 CLs g5 g6 g7 g28 g29 m10 MC10 PWS10 PR910 MU910 WM910 IB110 IB210 IB310 MI10 NTH10 Asb10 ksb10 Epi10 Hni10 W160 W168 SB0 SBB PB SH0 SHT AOR).
  Qed.
End Arm10T.
