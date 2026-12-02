(* EDITION 2 (                    ,                     ;                       /       ; SUPERSEDES                                 ):
   the site Sites/deflatePending_siteO_r2 ed.1 is unprovable (           the call law's slice_okA needs writable shadow around
   the two cells); this edition calls its ED.3 (         ,         ): ed.1 + the locals band's shw premise + the cells' lower
   bound ac_fr F + 64. Changes: (1) one more Section hypothesis FKSHW (         's Sp/A1_callA text word for word, as
           's Sp/A_fkbandA); (2) the lemma band_shw9 (the band's shw at a call memory: the heap conjunct of MemInvAo, then
   A_fkbandA.fkband_actxA; no wmono); (3) one premise bullet at each of the two deflatePending calls (exact band_shw9 ..); the
   ed.3 bound is met by the calls' existing lia bullets (pp / pb = ac_fr F + 176 / + 192); (4) three Require lines (AsanEmbed,
   AsanW.AImg, Sp.A_fkbandA). Everything else byte-identical to ed.1. *)
(*                      (             ): the CORE of row AU_A09, def_prime_A_r2_core = ArmStmtA.arm_stmtA 9 at the FREE
   librep / hp (the row D17b/DUAU/Tr2/Seg/AU_A09_proof.v takes the AU instance). Tree path D17b/DUAU/Tr2/Seg/AU_A09_core.v.
   My UBSan U_A09's route in the AU vocabulary, in stages: X (+0xfa0 re-poison, the accounting tail's rc clamp), N (the note),
   P (the join +0xf1c, deflatePrime, the second deflatePending), RS (deflateReset; dsl_hset after a Z_OK reset), MN (want_def
   NULL), MS (the stores at +0xea4, the first deflatePending, the reset test), and the top (hn := 0, want_def ED.3, the three
   dsl_u8 calls by A8_axA.ax8A_u8c and AU_A02_proof.ax8A_u8M). The arm's frame cells ride in fr9 (AU_A09_lib's f9 plus the hn
   word, pend360.i / pbits.i and their shadow bytes). Section hypotheses: the A_minvA / A1_fkwA laws, the sites (R3 /     ),
   the op Z9 (   ), and four representation facts at the free librep (HN_CLEAR, FIRST_DEF, LR_HP_SOME, DEF_UNUSED) that the
   row discharges at the AU instance. *)
From Stdlib Require Import Strings.String.   (* first: List's names (length, ...) below win *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState Cells Step PropExec FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA ShadowWrA ASpFrame RTlsA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells DState ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_minvA A1_fkwA RelroLawsA A_hnslotA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2 acct_post_r2 acct_tailK_r2 note_siteA_r2
  deflatePrime_siteO_r2 deflatePending_siteO_r2 deflateReset_siteO_r2 hset_siteA_r2 deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepDefA ArmKitM2A ASpPres A_ksiteA AKitDefs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require want_def_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A02_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPureL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslRunD DslZlibDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require U_u8.
From LinuxProcessSemantics.Common Require AsanPlanSound2.   (* Z_to_le_bytes_to_Z (the model's round trip) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require A9_lem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA A_hsiteA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A21_libF AU_A21_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteS A8_axA AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad DslPrimD DslZlibD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require U_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL Require Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A09_model.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A09_walk.   (* edition 2,          *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require AU_A09_lib.
(* ed.2: FKSHW's vocabulary and         's band kit (deflatePending_siteO_r2 ed.2's locals-band premise) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_fkbandA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation SHO a := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a).
Module W9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_walk.
Module L9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.
Module LRA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.
Module FK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A1_fkwA.
Module FA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_libF.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module SF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.
Module LAW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.
Module ACP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_post_r2.

Lemma AU9_ENTRY_arm : W9.AU9_ENTRY = A_ARM_ENTRY 9. Proof. vm_compute. reflexivity. Qed.
Lemma AU9_ACCT_clamp : W9.AU9_ACCT = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.acct_tailK_r2.A_TAIL_CLAMP.
Proof. vm_compute. reflexivity. Qed.

(** a byte of memory outside a munch window, with writability kept *)
Lemma keep_of_munch9 : forall W (m m' : mem) x, munch W m m' -> wmono psegs m m' -> 0 <= x < 2^64 -> outside W x ->
  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
  /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None).
Proof.
  intros W m m' x MU WM Hx HO. split; [| exact (WM (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x))]. apply MU.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact Hx. exact HO.
Qed.

(** f9_rng with every shadow address written over fr / 8 and s1 / 8 (linear: no division but those two) *)
Lemma f9_rng_lin : forall F x, L9.f9_rng F x ->
  (ac_s1 F + 112 <= x < ac_s1 F + 176) \/ (ac_s1 F + 232 <= x < ac_s1 F + 240) \/ (ac_s1 F + 360 <= x < ac_s1 F + 368)
  \/ (ac_s1 F + 512 <= x < ac_s1 F + 536)
  \/ (ac_fr F + 32 <= x < ac_fr F + 176) \/ (ac_fr F + 180 <= x < ac_fr F + 192) \/ (ac_fr F + 196 <= x < ac_fr F + 480)
  \/ (ac_fr F / 8 + 2147450880 + 4 <= x < ac_fr F / 8 + 2147450880 + 22) \/ x = ac_fr F / 8 + 2147450880 + 23
  \/ (ac_fr F / 8 + 2147450880 + 25 <= x < ac_fr F / 8 + 2147450880 + 60)
  \/ (ac_s1 F / 8 + 14 + 2147450880 <= x < ac_s1 F / 8 + 14 + 2147450880 + 8) \/ x = ac_s1 F / 8 + 29 + 2147450880
  \/ x = ac_s1 F / 8 + 45 + 2147450880
  \/ (ac_s1 F / 8 + 64 + 2147450880 <= x < ac_s1 F / 8 + 64 + 2147450880 + 3).
Proof.
  intros F x R. unfold L9.f9_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R.
  rewrite !Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R.
  replace ((ac_s1 F + 112) / 8) with (ac_s1 F / 8 + 14) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  replace ((ac_s1 F + 232) / 8) with (ac_s1 F / 8 + 29) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  replace ((ac_s1 F + 360) / 8) with (ac_s1 F / 8 + 45) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  replace ((ac_s1 F + 512) / 8) with (ac_s1 F / 8 + 64) in R by (rewrite <- Z.div_add by lia; f_equal; lia).
  exact R.
Qed.

Section Core9.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** the slots arm 9 reads: &pending360.i, &pbits.i (run 2, words 1 and 2) and F + 160 (run 4, word 0) *)
  Lemma slots9 : forall F (m : mem), pslotsA F m ->
    rw_cells psegs m (ac_s1 F + 184) [C8 (wz (ac_fr F + 176)); C8 (wz (ac_fr F + 192))]
    /\ rw_cells psegs m (ac_s1 F + 368) [C8 (wz (ac_fr F + 160))].
  Proof.
    intros F m (s & CTX & _ & R2 & _ & R4).
    unfold slots_ctxA in CTX. cbv zeta in CTX.
    destruct CTX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E184 & E192
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E368 & _).
    unfold SF.wcells, SF.slotsA_run2, SF.slotsA_run4, SF.A_SLOT_RUN2, SF.A_SLOT_RUN4 in R2, R4. cbn [map] in R2, R4.
    match type of R2 with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?rest) =>
      change (c0 :: c1 :: c2 :: rest) with ([c0] ++ [c1; c2] ++ rest) in R2 end.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R2. destruct R2 as [_ R2].
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R2. destruct R2 as [R2 _].
    match type of R4 with rw_cells _ _ _ (?c0 :: ?rest) => change (c0 :: rest) with ([c0] ++ rest) in R4 end.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R4. destruct R4 as [R4 _].
    rewrite E184, E192 in R2. rewrite E368 in R4.
    change (Z.of_nat (cells_size [C8 (wz (SF.ta_dlen37 s))])) with 8 in R2.
    replace (ac_s1 F + 176 + 8) with (ac_s1 F + 184) in R2 by lia.
    split; [exact R2| exact R4].
  Qed.

  (** the slots ride through a step that keeps [s1, s1 + 480) *)
  Lemma pslots9_keep : forall F (m m' : mem), 0 <= ac_s1 F -> ac_s1 F + 480 <= 2^64 ->
    (forall x, ac_s1 F <= x < ac_s1 F + 480 ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
    pslotsA F m -> pslotsA F m'.
  Proof.
    intros F m m' S0 S64 K (s & SC & R1 & R2 & R3 & R4).
    pose proof (SF.slotsA_runs_size s) as (Z1 & Z2 & Z3 & Z4).
    exists s. split; [exact SC|].
    unfold SF.A_SLOT_RUN1, SF.A_SLOT_RUN2, SF.A_SLOT_RUN3, SF.A_SLOT_RUN4 in *.
    assert (RK : forall A cs, rw_cells psegs m A cs -> ac_s1 F <= A -> A + Z.of_nat (cells_size cs) <= ac_s1 F + 480 ->
                 rw_cells psegs m' A cs).
    { intros A cs H L1 L2. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
      intros x Hx. destruct (K x ltac:(lia)) as [E W].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
    unfold slots_cellsA, SF.A_SLOT_RUN1, SF.A_SLOT_RUN2, SF.A_SLOT_RUN3, SF.A_SLOT_RUN4.
    split; [eapply RK; [exact R1| lia| rewrite Z1; lia]|].
    split; [eapply RK; [exact R2| lia| rewrite Z2; lia]|].
    split; [eapply RK; [exact R3| lia| rewrite Z3; lia]| eapply RK; [exact R4| lia| rewrite Z4; lia]].
  Qed.

  (** the frame facts arm 9's walk takes, from the context *)
  Lemma frame9_facts : forall F, actx_okA F -> ac_s1 F = ac_sp F ->
    LayoutA.amem_rng (ac_fr F) 1568 /\ ac_fr F mod 8 = 0 /\ LayoutA.amem_rng (ac_s1 F) 536
    /\ (ac_fr F + 1568 <= ac_s1 F \/ ac_s1 F + 536 <= ac_fr F) /\ ac_s1 F mod 32 = 0 /\ ac_fr F mod 32 = 0
    /\ 0 <= ac_s1 F /\ ac_s1 F + 536 <= 2^47 /\ 0 <= ac_fr F /\ ac_fr F + 2048 <= 2^47 /\ 17594333495296 <= ac_s1 F.
  Proof.
    intros F AOK S1.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
    cbn [AB.ab_addr AB.ab_size] in BK. unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply AM.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
    assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
    unfold ARM_STACK_A in ALS. rewrite S1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
    assert (FL : (0 <= ac_fr F /\ ac_fr F + 1568 <= 2147450880) \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1568 <= 2 ^ 47))
      by (destruct BK as [[B1 B2]|[B1 B2]]; [left| right]; lia).
    assert (FH : 0 <= ac_fr F /\ ac_fr F + 2048 <= 2 ^ 47 /\ ac_fr F + 1568 <= ac_sp F)
      by (destruct BK as [[B1 B2]|[B1 B2]]; lia).
    split; [exact FL|]. split; [lia|]. split; [right; lia|]. split; [left; lia|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; lia.
  Qed.
  (** the arm's frame cells after +0xea4: the slots, f9, the hn word and its shadow byte, pend360.i / pbits.i and their
      shadow bytes *)
  Definition fr9 (F : actxA) (m : mem) (hw pe pb : word) (b22 b24 : byte) : Prop :=
    pslotsA F m /\ L9.f9 F m /\ rw_cells psegs m (ac_s1 F + 504) [C8 hw]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + 504) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + 504) 8
    /\ rw_cells psegs m (ac_fr F + 176) [C4 pe] /\ rw_cells psegs m (ac_fr F + 192) [C4 pb]
    /\ rw_cells psegs m (SHO (ac_fr F) + 22) [C1 b22] /\ rw_cells psegs m (SHO (ac_fr F) + 24) [C1 b24].
  Definition fr9_rng (F : actxA) (x : Z) : Prop :=
    L9.f9_rng F x \/ (ac_s1 F <= x < ac_s1 F + 480) \/ (ac_s1 F + 504 <= x < ac_s1 F + 512) \/ x = SHO (ac_s1 F + 504)
    \/ (ac_fr F + 176 <= x < ac_fr F + 180) \/ (ac_fr F + 192 <= x < ac_fr F + 196) \/ x = SHO (ac_fr F) + 22
    \/ x = SHO (ac_fr F) + 24.

  Lemma fr9_keep : forall F (m m' : mem) hw pe pb b22 b24, actx_okA F -> ac_s1 F = ac_sp F ->
    (forall x, 0 <= x < 2^64 -> fr9_rng F x ->
       m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
       /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
    fr9 F m hw pe pb b22 b24 -> fr9 F m' hw pe pb b22 b24.
  Proof.
    intros F m m' hw pe pb b22 b24 AOK S1 K (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. pose proof (L9.sho8 (ac_s1 F + 504) ltac:(lia)) as SH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF, SH.
    assert (DB : 0 <= ac_s1 F / 8 < 2^44 /\ 0 <= ac_fr F / 8 < 2^44) by (clear - S0 S47 F0 F47; Z.div_mod_to_equations; lia).
    assert (RK : forall A cs, rw_cells psegs m A cs ->
                 (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x) -> rw_cells psegs m' A cs).
    { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
      intros x Hx. destruct (R x Hx) as [XB XR]. destruct (K x XB XR) as [E W].
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
    split; [eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia]|].
    split; [eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]; intros x Hx R; apply K; [exact Hx| left; exact R]|].
    split; [eapply RK; [exact HN|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| right; right; left; lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
    assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
      by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
    split.
    { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
      apply (proj1 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia))). }
    split.
    { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
      apply (proj2 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia))). }
    split; [eapply RK; [exact PE|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| do 4 right; left; lia]|].
    split; [eapply RK; [exact PB|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| do 5 right; left; lia]|].
    split; [eapply RK; [exact C22|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [clear - Hx SF DB; lia| do 6 right; left; lia]|].
    eapply RK; [exact C24|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [clear - Hx SF DB; lia| do 7 right; lia].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.

  Local Ltac shz_rng R :=
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.nshz8 by lia;
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.sho8 by lia;
    rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.sho8 in R by lia;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; Z.div_mod_to_equations; lia.

  (** every frame address of arm 9 but the hn word and its shadow byte is a client address of a window inside V's and the
      hn word's *)
  Lemma fr9_client : forall F (W : Z -> Prop) x, actx_okA F -> ac_s1 F = ac_sp F ->
    (forall a, W a -> winVA F a \/ (ac_s1 F + 504 <= a < ac_s1 F + 512)) ->
    fr9_rng F x -> ~ (ac_s1 F + 504 <= x < ac_s1 F + 512) -> x <> SHO (ac_s1 F + 504) -> aclientA AI F W x.
  Proof.
    intros F W x AOK S1 HW R NH NS.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    destruct VFK as (cf & INF & VSZ). unfold ARM_STACK_A in ALS.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
    assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (apply AM.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (NWS : forall y, ac_s1 F <= y < ac_s1 F + 504 \/ ac_s1 F + 512 <= y < ac_s1 F + 536 -> ~ W y).
    { intros y Hy HWy. destruct (HW y HWy) as [V|V]; [| lia]. unfold winVA, V_A, A_V_OFF, A_V_SIZE in V. lia. }
    assert (NWB : forall y, ac_fr F + 32 <= y < ac_fr F + 480 -> ~ W y).
    { intros y Hy HWy. destruct (HW y HWy) as [V|V]; [| lia]. unfold winVA, V_A, A_V_OFF, A_V_SIZE in V. lia. }
    unfold fr9_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_lib.f9_rng in R.
    #[local] Ltac stk9 NWS := left; split; [lia| apply NWS; lia].
    #[local] Ltac band9 INF NWB := right; right; left; eexists; split; [exact INF|];
      cbn [AB.ab_addr AB.ab_size]; split; [lia| apply NWB; lia].
    destruct R as [[R|[R|[R|[R|[R|[R|[R|[R|[R|[R|[R|[R|[R|R]]]]]]]]]]]]]|[R|[R|[R|[R|[R|[R|R]]]]]]].
    - stk9 NWS.
    - stk9 NWS.
    - stk9 NWS.
    - stk9 NWS.
    - band9 INF NWB.
    - band9 INF NWB.
    - band9 INF NWB.
    - apply (FA.aclient_shadow_fk AI F W _ (ac_fr F + 32) 144 x INF); cbn [AB.ab_addr AB.ab_size]; try lia;
        [intros y Hy; apply NWB; lia| shz_rng R].
    - apply (FA.aclient_shadow_fk AI F W _ (ac_fr F + 184) 8 x INF); cbn [AB.ab_addr AB.ab_size]; try lia;
        [intros y Hy; apply NWB; lia| shz_rng R].
    - apply (FA.aclient_shadow_fk AI F W _ (ac_fr F + 200) 280 x INF); cbn [AB.ab_addr AB.ab_size]; try lia;
        [intros y Hy; apply NWB; lia| shz_rng R].
    - apply (FA.aclient_shadow_stk AI F W (ac_s1 F + 112) 64 x); try lia; [intros y Hy; apply NWS; lia| shz_rng R].
    - apply (FA.aclient_shadow_stk AI F W (ac_s1 F + 232) 8 x); try lia; [intros y Hy; apply NWS; lia| shz_rng R].
    - apply (FA.aclient_shadow_stk AI F W (ac_s1 F + 360) 8 x); try lia; [intros y Hy; apply NWS; lia| shz_rng R].
    - apply (FA.aclient_shadow_stk AI F W (ac_s1 F + 512) 24 x); try lia; [intros y Hy; apply NWS; lia| shz_rng R].
    - stk9 NWS.
    - exfalso. exact (NH R).
    - exfalso. exact (NS R).
    - band9 INF NWB.
    - band9 INF NWB.
    - apply (FA.aclient_shadow_fk AI F W _ (ac_fr F + 176) 8 x INF); cbn [AB.ab_addr AB.ab_size]; try lia;
        [intros y Hy; apply NWB; lia| shz_rng R].
    - apply (FA.aclient_shadow_fk AI F W _ (ac_fr F + 192) 8 x INF); cbn [AB.ab_addr AB.ab_size]; try lia;
        [intros y Hy; apply NWB; lia| shz_rng R].
  Qed.

  (** fr9 rides through a library call's preservation over V's window *)
  Lemma fr9_presVA : forall F (m m' : mem) hw pe pb b22 b24, actx_okA F -> ac_s1 F = ac_sp F ->
    presFA AI F (winVA F) m m' -> fr9 F m hw pe pb b22 b24 -> fr9 F m' hw pe pb b22 b24.
  Proof.
    intros F m m' hw pe pb b22 b24 AOK S1 PR H. eapply fr9_keep; [exact AOK| exact S1| | exact H].
    intros x Hx R. apply (PR x Hx).
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof AOK as (A32 & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.V_belowA F (actx_okA_site F AOK)) as VB.
    destruct (Z_lt_le_dec x (ac_s1 F + 504)) as [L1|L1]; [|destruct (Z_lt_le_dec x (ac_s1 F + 512)) as [L2|L2]].
    1: { destruct (Z.eq_dec x (SHO (ac_s1 F + 504))) as [E|E].
         - apply (FA.aclient_shadow_stk AI F (winVA F) (ac_s1 F + 504) 8 x); try lia;
             [intros y Hy; unfold winVA, V_A, A_V_OFF, A_V_SIZE in *; lia| rewrite L9.nshz8 by lia; lia].
         - apply fr9_client; try assumption; [intros a Ha; left; exact Ha| lia]. }
    - left. split; [lia| unfold winVA; lia].
    - destruct (Z.eq_dec x (SHO (ac_s1 F + 504))) as [E|E].
      + exfalso. rewrite L9.sho8 in E by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in E.
        clear - E L1 SHI S47. Z.div_mod_to_equations. lia.
      + apply fr9_client; try assumption; [intros a Ha; left; exact Ha| lia].
  Qed.
End Core9.

(* ===================================================================== *)
(** ** small model / word facts                                          *)
(* ===================================================================== *)
Module KS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.
Module M9 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg.AU_A09_model.
Module LRD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepDefA.
Module KM2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmKitM2A.
Module DFU := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp.A_deffU.
Module L9A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.A9_lem.
Module WD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.want_def_siteA_r2.
Module AU2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A02_proof.

(** the slot words one by one *)
Lemma slots9b : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m : mem), pslotsA F m ->
  rw_cells psegs m (ac_s1 F + 184) [C8 (wz (ac_fr F + 176))] /\ rw_cells psegs m (ac_s1 F + 192) [C8 (wz (ac_fr F + 192))].
Proof.
  intros rc F m PSL. destruct (slots9 F m PSL) as [R _].
  change [C8 (wz (ac_fr F + 176)); C8 (wz (ac_fr F + 192))] with ([C8 (wz (ac_fr F + 176))] ++ [C8 (wz (ac_fr F + 192))]) in R.
  apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m _ _ _)) in R. destruct R as [R1 R2].
  change (Z.of_nat (cells_size [C8 (wz (ac_fr F + 176))])) with 8 in R2. replace (ac_s1 F + 184 + 8) with (ac_s1 F + 192) in R2 by lia.
  split; [exact R1| exact R2].
Qed.

(** handle-table updates (my U_A09_proof.set_nthN_twice / nthN_set_nthN_same,    , over any element type) *)
Lemma set_nthN_twiceA : forall {A} n (l : list A) a b, set_nthN n (set_nthN n l a) b = set_nthN n l b.
Proof.
  intros A n l a b. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nthN_set_nth.
  revert l. induction (N.to_nat n) as [|k IH]; intros [|x l]; cbn; try reflexivity. rewrite IH. reflexivity.
Qed.
Lemma nthN_set_nthN_sameA : forall {A} n (l : list A) v d, (N.to_nat n < length l)%nat -> nthN n (set_nthN n l v) d = v.
Proof.
  intros A n l v d H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nthN_set_nth.
  revert l H. induction (N.to_nat n) as [|k IH]; intros [|x l] H; cbn in *; try lia; [reflexivity| apply IH; lia].
Qed.
(** a slot re-filed with its own entry is the same list *)
Lemma set_nthN_sameA : forall {A} n (l : list A) d, (N.to_nat n < length l)%nat -> set_nthN n l (nthN n l d) = l.
Proof.
  intros A n l d H. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nthN_set_nth, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth.
  revert l H. induction (N.to_nat n) as [|k IH]; intros [|x l] H; cbn in *; try lia; [reflexivity| rewrite IH by lia; reflexivity].
Qed.
Lemma sd_h_set_twiceA : forall (d : DS) slot e1 e2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e1))
    (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e1))) e2)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e2).
Proof. intros d slot e1 e2. destruct d. cbn. rewrite set_nthN_twiceA. reflexivity. Qed.
Lemma d_h_sd_hA : forall (d : DS) h, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d h) = h.
Proof. intros d h. destruct d. reflexivity. Qed.
Lemma sd_h_same9 : forall (d : DS) slot e, (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d))%nat ->
  nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = e ->
  d = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e).
Proof. intros d slot e L E. rewrite <- E, set_nthN_sameA by exact L. destruct d. reflexivity. Qed.

(** deflatePending's refusal leaves both outputs 0 *)
Lemma pend14_errA : forall ds rcv p b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  rcv = Z_STREAM_ERROR -> p = 0 /\ b = 0.
Proof.
  intros ds rcv p b E R. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  destruct (negb _); injection E as <- <- <-; unfold Z_STREAM_ERROR, Z_BUF_ERROR, Z_OK in R; discriminate R.
Qed.
Lemma pend14_cellA : forall ds rcv p b, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then wz 0 else wz p) = wz p /\ (if rcv =? Z_STREAM_ERROR then wz 0 else wz b) = wz b.
Proof.
  intros ds rcv p b E. destruct (Z.eqb_spec rcv Z_STREAM_ERROR) as [R|R]; [| split; reflexivity].
  destruct (pend14_errA ds rcv p b E R) as [-> ->]. split; reflexivity.
Qed.

(** an unpoisoned 4-byte local (shadow byte 4) is addressable for 4 bytes *)
Lemma shz4_ofA : forall (m : mem) P, 0 <= P -> P mod 8 = 0 ->
  rw_cells psegs m (SHO P) [C1 (Z_to_bv 8 4)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz psegs m P 4.
Proof.
  intros m P H0 H8 C. exists 4. split; [right; split; [lia| Z.div_mod_to_equations; lia]|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz_bytes.
  assert (N1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz P 4 = 1%nat).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    replace ((P + 4 - 1) / 8 - P / 8 + 1) with 1 by (Z.div_mod_to_equations; lia). reflexivity. }
  rewrite N1. cbn [Nat.pred repeat app]. destruct C as [[_ B] _]. exact B.
Qed.

(** fr9 across a step that keeps every frame address but pend360.i / pbits.i, and gives those two cells anew *)
Lemma fr9_keepPP : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) hw pe pb pe' pb' b22 b24,
  actx_okA F -> ac_s1 F = ac_sp F ->
  (forall x, 0 <= x < 2^64 -> fr9_rng F x -> ~ (ac_fr F + 176 <= x < ac_fr F + 180) -> ~ (ac_fr F + 192 <= x < ac_fr F + 196) ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
     /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
  fr9 F m hw pe pb b22 b24 -> rw_cells psegs m' (ac_fr F + 176) [C4 pe'] -> rw_cells psegs m' (ac_fr F + 192) [C4 pb'] ->
  fr9 F m' hw pe' pb' b22 b24.
Proof.
  intros rc F m m' hw pe pb pe' pb' b22 b24 AOK S1 K (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24) PE' PB'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. pose proof (L9.sho8 (ac_s1 F + 504) ltac:(lia)) as SH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF, SH.
  assert (DB : 0 <= ac_s1 F / 8 < 2^44 /\ 0 <= ac_fr F / 8 < 2^44) by (clear - S0 S47 F0 F47; Z.div_mod_to_equations; lia).
  pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
  assert (RK : forall A cs, rw_cells psegs m A cs ->
               (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x
                          /\ ~ (ac_fr F + 176 <= x < ac_fr F + 180) /\ ~ (ac_fr F + 192 <= x < ac_fr F + 196)) -> rw_cells psegs m' A cs).
  { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
    intros x Hx. destruct (R x Hx) as (XB & XR & N1 & N2). destruct (K x XB XR N1 N2) as [E W].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
  split; [eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia| lia| lia]|].
  split.
  { eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. apply K; [exact Hx| left; exact R| |];
      apply f9_rng_lin in R; clear - R DJ EF ES S0 S47 F0 F47 SHI AFr'; lia. }
  split; [eapply RK; [exact HN|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng; split; [lia| split; [right; right; left; lia| lia]]|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
  assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
    by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
  split.
  { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
    apply (proj1 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia))). }
  split.
  { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
    apply (proj2 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia))). }
  split; [exact PE'|]. split; [exact PB'|].
  split; [eapply RK; [exact C22|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng;
          split; [clear - Hx SF DB; lia| split; [do 6 right; left; lia| clear - Hx SF DB AFr' F47; Z.div_mod_to_equations; lia]]|].
  eapply RK; [exact C24|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng;
    split; [clear - Hx SF DB; lia| split; [do 7 right; lia| clear - Hx SF DB AFr' F47; Z.div_mod_to_equations; lia]].
Qed.

(** fr9 across a step that keeps every frame address but pend360.i / pbits.i and their shadow bytes, and gives those four anew
    (au9_s4's stores) *)
Lemma fr9_keep4 : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) hw pe pb pe' pb' b22 b24 b22' b24',
  actx_okA F -> ac_s1 F = ac_sp F ->
  (forall x, 0 <= x < 2^64 -> fr9_rng F x -> ~ (ac_fr F + 176 <= x < ac_fr F + 180) -> ~ (ac_fr F + 192 <= x < ac_fr F + 196) ->
     x <> SHO (ac_fr F) + 22 -> x <> SHO (ac_fr F) + 24 ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
     /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
  fr9 F m hw pe pb b22 b24 -> rw_cells psegs m' (ac_fr F + 176) [C4 pe'] -> rw_cells psegs m' (ac_fr F + 192) [C4 pb'] ->
  rw_cells psegs m' (SHO (ac_fr F) + 22) [C1 b22'] -> rw_cells psegs m' (SHO (ac_fr F) + 24) [C1 b24'] ->
  fr9 F m' hw pe' pb' b22' b24'.
Proof.
  intros rc F m m' hw pe pb pe' pb' b22 b24 b22' b24' AOK S1 K (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24) PE' PB' C22' C24'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. pose proof (L9.sho8 (ac_s1 F + 504) ltac:(lia)) as SH.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF, SH.
  assert (DB : 0 <= ac_s1 F / 8 < 2^44 /\ 0 <= ac_fr F / 8 < 2^44) by (clear - S0 S47 F0 F47; Z.div_mod_to_equations; lia).
  pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
  assert (RK : forall A cs, rw_cells psegs m A cs ->
               (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x
                          /\ ~ (ac_fr F + 176 <= x < ac_fr F + 180) /\ ~ (ac_fr F + 192 <= x < ac_fr F + 196)
                          /\ x <> SHO (ac_fr F) + 22 /\ x <> SHO (ac_fr F) + 24) -> rw_cells psegs m' A cs).
  { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
    intros x Hx. destruct (R x Hx) as (XB & XR & N1 & N2 & N3 & N4). destruct (K x XB XR N1 N2 N3 N4) as [E W].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
  split.
  { eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia| lia| lia| |];
      rewrite SF; clear - Hx SHI F0 F47; Z.div_mod_to_equations; lia. }
  split.
  { eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. apply K; [exact Hx| left; exact R| | | |];
      apply f9_rng_lin in R; rewrite ?SF; clear - R DJ EF ES S0 S47 F0 F47 SHI AFr'; lia. }
  split.
  { eapply RK; [exact HN|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng.
    split; [lia| split; [right; right; left; lia| ]]. rewrite SF. clear - Hx DJ SHI F0 F47. Z.div_mod_to_equations. lia. }
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
  assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
    by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
  split.
  { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
    apply (proj1 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia))). }
  split.
  { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
    apply (proj2 (K x ltac:(clear - Hx SH DB; lia) ltac:(unfold fr9_rng; right; right; right; left; clear - Hx; lia)
                    ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia) ltac:(clear - Hx SH DB DJ AFr' SHI S47; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia)
                    ltac:(rewrite SF; clear - Hx SH DB DJ S0 F0; Z.div_mod_to_equations; lia))). }
  split; [exact PE'|]. split; [exact PB'|]. split; [exact C22'| exact C24'].
Qed.

(** a site's stack room below sp, from the arm's zero-shadow window (as AU_A21_proof) *)
Lemma stk9_shz0 : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m : mem) n, actx_okA F ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) ARM_STACK_A -> 0 < n <= ARM_STACK_A -> n mod 8 = 0 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) n.
Proof.
  intros rc F m n AOK H N1 N8. pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub _ _ (ac_sp F - ARM_STACK_A) ARM_STACK_A);
    [| | | | | exact H]; unfold ARM_STACK_A in *; lia.
Qed.

(** target_run's fake frame and all shadow lie below the stack floor ac_lo (the frame is a fake block, below ATOP) *)
Lemma fr9_lo : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F, actx_okA F ->
  ac_fr F + 1568 <= ac_lo F /\ 2^45 <= ac_lo F.
Proof.
  intros rc F AOK.
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
  destruct VFK as (cf & INF & VSZ). pose proof (FKA _ INF) as BK.
  cbn [AB.ab_addr AB.ab_size] in BK. unfold AB.ablk, AB.KLS, AB.AIMG_HI in BK.
  assert (FS : 2048 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize cf)
    by (apply AM.fk_fsize_2048; unfold A_V_OFF, A_V_SIZE in VSZ; lia).
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rc) as AR.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
  assert (IMG0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi) by (unfold Z.le; vm_compute; discriminate).
  destruct BK as [[B1 B2]|[B1 B2]]; split; lia.
Qed.

(** fr9 across a call that munches pend360.i, pbits.i and the stack below sp (deflatePending's munch), the two cells anew *)
Lemma fr9_munchPP : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) hw pe pb pe' pb' b22 b24,
  actx_okA F -> ac_s1 F = ac_sp F ->
  munch [(ac_fr F + 176, ac_fr F + 176 + 4); (ac_fr F + 192, ac_fr F + 192 + 4); (ac_lo F, ac_sp F)] m m' -> wmono psegs m m' ->
  fr9 F m hw pe pb b22 b24 -> rw_cells psegs m' (ac_fr F + 176) [C4 pe'] -> rw_cells psegs m' (ac_fr F + 192) [C4 pb'] ->
  fr9 F m' hw pe' pb' b22 b24.
Proof.
  intros rc F m m' hw pe pb pe' pb' b22 b24 AOK S1 MU WM H PE' PB'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  destruct (fr9_lo F AOK) as [LF LS].
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF.
  assert (SH5 : SHO (ac_s1 F + 504) = ac_s1 F / 8 + 63 + 2147450880).
  { rewrite L9.sho8 by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
    replace ((ac_s1 F + 504) / 8) with (ac_s1 F / 8 + 63) by (rewrite <- Z.div_add by lia; f_equal; lia). reflexivity. }
  eapply fr9_keepPP; [exact AOK| exact S1| | exact H| exact PE'| exact PB'].
  intros x Hx R N1 N2. apply (keep_of_munch9 _ m m' x MU WM Hx). cbn [outside].
  split; [lia| split; [lia| split; [| exact I]]].
  unfold fr9_rng in R. destruct R as [R|R].
  - apply f9_rng_lin in R. clear - R DJ EF ES S0 S47 F0 F47 LF LS S1. lia.
  - rewrite SH5, SF in R. clear - R DJ EF ES S0 S47 F0 F47 LF LS S1. lia.
Qed.

(** two frames make an arm frame (AU_A21_lib.arm_frame_mfA2 with any K1 + K2 <= 64) *)
Lemma arm_frame_mfA9 : forall (d d1 d4 : DS) K1 K2, KS.mfA K1 d d1 -> KS.mfA K2 d1 d4 -> 0 <= K1 -> 0 <= K2 -> K1 + K2 <= 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d4.
Proof.
  intros d d1 d4 K1 K2 A B H1 H2 H3. destruct A, B.
  constructor; try congruence;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX; try lia.
  - destruct mfa_out as [n1 E1], mfa_out0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
  - destruct mfa_arena as [n1 E1], mfa_arena0 as [n2 E2]. exists (n2 ++ n1). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** one frame makes an arm frame *)
Lemma arm_frame_mfA9s : forall (d d1 : DS) K, KS.mfA K d d1 -> 0 <= K <= 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d1.
Proof.
  intros d d1 K A HK. destruct A.
  constructor; try congruence;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_TICKS_MAX; try lia; try assumption.
Qed.

(** a word literal modulo 2^64 (AU_A13_proof.wz_mod64A,    ) *)
Lemma wz_mod64_9 : forall z, Z_to_bv 64 z = Z_to_bv 64 (z mod 2^64).
Proof. intros z. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Zmod_mod. reflexivity. Qed.

(** n with DEF_USED cleared stays a u64 (AU_A13_proof's N4R,    ) *)
Lemma land_not_used9 : forall n, 0 <= n < 2^64 -> 0 <= Z.land n (Z.lnot DEF_USED) < 2^64.
Proof.
  intros n HN. change (Z.lnot DEF_USED) with (-257).
  assert (E : Z.land n (-257) = Z.land n (-257) mod 2^64).
  { rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc, (Z.land_comm (-257) (Z.ones 64)), Z.land_assoc.
    rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
  rewrite E. apply Z.mod_pos_bound. lia.
Qed.

(** a 4-byte chunk as a C4 word (my U_A09_proof.junk4_C4 / cb4_c4,    ) *)
Lemma junk4_C4A : forall bs : list byte, length bs = 4%nat ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes [C4 (Z_to_bv 64 (bytes_le_to_Z bs))] = bs.
Proof.
  intros bs L. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app].
  rewrite app_nil_r. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.le4.
  assert (R : 0 <= bytes_le_to_Z bs < 2^64).
  { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.bytes_le_to_Z_nonneg bs) as N.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_le_to_Z_le_val in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.le_val_range (map bv_unsigned bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.bytes_ok_map bs)) as R.
    rewrite length_map, L in R. cbn in R. lia. }
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. rewrite <- L. apply LinuxProcessSemantics.Common.AsanPlanSound2.Z_to_le_bytes_to_Z.
Qed.
Lemma cb4_c4A : forall (m : mem) A (bs : list byte), rw_cells psegs m A [CB 4 bs] -> rw_cells psegs m A [C4 (Z_to_bv 64 (bytes_le_to_Z bs))].
Proof.
  intros m A bs H.
  assert (L : length bs = 4%nat) by (destruct H as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Stdio_pure.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  rewrite (junk4_C4A bs L). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app].
  rewrite app_nil_r. reflexivity.
Qed.

(** an empty cell list (AU_A02_proof.rw_cells_nilA,    ) *)
Lemma rw_cells_nil9 : forall (m : mem) A, 0 <= A <= 2^64 -> rw_cells psegs m A [].
Proof. intros m A HA. unfold rw_cells. repeat split; cbn; try lia; intros; cbn in *; lia. Qed.

(** a site's stack room from the arm's (AU_A13_proof.stk_room_subA,    ) *)
Lemma stk_room_sub9 {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall (m : word -> option byte) sp STK STK',
  0 < STK' <= STK -> STK <= sp -> sp <= 2^60 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m sp STK'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m sp STK'.
Proof.
  intros m sp STK STK' H1 H2 H3 Z0 W0.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw in *.
  split; [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact Z0]
         | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shw_sub psegs); [| | | | | exact W0]]; lia.
Qed.

(** deflateInit2_'s failure-tail frees among the unwinder traces (AU_A13_proof.d2w_free_inA,    ) *)
Lemma d2w_free_in9 {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} : forall L, atraces_okA L ->
  Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L))
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
Proof.
  intros L H. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.AKitDefs.D2W_FREE_RAS.
  repeat apply Forall_cons; try apply Forall_nil; cbv beta; apply (atraces_inA L _ H); unfold ATRACES_A;
    repeat (first [left; reflexivity| right]).
Qed.

(** the allocation-phase invariant at a model state with no new block and no own frame (AU_A02_proof.ax8A_entry with the
    cursor fact in place of arm_room,    ) *)
Lemma ax8A_entry9 : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} librep hp AI glob_shzA F RNG (d : DS) s m c LA LBL errv,
  actx_siteA F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
  AM.MemInvAo librep hp AI glob_shzA F RNG d s m c LA LBL errv ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A librep hp AI glob_shzA F RNG m d d LA LBL (pws c) (ac_sp F) [] 0 d s m c [] errv.
Proof.
  intros rc librep hp AI glob_shzA F RNG d s m c LA LBL errv AOK PC DI MO.
  pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
  pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
  pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_lo rc) as AL.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A. cbn [app].
  split; [exact MO|].
  split; [apply rw_cells_nil9; unfold ARM_STACK_A in *; lia|].
  split; [cbn; lia|].
  split; [unfold ARM_STACK_A in *; lia|].
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.presFA_refl|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.mfA_refl; exact PC|].
  split; [exact DI|]. split; [reflexivity|].
  split; [exact LR| eapply AM.arena_chain_blocks_ofA; exact CH].
Qed.

(** fr9 across a step that keeps every frame address but the hn word and its shadow byte, the hn word anew (the walk's
    hn := 0, want_def's *hn = n) *)
Lemma fr9_keepH : forall {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} F (m m' : mem) pe pb b22 b24 hw',
  actx_okA F -> ac_s1 F = ac_sp F ->
  (forall x, 0 <= x < 2^64 -> fr9_rng F x -> ~ (ac_s1 F + 504 <= x < ac_s1 F + 512) -> x <> SHO (ac_s1 F + 504) ->
     m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
     /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None -> wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)) ->
  m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) ->
  (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) <> None ->
   wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (SHO (ac_s1 F + 504))) <> None) ->
  pslotsA F m -> L9.f9 F m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + 504) 8 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + 504) 8 ->
  rw_cells psegs m (ac_fr F + 176) [C4 pe] -> rw_cells psegs m (ac_fr F + 192) [C4 pb] ->
  rw_cells psegs m (SHO (ac_fr F) + 22) [C1 b22] -> rw_cells psegs m (SHO (ac_fr F) + 24) [C1 b24] ->
  rw_cells psegs m' (ac_s1 F + 504) [C8 hw'] -> fr9 F m' hw' pe pb b22 b24.
Proof.
  intros rc F m m' pe pb b22 b24 hw' AOK S1 K KS1 KS2 PSL F9 ZH WH PE PB C22 C24 HN'.
  destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
  assert (EF : ac_fr F = 8 * (ac_fr F / 8)) by (clear - F32; Z.div_mod_to_equations; lia).
  assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
  pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF.
  assert (SH5 : SHO (ac_s1 F + 504) = ac_s1 F / 8 + 63 + 2147450880).
  { rewrite L9.sho8 by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
    replace ((ac_s1 F + 504) / 8) with (ac_s1 F / 8 + 63) by (rewrite <- Z.div_add by lia; f_equal; lia). reflexivity. }
  pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
  assert (RK : forall A cs, rw_cells psegs m A cs ->
               (forall x, A <= x < A + Z.of_nat (cells_size cs) -> 0 <= x < 2^64 /\ fr9_rng F x
                          /\ ~ (ac_s1 F + 504 <= x < ac_s1 F + 512) /\ x <> SHO (ac_s1 F + 504)) -> rw_cells psegs m' A cs).
  { intros A cs H R. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rw_cells_keep; [exact H|].
    intros x Hx. destruct (R x Hx) as (XB & XR & N1 & N2). destruct (K x XB XR N1 N2) as [E W].
    split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd; rewrite E; reflexivity| exact W]. }
  split.
  { eapply pslots9_keep; [lia| lia| | exact PSL]; intros x Hx; apply K; [lia| unfold fr9_rng; right; left; lia| lia|].
    rewrite SH5. clear - Hx SHI ES S0 S47. lia. }
  split.
  { eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. apply K; [exact Hx| left; exact R| |];
      apply f9_rng_lin in R; rewrite ?SH5; clear - R DJ EF ES S0 S47 F0 F47 SHI AFr'; lia. }
  split; [exact HN'|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in ZH, WH |- *.
  assert (N1 : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (ac_s1 F + 504) 8) = 1)
    by (rewrite L9.nshz8 by (clear - S32; lia); reflexivity).
  split.
  { eapply L9.bytes_at_keep9; [| exact ZH]; rewrite repeat_length, N1. intros x Hx.
    replace x with (SHO (ac_s1 F + 504)) by lia. exact KS1. }
  split.
  { eapply L9.wr_at_keep9; [| exact WH]; rewrite N1. intros x Hx.
    replace x with (SHO (ac_s1 F + 504)) by lia. exact KS2. }
  split.
  { eapply RK; [exact PE|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng.
    split; [lia| split; [do 4 right; left; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia. }
  split.
  { eapply RK; [exact PB|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng.
    split; [lia| split; [do 5 right; left; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia. }
  split.
  { eapply RK; [exact C22|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng. rewrite SF in Hx |- *.
    split; [clear - Hx EF F0 F47; lia| split; [do 6 right; left; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia. }
  eapply RK; [exact C24|]; cbn [cells_size csize Nat.add]; intros x Hx; unfold fr9_rng. rewrite SF in Hx |- *.
  split; [clear - Hx EF F0 F47; lia| split; [do 7 right; lia| ]]. rewrite SH5. clear - Hx DJ ES EF S0 S47 F0 F47 SHI AFr'. lia.
Qed.

(** a re-filed slot keeps the model frame (mfA reads no handle) *)
Lemma mfA_sd_h9 : forall K (d d1 : DS) h, KS.mfA K d d1 -> KS.mfA K d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d1 h).
Proof. intros K d d1 h A. destruct A. destruct d1. constructor; cbn in *; assumption. Qed.

(** a word's / a sign-extended word's low 32 bits (my U_A09_proof.lit_i32 / sx32_lit32,    ) *)
Lemma lit_i32A : forall i, bv_unsigned (Z_to_bv 64 i) mod 2^32 = i mod 2^32.
Proof. intros i. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia. Qed.
Lemma sx32_lit32A : forall p, bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32 (Z_to_bv 64 p)) mod 2^32 = p mod 2^32.
Proof.
  intros p. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.sx32. rewrite lit_i32A. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^32) with 4294967296. Z.div_mod_to_equations. lia.
Qed.

(* ===================================================================== *)
(** ** the arm's stages, over the free librep / hp (the row file takes the instance) *)
(* ===================================================================== *)
Section Stages9.
  Context {rcT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the laws (sites/au/acct_post_r2's shapes = A_minvA's / A1_fkwA's Section hypotheses, word for word) *)
  Hypothesis LR_FRAME : ACP.lr_frame_lawA librep.
  Hypothesis LR_VM : ACP.lr_vm_lawA librep.
  Hypothesis GS_FRAME : ACP.gs_frame_lawA AI glob_shzA.
  Hypothesis ACI_FILE : ACP.aci_file_factA AI.
  Hypothesis ACI_BUF : ACP.aci_buf_factA AI.
  Hypothesis ACI_DSLC : exists iv, In iv CI /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A
                                     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4 <= snd iv.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis ACI_AUXV : exists iv, In iv CI /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL
                                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis ACI_SSP : exists iv, In iv CI /\ fst iv <= AddrAU.d___stack_chk_guard /\ AddrAU.d___stack_chk_guard + 8 <= snd iv.
  Hypothesis ACI_BUFH : exists iv, In iv CI /\ fst iv <= AddrAU.d_ofl_lock /\ (addr! (AddrAU.d_stdin__buf + 0x20)) <= snd iv.
  Hypothesis ACI_RSEG : exists iv, In iv CI /\ fst iv <= AddrAU.seg0_lo /\ (AddrAU.seg0_hi + 0x1000) <= snd iv.
  (** the accounting tail's rc-clamp entry (sites/au/acct_post_r2) *)
  Hypothesis acct_post_clamp_r2A : ACP.acct_post_clamp_r2A_stmt librep hp AI glob_shzA.

  (** STAGE X: +0xfa0 re-poisons pend360.i / pbits.i, reloads s5 and s6, and enters the tail's clamp with s4 = rcz *)
  Lemma au9X : forall F RNG (d d4 : DS) (m0 m : mem) s c rcz (b22 b24 : byte) (hw pe pb : word)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    0 <= rcz < 2^64 ->
    MemInvAc librep hp AI glob_shzA F RNG d4 s m c -> pslotsA F m -> L9.f9 F m ->
    rw_cells psegs m (ac_s1 F + 504) [C8 hw] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 psegs m (ac_s1 F + 504) 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m (ac_s1 F + 504) 8 ->
    rw_cells psegs m (ac_fr F + 176) [C4 pe] -> rw_cells psegs m (ac_fr F + 192) [C4 pb] ->
    rw_cells psegs m (SHO (ac_fr F) + 22) [C1 b22] -> rw_cells psegs m (SHO (ac_fr F) + 24) [C1 b24] ->
    presFA AI F (winArmA F) m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d4 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_frame d d4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG (ACP.acct_goalA librep hp AI glob_shzA F RNG 9 d d4 m0 s (Z.min rcz 2) s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR ra (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
              a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz rcz) s5 s6 (wz (SHO (ac_fr F))) (wz 1) (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_XPOIS) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG d d4 m0 m s c rcz b22 b24 hw pe pb ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP NOK NLE NSK RCZ MC PSL F9 HN ZH WH PE PB C22 C24 PRA DI AF FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    assert (AFr' := AFr). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
    destruct (slots9 F m PSL) as [_ SL368].
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d4 s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & _ & FFRS).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof (W9.sh_apartA (ac_fr F) (ac_s1 F) 536 22 AFr F8 AS ltac:(lia)) as P22.
    pose proof (W9.sh_apartA (ac_fr F) (ac_s1 F) 536 24 AFr F8 AS ltac:(lia)) as P24.
    pose proof (W9.sh_apartA (ac_fr F) (ac_fr F) 1568 22 AFr F8 AFr ltac:(lia)) as Q22.
    pose proof (W9.sh_apartA (ac_fr F) (ac_fr F) 1568 24 AFr F8 AFr ltac:(lia)) as Q24.
    assert (ESB : SHO (ac_fr F) = Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by reflexivity.
    rewrite ESB in C22, C24 |- *.
    (* ==== the walk: +0xfa0 .. +0x343c (au9_x) ==== *)
    eapply (W9.au9_x FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m b22 b24 (ac_fr F + 160));
      [ exact AFr | exact F8 | exact AS | exact MI | exact C22 | exact C24 | exact SL368
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| rewrite ESB; lia| rewrite ESB; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | ].
    intros m' MU WM MI' C22' C24'.
    rewrite AU9_ACCT_clamp.
    (* ==== the shadow stores: the opened invariant and the arm-level preservation (A1_fkwA.minvo_bandA) ==== *)
    assert (FW : FK.band_ivsA F [(Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22,
                                  Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23);
                                 (Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24,
                                  Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25)]).
    { unfold FK.band_ivsA. rewrite ESB.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| right; split; lia]). }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG d4 s m m' c LA LBL errv _ AOKs MO MU WM MI' FW)
      as (MO' & PR').
    assert (KP : forall x, 0 <= x < 2^64 ->
                 (x < Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22
                  \/ Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23 <= x) ->
                 (x < Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24
                  \/ Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25 <= x) ->
                 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x)
                 /\ (wview psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None ->
                     wview psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa x) <> None)).
    { intros x Hx H1 H2. apply (keep_of_munch9 _ m m' x MU WM Hx). cbn [outside]. split; [lia| split; [lia| exact I]]. }
    (* ==== the tail: the rc clamp at +0x35e4 (acct_post_clamp_r2A) ==== *)
    apply (acct_post_clamp_r2A LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F RNG 9%N d d4 m0 m' s c rcz
             ra t0 t1 t2 s0 (wz (-8)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz 9) t3 t4 t5 t6 FR fc RCZ).
    unfold ACP.acct_preA.
    split; [exact AOK|]. split; [exact S1|]. split; [exact TOP|]. split; [exact FP|].
    split; [exact NOK|]. split; [exact NLE|]. split; [exact NSK|]. split; [lia|]. split; [cbn; lia|].
    split; [apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d4 s m' c)); exists LA, LBL, errv; exact MO'|].
    split.
    { eapply pslots9_keep; [lia| lia| | exact PSL]. intros x Hx. apply KP; lia. }
    split.
    { eapply (L9.pscr9_join F m' hw pe pb); try lia.
      - eapply L9.f9_keep; [lia| lia| lia| lia| lia| lia| | exact F9]. intros x Hx R. unfold L9.f9_rng in R.
        rewrite !L9.sho8 in R by lia. apply KP; [exact Hx| |];
          rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *;
          clear - R DJ S32 F32 S0 S47 F0 F47 SHI AFr'; Z.div_mod_to_equations; lia.
      - eapply rw_cells_transport; [exact HN| exact MU| exact WM| cbn; lia].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro in *.
        eapply bytes_at_transport; [exact ZH| exact MU|]. rewrite repeat_length. rewrite L9.nshz8n by lia. cbn.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *.
        rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - DJ S32 F32 S0 S47 F0 F47. Z.div_mod_to_equations. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *. eapply wr_at_transport; [exact WH| exact WM].
      - eapply rw_cells_transport; [exact PE| exact MU| exact WM| cbn; lia].
      - eapply rw_cells_transport; [exact PB| exact MU| exact WM| cbn; lia].
      - rewrite ESB. exact C22'.
      - rewrite ESB. exact C24'. }
    split; [exact (FA.presFA_trans AI F (winArmA F) m0 m m' PRA PR')|].
    split; [exact DI|]. split; [exact AF| exact FRM].
  Qed.

  (** the arm's continuation after its model op returns (p = (rc, d4)): the accounting tail's walk to the join *)
  Definition QA9 (F : actxA) (RNG0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (m0 : mem) (s0 : word)
      : Z * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop :=
    fun p s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG'
      (fun ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG'
                   /\ arm_postA librep hp AI glob_shzA F 9 d m0 (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
                        (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 9) (fst p) (snd p)) s' RNG' ms'') ms'.

  Hypothesis note_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_siteA_r2_stmt librep hp AI glob_shzA.

  (** STAGE N: +0xf74 (back from the second deflatePending): the note's arguments, dsl_note, snez, then stage X *)
  Lemma au9N : forall F RNG0 RNG (d dp : DS) (m0 m : mem) s c (pv pend pbits bits value rc K : Z) (hw : word)
      (x1 t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dp s m c ->
    fr9 F m hw (wz pend) (wz pbits) (Z_to_bv 8 4) (Z_to_bv 8 4) ->
    presFA AI F (winArmA F) m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dp -> KS.mfA K d dp -> 0 <= K <= 63 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> -2^31 <= rc < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= pbits < 2^31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA bits value rc pend pbits))
         (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc)) dp) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
              a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz bits) (wz value) (wz rc) (wz (ac_fr F + 192)) (wz (SHO (ac_fr F))) (wz (ac_fr F + 176))
              (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_RET_PEND2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dp m0 m s c pv pend pbits bits value rc K hw x1 t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC FR9 PRA DI MF KR FRM BR VR RCR PDR PBR.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF23 & ATR).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    pose proof (KS.mfa_out_bytes _ _ _ MF) as OB. pose proof (KS.mfa_pc _ _ _ MF) as PCB. pose proof (KS.mfa_fe _ _ _ MF) as FEE.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_NOTES_MAX in ROB.
    set (line := M9.dprime_lineA bits value rc pend pbits).
    pose proof (M9.dprime_lineA_len bits value rc pend pbits) as LL. fold line in LL.
    (* ==== +0xf74: pend, pbits, the format, dsl_note's arguments (au9_s9) ==== *)
    eapply FA.implMDA_walk.
    { intros P HP. eapply (W9.au9_s9 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) P RNG m pend pbits (wz bits) (wz value) (wz rc));
        [ exact AFr | exact PDR | exact PBR | exact PE | exact PB
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
        | exact HP ]. }
    (* ==== the note (note_siteA_r2) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_bind.
    { eapply (note_siteA_r2 F RNG dp s m c OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_zfmts.ZF_def_prime_bits line
                [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i bits; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i value;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i rc; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_u pend;
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.PrintfL.Printf_model.PA_i pbits]
                W9.AU9_FMT (ac_sp F) []).
      - exact AOKs.
      - exact FP.
      - exact MC.
      - exact SMF0.
      - exact SMF3.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.NOTE_STACK_A, ARM_STACK_A. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [List.length Z.of_nat]. lia.
      - clear - A32. Z.div_mod_to_equations. lia.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u64s]. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at_nil. lia.
      - exact M9.fmt_static_dprimeA.
      - cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.args_staticA app
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.arg_staticA].
        split; [split; [exact BR| apply lit_i32A]|]. split; [split; [exact VR| apply lit_i32A]|].
        split; [split; [exact RCR| apply lit_i32A]|].
        split; [split; [exact PDR| rewrite sx32_lit32A; apply Z.mod_small; exact PDR]|].
        split; [split; [exact PBR| apply sx32_lit32A]| exact I].
      - apply M9.dprime_lineA_renders; assumption.
      - apply M9.fp_calls_dprimeA.
      - exact LL.
      - apply M9.dprime_lineA_bytes.
      - lia.
      - exact FRM. }
    cbv beta. intros [[] d4] st3 RNG3 ms3 [FPK3 PO3].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.note_postA in PO3.
    destruct PO3 as (r0 & r1 & r2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & r3 & r4 & r5 & r6 & FR3 & fc3 & m3
                     & -> & FRM3 & Ed3 & MC3 & PR3 & MU3 & WM3 & KP3).
    cbn [snd] in Ed3. subst d4. cbn [snd] in MC3.
    (* ==== ret (rc_okZ rc) ==== *)
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold QA9. cbn [fst snd].
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_NOTE) by (unfold W9.AU9_RET_NOTE; cbn; lia).
    (* ==== +0xf98: snez s4,s5 ; li s8,1 (au9_s10), then stage X ==== *)
    eapply (W9.au9_s10 FR3 fc3).
    rewrite (M9.snez_rcA rc RCR).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc) with (Z.min (if rc =? 0 then 0 else 1) 2)
      by (rewrite <- M9.rc_ok9A; destruct (rc =? 0); reflexivity).
    pose proof (AFpZoneA.fpA_fpk_minvc AI librep hp glob_shzA F RNG RNG3 RNG3 _ st3 m3 _ AOKs MC3 FPK3 FP) as FP3.
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono psegs RNG3
             (ACP.acct_goalA librep hp AI glob_shzA F RNG3 9 d
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.note_siteA_r2.vnote_dA true line dp) m0 st3
                (Z.min (if rc =? 0 then 0 else 1) 2) s0)).
    2: { intros ms'' H''. split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ FPK FPK3)| exact H'']. }
    pose proof (fr9_presVA AI F m m3 _ _ _ _ _ AOK S1 PR3 FR9) as (PSL3 & F93 & HN3 & ZH3 & WH3 & PE3 & PB3 & C223 & C243).
    eapply (au9X F RNG3 d _ m0 m3 st3 _ (if rc =? 0 then 0 else 1)); try eassumption.
    - destruct (rc =? 0); lia.
    - eapply FA.presFA_trans; [exact PRA|]. eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR3].
    - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_dinv; [lia| lia| exact DI].
    - eapply (arm_frame_mfA9 d dp _ K 1); [exact MF| apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A21_lib.vnote_dA_mf; lia| lia| lia| lia].
  Qed.

  Hypothesis deflatePrime_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePrime_siteO_r2.deflatePrime_siteO_r2_stmt librep hp AI glob_shzA.
  Hypothesis deflatePending_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.deflatePending_siteO_r2_stmt librep hp AI glob_shzA.
  (** ed.2 (                  ):          's FKSHW, word for word (Sp/A1_callA; as Sp/A_fkbandA's Section hypothesis): the
      fake region's shadow is writable under the heap. deflatePending_siteO_r2 ed.2 asks the locals band's writable shadow at
      both calls; Sp/A_fkbandA.fkband_actxA gives it from this at the call memory (no wmono). Closed at the AU top by
      Sp/A_fkshwI.fkshw_I. *)
  Hypothesis FKSHW : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ).

  (** ed.2: the locals band's writable shadow at a call memory, from the invariant's heap (FKSHW through fkband_actxA) *)
  Lemma band_shw9 : forall F RNG (d : DS) s (m : mem) c, actx_siteA F ->
    MemInvAc librep hp AI glob_shzA F RNG d s m c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
      (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N.
  Proof.
    intros F RNG d s m c AS MC.
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    assert (HP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (AM.LBa F LA LBL) m).
    { unfold AM.LBa. unfold AM.MemInvAo in MO.
      repeat match goal with H : _ /\ _ |- _ => destruct H as [? ?] end. assumption. }
    exact (proj1 (A_fkbandA.fkband_actxA AI FKSHW F RNG _ LA LBL m AS HP)).
  Qed.

  (** STAGE P: the join +0xf1c (bits, value, both outputs zeroed), deflatePrime, the second deflatePending, then stage N; the
      model's hstore of the primed stream at n1 is the machine's re-filed slot *)
  Lemma au9P : forall F RNG0 RNG (d dM dJ : DS) (m0 m : mem) s c (slot : N) (z1 : zstrm) (ds1 ds2 : deflate_state)
      (hn1 b0 b1 b2 rc prc2 pend pbits K : Z) (hw pe pb : word)
      (x1 x10 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dJ s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dJ ->
    fr9 F m hw pe pb (Z_to_bv 8 4) (Z_to_bv 8 4) ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dJ -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N -> (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM))%nat ->
    dJ = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
           (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}) ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds1 = false -> ds_pending ds1 = 0) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds1 = false -> ds_status ds1 = INIT_STATE \/ ds_status ds1 = GZIP_STATE) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds1 (b0 mod 18) (b1 + 256 * b2) = (ds2, rc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2 = (prc2, pend, pbits) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
         (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF (ZO_def z1 ds2) hn1)
         (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rc pend pbits))
            (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc))) dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
              x10 a1 a2 a3 a4 a5 a6 a7 (wz (nthN slot (pws c) 0)) (wz b0) x20 (wz b2) (wz b1) (wz (SHO (ac_fr F))) (wz (ac_fr F + 176))
              (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_JOIN) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM dJ m0 m s c slot z1 ds1 ds2 hn1 b0 b1 b2 rc prc2 pend pbits K hw pe pb
           x1 x10 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC DI FR9 PRA MF KR FRM SLT SLL EJ B0R B1R B2R SCP SCS EPR EPD2.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (slots9b F m PSL) as [_ SL192].
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    (* ==== the model's hstore first (a pure step) ==== *)
    set (e2 := {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |}).
    apply (A_hsiteA.implMDA_run_bind RNG _
             (fun dd => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dd
                               (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dd) e2))));
      [intros st0; reflexivity|].
    cbn [fst snd].
    set (dH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) e2)).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dJ s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AFr as AFr'. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in AFr'.
    pose proof (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_range rcT) as AR.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MIN, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP_MAX in AR.
    pose proof (L9.sho8 (ac_fr F) ltac:(lia)) as SF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in SF.
    (* ==== +0xf1c: the join (au9_s7): bits, value, pend := 0, pbits := 0 ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s7 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (nthN slot (pws c) 0) b0 b1 b2 pe pb);
      [ exact AFr | exact AS | exact DJ | exact B0R | exact B1R | exact B2R | exact MI | exact PE | exact PB | exact SL192
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | ].
    intros m1 MU1 WM1 MI1 PE1 PB1.
    assert (FW1 : FK.band_ivsA F [(ac_fr F + 176, ac_fr F + 180); (ac_fr F + 192, ac_fr F + 196)]).
    { unfold FK.band_ivsA, SF.A_TR_LOCALS, SF.A_TR_LOCALS_N.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; (split; [lia| left; split; lia]). }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG dJ s m m1 c LA LBL errv _ AOKs MO MU1 WM1 MI1 FW1)
      as (MO1 & PR1).
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG dJ s m1 c)
      by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dJ s m1 c)); exists LA, LBL, errv; exact MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & _).
    assert (FR91 : fr9 F m1 hw (wz 0) (wz 0) (Z_to_bv 8 4) (Z_to_bv 8 4)).
    { eapply (fr9_keepPP F m m1 hw pe pb); [exact AOK| exact S1| | exact FR9| exact PE1| exact PB1].
      intros x Hx R N1 N2. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. split; [lia| split; [lia| exact I]]. }
    (* ==== deflatePrime (deflatePrime_siteO_r2) ==== *)
    assert (NJ : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dJ) h_empty
                 = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |})
      by (rewrite EJ, d_h_sd_hA; apply nthN_set_nthN_sameA; exact SLL).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflatePrime_siteO_r2 F RNG dJ s m1 c slot z1 ds1 hn1 (b0 mod 18) (b1 + 256 * b2));
        [ exact AOKs | exact FP | exact MC1 | exact DI | exact SLT | exact NJ
        | pose proof (Z.mod_pos_bound b0 18 ltac:(lia)); lia | lia | exact SCP | exact SCS
        | apply (stk9_shz0 F m1 _ AOK SZ1); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePrime_siteO_r2.PRIME_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_PRIME; vm_compute; reflexivity | exact FRM ]. }
    intros ms2 PO2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePrime_siteO_r2.dprime_postA_r2 in PO2.
    rewrite EPR in PO2. cbv beta iota zeta in PO2.
    destruct PO2 as (u0 & u1 & u2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & u3 & u4 & u5 & u6 & fc2 & m2 & -> & FRM2 & RCR & MC2 & DI2 & PR2).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_PRIME) by (unfold W9.AU9_RET_PRIME; cbn; lia).
    (* the site's re-filed state is the model's hstore state (the slot written twice) *)
    assert (EDP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dJ
                    (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dJ) {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds2); h_n := hn1 |})
                  = dH)
      by (unfold dH; rewrite EJ; apply sd_h_set_twiceA).
    rewrite EDP in MC2, DI2.
    pose proof (fr9_presVA AI F m1 m2 _ _ _ _ _ AOK S1 PR2 FR91) as FR92.
    pose proof FR92 as (_ & _ & _ & _ & _ & PE2 & PB2 & C222 & C242).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dH s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof MO2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ2 & _).
    (* ==== +0xf60: s5 := rc ; the second deflatePending (au9_s8 ; deflatePending_siteO_r2) ==== *)
    eapply (W9.au9_s8 FR fc2 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F)).
    assert (NP : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dH) h_empty = e2)
      by (unfold dH; rewrite d_h_sd_hA; apply nthN_set_nthN_sameA; exact SLL).
    assert (SH22 : SHO (ac_fr F + 176) = SHO (ac_fr F) + 22) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    assert (SH24 : SHO (ac_fr F + 192) = SHO (ac_fr F) + 24) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflatePending_siteO_r2 F RNG dH s m2 c slot z1 ds2 hn1 (ac_fr F + 176) (ac_fr F + 192) (wz 0) (wz 0));
        [ exact AOKs | exact FP | exact MC2 | exact SLT | exact NP
        | lia | lia | lia | lia | clear - F32; Z.div_mod_to_equations; lia | clear - F32; Z.div_mod_to_equations; lia | lia
        | exact PE2 | exact PB2
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH22; exact C222]
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH24; exact C242]
        | exact (band_shw9 F RNG dH s m2 c AOKs MC2)
        | apply (stk9_shz0 F m2 _ AOK SZ2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.PEND_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_PEND2; vm_compute; reflexivity | exact FRM2 ]. }
    intros ms3 PO3. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.dpd_postA_r2 in PO3.
    rewrite EPD2 in PO3. cbv beta iota zeta in PO3.
    destruct PO3 as (v0 & v1 & v2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & v3 & v4 & v5 & v6 & fc3 & m3 & -> & FRM3 & PRCR & PDR & PBR
                     & MC3 & PE3 & PB3 & PR3 & MU3 & WM3).
    destruct (pend14_cellA ds2 prc2 pend pbits EPD2) as [EP EB]. rewrite EP in PE3. rewrite EB in PB3.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_PEND2) by (unfold W9.AU9_RET_PEND2; cbn; lia).
    pose proof (fr9_munchPP F m2 m3 hw (wz 0) (wz 0) (wz pend) (wz pbits) _ _ AOK S1 MU3 WM3 FR92 PE3 PB3) as FR93.
    assert (MFH : KS.mfA K d dH) by (rewrite <- EDP; apply mfA_sd_h9; exact MF).
    eapply (au9N F RNG0 RNG d dH m0 m3 s c (nthN slot (pws c) 0) pend pbits (b0 mod 18) (b1 + 256 * b2) rc K hw);
      try eassumption.
    - eapply FA.presFA_trans; [exact PRA|]. eapply FA.presFA_trans; [exact PR1|].
      eapply FA.presFA_trans; [eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR2]|].
      eapply FA.presFA_widen; [| exact PR3]. intros a Ha. cbv beta in Ha. unfold winArmA, SF.A_TR_LOCALS. do 5 right. lia.
    - pose proof (Z.mod_pos_bound b0 18 ltac:(lia)). lia.
    - lia.
  Qed.

  Hypothesis deflateReset_siteO_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.deflateReset_siteO_r2_stmt librep hp AI glob_shzA.
  Hypothesis hset_siteA_r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_siteA_r2_stmt librep hp AI glob_shzA.
  (** the representation facts the dsl_hset after a Z_OK reset needs, at the free librep / hp; the row discharges them at the
      AU instance: HN_CLEAR by Sp/LibRepDefA.minvc_hn_clearA, FIRST_DEF by librepA's slot_words_apartA / slot_repA (as
      AU_A13_proof.first_defA), LR_HP_SOME by LibRepA.hpA's definition *)
  Hypothesis HN_CLEAR : forall F RNG (d : DS) s (m : mem) c (slot : N) z ds n,
    MemInvAc librep hp AI glob_shzA F RNG d s m c -> (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
    0 <= n < 2^64 -> (ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2.MemInvAcR librep hp AI glob_shzA
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d
         (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) (LRD.def_e_clearA z ds n)))
      F RNG d s m c.
  Hypothesis FIRST_DEF : forall (m : mem) (d : DS) ps LA LBL (slot : N),
    librep m d ps LA LBL -> (slot < 16)%N -> h_p (nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty) <> None ->
    forall j, (j < slot)%N -> h_kind (nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty) = K_DEF ->
    nthN j ps 0 <> nthN slot ps 0.
  Hypothesis LR_HP_SOME : forall (o : zobj) (pv : Z), 0 < pv < 2^64 -> hp (Some o) pv.

  (** STAGE RS: deflateReset at +0xef0 (the slot re-filed at the old n), then rc != 0 -> stage X with s4 = 2 (DSL_SKIP), or
      dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED), +0xf18, and stage P *)
  Lemma au9RS : forall F RNG0 RNG (d dM : DS) (m0 m : mem) s c (slot : N) (z : zstrm) (ds dsr ds2 : deflate_state) (zr : ZRet)
      (hn b0 b1 b2 rc prc2 pend pbits K : Z) (pe pb : word)
      (t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dM s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dM ->
    fr9 F m (wz hn) pe pb (Z_to_bv 8 4) (Z_to_bv 8 4) ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dM -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    0 <= hn < 2^64 -> 0 < nthN slot (pws c) 0 < 2^64 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) = (dsr, zr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m dsr (b0 mod 18) (b1 + 256 * b2) = (ds2, rc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2 = (prc2, pend, pbits) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      ((if negb (zr_rc zr =? Z_OK)
        then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
               (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                  (ZO_def (zr_strm zr) dsr) hn)
               (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP)
        else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
               (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                  (ZO_def (zr_strm zr) ds2) (Z.land hn (Z.lnot DEF_USED)))
               (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rc pend pbits))
                  (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rc))))
       dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR (wz W9.AU9_RET_RESET) (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0
              (wz (ac_s1 F)) (wz (nthN slot (pws c) 0)) a1 a2 a3 a4 a5 a6 a7 (wz (nthN slot (pws c) 0)) (wz b0) (wz 2) (wz b2) (wz b1)
              (wz (SHO (ac_fr F))) (wz (ac_fr F + 176)) (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz AddrAU.f_deflateReset) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM m0 m s c slot z ds dsr ds2 zr hn b0 b1 b2 rc prc2 pend pbits K pe pb
           t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC DI FR9 PRA MF KR FRM SLT NTH HNR PVP B0R B1R B2R ER EPR EPD2.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    assert (SLL : (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM))%nat)
      by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI)); lia).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
    (* ==== deflateReset (deflateReset_siteO_r2): the slot re-filed at the old n ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflateReset_siteO_r2 F RNG dM s m c slot z ds hn);
        [ exact AOKs | exact FP | exact MC | exact DI | exact SLT | exact NTH
        | apply (stk9_shz0 F m _ AOK SZ); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.RESET_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_RESET; vm_compute; reflexivity | exact FRM ]. }
    intros ms8 PO8. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateReset_siteO_r2.dreset_postA_r2 in PO8.
    rewrite ER in PO8. cbv beta iota zeta in PO8.
    destruct PO8 as (p0 & p1 & p2 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & p3 & p4 & p5 & p6 & fc8 & m8 & -> & FRM8 & RRC & MC8 & DI8 & PR8).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_RESET) by (unfold W9.AU9_RET_RESET; cbn; lia).
    pose proof (fr9_presVA AI F m m8 _ _ _ _ _ AOK S1 PR8 FR9) as FR98.
    pose proof FR98 as (PSL8 & F98 & HN8 & ZH8 & WH8 & PE8 & PB8 & C228 & C248).
    assert (PRA8 : presFA AI F (winArmA F) m0 m8)
      by (eapply FA.presFA_trans; [exact PRA| eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR8]]).
    rewrite (wz_mod64_9 (zr_rc zr)).
    assert (RCR8 : 0 <= zr_rc zr mod 2^64 < 2^64) by (apply Z.mod_pos_bound; lia).
    (* ==== +0xef4: rc != 0 -> +0xfa0 | dsl_hset (au9_s6) ==== *)
    eapply (W9.au9_s6 FR fc8 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m8 (nthN slot (pws c) 0) (zr_rc zr mod 2^64) hn);
      [ lia | lia | exact RCR8 | exact HNR | exact HN8
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | | ].
    - (* ===== rc != 0: the model files the reset stream at the old n ; DSL_SKIP ; stage X with s4 = 2 ===== *)
      intros RC1.
      assert (RCN : (zr_rc zr =? Z_OK) = false).
      { apply Z.eqb_neq. unfold Z_OK. intros E0. rewrite E0 in RC1. cbn in RC1. lia. }
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite RCN. cbn [negb].
      apply (A_hsiteA.implMDA_run_bind RNG _
               (fun dd => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dd
                                 (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dd)
                                    {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |}))));
        [intros st0; reflexivity|].
      cbn [fst snd].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      unfold QA9. cbn [fst snd].
      change DSL_SKIP with (Z.min 2 2).
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono psegs RNG
               (ACP.acct_goalA librep hp AI glob_shzA F RNG 9 d
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
                     (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM)
                        {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |})) m0 s (Z.min 2 2) s0)).
      2: { intros ms'' H''. split; [exact FPK| exact H'']. }
      eapply (au9X F RNG d _ m0 m8 s c 2); try eassumption.
      + lia.
      + apply (arm_frame_mfA9s d _ K); [apply mfA_sd_h9; exact MF| lia].
    - (* ===== rc == 0: dsl_hset(V, K_DEF, s, s, hn & ~DEF_USED) (the n cleared first: HN_CLEAR), +0xf18, stage P ===== *)
      intros RC0.
      assert (RCZ : zr_rc zr = 0) by (clear - RC0 RRC; Z.div_mod_to_equations; lia).
      assert (RCB : (zr_rc zr =? Z_OK) = true) by (rewrite RCZ; reflexivity).
      assert (STS : ds_status dsr = INIT_STATE \/ ds_status dsr = GZIP_STATE).
      { pose proof (DFU.reset_m_init ds (mkZCall [] 0 z)) as X. rewrite ER in X. cbn [fst snd] in X. apply X. exact RCZ. }
      set (dR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
                   (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM)
                      {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |})) in *.
      assert (NTH8 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dR) h_empty
                     = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) dsr); h_n := hn |})
        by (unfold dR; rewrite d_h_sd_hA; apply nthN_set_nthN_sameA; exact SLL).
      pose proof (HN_CLEAR F RNG dR s m8 c slot (zr_strm zr) dsr hn MC8 SLT NTH8 HNR STS) as MR8.
      destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dR s m8 c) MC8) as (LA8 & LBL8 & errv8 & MO8).
      pose proof MO8 as (_ & _ & _ & _ & _ & _ & LR8 & _).
      pose proof (land_not_used9 hn HNR) as N4R.
      eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
      { eapply (hset_siteA_r2 F RNG dR s m8 c slot (LRD.def_e_clearA (zr_strm zr) dsr hn) (nthN slot (pws c) 0));
          [ exact AOKs | exact FP | exact MR8 | exact SLT | reflexivity
          | rewrite NTH8; reflexivity
          | intros j Hj Kj; apply (FIRST_DEF m8 dR (pws c) LA8 LBL8 slot LR8 SLT); [rewrite NTH8; discriminate| exact Hj| exact Kj]
          | unfold LRD.def_e_clearA; cbn [h_p]; apply LR_HP_SOME; exact PVP
          | lia
          | exact N4R
          | change (0 <= K_DEF < 2^31); unfold K_DEF; lia
          | unfold W9.AU9_RET_HSET; vm_compute; reflexivity | exact FRM8 ]. }
      cbv beta. intros ms9 PO9.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.hset_postA_r2 in PO9. cbv zeta in PO9.
      destruct PO9 as (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m9 & -> & MC9 & PWS9 & PR9).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_HSET) by (unfold W9.AU9_RET_HSET; cbn; lia).
      assert (EDJ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dR
                      (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dR) (LRD.def_e_clearA (zr_strm zr) dsr hn))
                    = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h dM
                        (set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) (LRD.def_e_clearA (zr_strm zr) dsr hn)))
        by (unfold dR; apply sd_h_set_twiceA).
      rewrite EDJ in MC9.
      pose proof (fr9_presVA AI F m8 m9 _ _ _ _ _ AOK S1 PR9 FR98) as FR99.
      pose proof FR99 as (PSL9 & _).
      destruct (slots9b F m9 PSL9) as [SL184 _].
      (* ==== +0xf18: s8 := &pending360.i (au9_s7h), the join ==== *)
      eapply (W9.au9_s7h FR fc8 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F));
        [ lia | lia | exact SL184 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      rewrite RCB. cbn [negb].
      rewrite <- PWS9.
      eapply (au9P F RNG0 RNG d dM _ m0 m9 s _ slot (zr_strm zr) dsr ds2 (Z.land hn (Z.lnot DEF_USED)) b0 b1 b2 rc prc2 pend pbits K
                (wz hn) pe pb);
        try eassumption.
      + unfold LRD.def_e_clearA.
        apply KM2.hstore_dinv; [exact DI| reflexivity| unfold K_DEF; lia| exact N4R].
      + eapply FA.presFA_trans; [exact PRA8| eapply FA.presFA_widen; [exact (FA.winVA_arm F)| exact PR9]].
      + apply mfA_sd_h9. exact MF.
      + reflexivity.
      + intros _. exact (L9A.reset14_pending0 _ _ _ _ ER RCZ).
      + intros _. exact STS.
  Qed.

  (** the stream's status on the no-reset path (DEF_USED clear), at the free librep; the row discharges it by
      AU_A09_model.lr_def_unusedA at librepA *)
  Hypothesis DEF_UNUSED : forall (m : mem) (d : DS) ps LA LBL (slot : N) z ds n,
    librep m d ps LA LBL -> (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
    Z.land n DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE.

  (** STAGE MN: +0xea4 with want_def's NULL (s2 = 0): au9_s4's stores, +0xf9c, stage X with s4 = 2 (DSL_SKIP) *)
  Lemma au9MN : forall F RNG0 RNG (d dM : DS) (m0 m : mem) s c (K : Z) (hw pe pb : word) (b22 b24 : byte) (b2w : word)
      (x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x24 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    MemInvAc librep hp AI glob_shzA F RNG dM s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dM ->
    fr9 F m hw pe pb b22 b24 ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dM -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0
              (wz (ac_s1 F)) b2w a1 a2 a3 a4 a5 a6 a7 (wz 0) x19 x20 x21 x22
              (wz (SHO (ac_fr F))) x24 (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_RET_U3) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM m0 m s c K hw pe pb b22 b24 b2w x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x19 x20 x21 x22 x24 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK MC DI FR9 PRA MF KR FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (slots9 F m PSL) as [SL184 _].
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    assert (ESB : SHO (ac_fr F) = Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by reflexivity.
    (* ==== +0xea4: the four stores, s4 := 2, s2 = 0 -> +0xf9c (au9_s4) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s4 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m 0 b2w b22 b24 _ _);
      [ exact AFr | exact F8 | exact AS | exact DJ | lia | exact MI | exact SL184 | exact C22 | exact C24
      | apply L9.c4_cb4; exact PE | apply L9.c4_cb4; exact PB
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| rewrite ESB; lia| rewrite ESB; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | | intros m' P1; exfalso; lia ].
    intros m1 _ MU1 WM1 MI1 C221 C241 PE1 PB1.
    assert (FW1 : FK.band_ivsA F [(Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23);
                                  (ac_fr F + 176, ac_fr F + 180);
                                  (Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25);
                                  (ac_fr F + 192, ac_fr F + 196)]).
    { unfold FK.band_ivsA, SF.A_TR_LOCALS, SF.A_TR_LOCALS_N. rewrite ESB.
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]| apply Forall_nil]. }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG dM s m m1 c LA LBL errv _ AOKs MO MU1 WM1 MI1 FW1)
      as (MO1 & PR1).
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG dM s m1 c)
      by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m1 c)); exists LA, LBL, errv; exact MO1).
    assert (FR91 : fr9 F m1 hw (wz 0) (wz 0) (Z_to_bv 8 4) (Z_to_bv 8 4)).
    { eapply (fr9_keep4 F m m1 hw pe pb); [exact AOK| exact S1| | exact FR9| exact PE1| exact PB1| exact C221| exact C241].
      intros x Hx R N1 N2 N3 N4. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. rewrite ESB in N3, N4.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    pose proof FR91 as (PSL1 & F91 & HN1 & ZH1 & WH1 & PE1' & PB1' & C221' & C241').
    (* ==== +0xf9c (au9_xn), stage X ==== *)
    eapply (W9.au9_xn FR fc).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_ret.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold QA9. cbn [fst snd].
    change DSL_SKIP with (Z.min 2 2).
    apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono psegs RNG
             (ACP.acct_goalA librep hp AI glob_shzA F RNG 9 d dM m0 s (Z.min 2 2) s0)).
    2: { intros ms'' H''. split; [exact FPK| exact H'']. }
    eapply (au9X F RNG d dM m0 m1 s c 2); try eassumption.
    - lia.
    - exact (FA.presFA_trans AI F (winArmA F) m0 m m1 PRA PR1).
    - apply (arm_frame_mfA9s d dM K); [exact MF| lia].
  Qed.

  (** STAGE MS: +0xea4 with the stream (s2 = pv <> 0): au9_s4's stores, the first deflatePending (+0xed4), the reset test
      (au9_s5): stage RS, or the join and stage P (the slot as it is) *)
  Lemma au9MS : forall F RNG0 RNG (d dM : DS) (m0 m : mem) s c (slot : N) (z : zstrm) (ds dsr ds2r ds2n : deflate_state) (zr : ZRet)
      (hn b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn K : Z) (nr : bool) (pe pb : word) (b22 b24 : byte)
      (x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x24 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    actx_okA F -> ac_s1 F = ac_sp F -> ac_s1 F + 536 <= AB.al_top (ac_L F) -> fpA F RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_out_bytes d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ARM_OUT_MAX < 2^62 ->
    MemInvAc librep hp AI glob_shzA F RNG dM s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv dM ->
    fr9 F m (wz hn) pe pb b22 b24 ->
    presFA AI F (winArmA F) m0 m -> KS.mfA K d dM -> 0 <= K <= 63 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    0 <= hn < 2^64 -> 0 < nthN slot (pws c) 0 < 2^64 ->
    0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (prc0, pend0, pb0) ->
    (negb (Z.land hn DEF_USED =? 0) || negb (pend0 =? 0))%bool = nr ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z) = (dsr, zr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m dsr (b0 mod 18) (b1 + 256 * b2) = (ds2r, rcr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2r = (pcr, pendr, pbr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds (b0 mod 18) (b1 + 256 * b2) = (ds2n, rcn) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2n = (pcn, pendn, pbn) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
      ((if nr
        then (if negb (zr_rc zr =? Z_OK)
              then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                     (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                        (ZO_def (zr_strm zr) dsr) hn)
                     (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP)
              else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                     (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                        (ZO_def (zr_strm zr) ds2r) (Z.land hn (Z.lnot DEF_USED)))
                     (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rcr pendr pbr))
                        (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcr))))
        else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
               (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hstore OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA slot K_DEF
                  (ZO_def z ds2n) hn)
               (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (M9.dprime_lineA (b0 mod 18) (b1 + 256 * b2) rcn pendn pbn))
                  (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.rc_okZ rcn))))
       dM) s
      (QA9 F RNG0 d m0 s0)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
         (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 s0
              (wz (ac_s1 F)) (wz b2) a1 a2 a3 a4 a5 a6 a7 (wz (nthN slot (pws c) 0)) (wz b0) x20 x21 (wz b1)
              (wz (SHO (ac_fr F))) x24 (wz 9) (wz (V_A F)) (wz (V_A F + 576)) t3 t4 t5 t6)
         FR (wz W9.AU9_RET_U3) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
  Proof.
    intros F RNG0 RNG d dM m0 m s c slot z ds dsr ds2r ds2n zr hn b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn K nr
           pe pb b22 b24 x1 t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 x20 x21 x24 t3 t4 t5 t6 FR fc
           AOK S1 TOP FP FPK NOK NLE NSK ROB MC DI FR9 PRA MF KR FRM SLT NTH HNR PVP B0R B1R B2R EPD0 ENR ER EPRr EPDr EPRn EPDn.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof FP as (FSTK & _ & _ & _ & _ & _ & _ & FFR & FFRS).
    pose proof AOK as (_ & ALO & ALS & _). unfold ARM_STACK_A in ALS.
    pose proof FR9 as (PSL & F9 & HN & ZH & WH & PE & PB & C22 & C24).
    destruct (slots9 F m PSL) as [SL184 _].
    assert (SLL : (N.to_nat slot < length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h dM))%nat)
      by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_wf _ DI)); lia).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    assert (ESB : SHO (ac_fr F) = Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) by reflexivity.
    (* ==== +0xea4: the four stores, s4 := 2, s2 <> 0 -> deflatePending(s, &pend, &pbits) (au9_s4) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s4 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m (nthN slot (pws c) 0) (wz b2) b22 b24 _ _);
      [ exact AFr | exact F8 | exact AS | exact DJ | lia | exact MI | exact SL184 | exact C22 | exact C24
      | apply L9.c4_cb4; exact PE | apply L9.c4_cb4; exact PB
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFRS| rewrite ESB; lia| rewrite ESB; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia]
      | intros m' P0; exfalso; lia | ].
    intros m1 _ MU1 WM1 MI1 C221 C241 PE1 PB1.
    assert (FW1 : FK.band_ivsA F [(Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 22,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 23);
                                  (ac_fr F + 176, ac_fr F + 180);
                                  (Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 24,
                                   Z.shiftr (ac_fr F) 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB + 25);
                                  (ac_fr F + 192, ac_fr F + 196)]).
    { unfold FK.band_ivsA, SF.A_TR_LOCALS, SF.A_TR_LOCALS_N. rewrite ESB.
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| right; split; lia]|].
      apply Forall_cons; [cbn [fst snd]; split; [lia| left; split; lia]| apply Forall_nil]. }
    destruct (FK.minvo_bandA librep hp AI glob_shzA LR_FRAME GS_FRAME ACI_DSLC ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                ACI_SSP ACI_BUFH ACI_RSEG F RNG dM s m m1 c LA LBL errv _ AOKs MO MU1 WM1 MI1 FW1)
      as (MO1 & PR1).
    assert (MC1 : MemInvAc librep hp AI glob_shzA F RNG dM s m1 c)
      by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m1 c)); exists LA, LBL, errv; exact MO1).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZ1 & _).
    assert (FR91 : fr9 F m1 (wz hn) (wz 0) (wz 0) (Z_to_bv 8 4) (Z_to_bv 8 4)).
    { eapply (fr9_keep4 F m m1 (wz hn) pe pb); [exact AOK| exact S1| | exact FR9| exact PE1| exact PB1| exact C221| exact C241].
      intros x Hx R N1 N2 N3 N4. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. rewrite ESB in N3, N4.
      split; [lia| split; [lia| split; [lia| split; [lia| exact I]]]]. }
    (* ==== the first deflatePending (deflatePending_siteO_r2) ==== *)
    assert (SH22 : SHO (ac_fr F + 176) = SHO (ac_fr F) + 22) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    assert (SH24 : SHO (ac_fr F + 192) = SHO (ac_fr F) + 24) by (rewrite !L9.sho8 by lia; clear - F32 F0; Z.div_mod_to_equations; lia).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (deflatePending_siteO_r2 F RNG dM s m1 c slot z ds hn (ac_fr F + 176) (ac_fr F + 192) (wz 0) (wz 0));
        [ exact AOKs | exact FP | exact MC1 | exact SLT | exact NTH
        | lia | lia | lia | lia | clear - F32; Z.div_mod_to_equations; lia | clear - F32; Z.div_mod_to_equations; lia | lia
        | exact PE1 | exact PB1
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH22; exact C221]
        | apply shz4_ofA; [lia| clear - F32; Z.div_mod_to_equations; lia| rewrite SH24; exact C241]
        | exact (band_shw9 F RNG dM s m1 c AOKs MC1)
        | apply (stk9_shz0 F m1 _ AOK SZ1); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.PEND_STACK_A, ARM_STACK_A; lia
        | unfold W9.AU9_RET_PEND; vm_compute; reflexivity | exact FRM ]. }
    intros ms2 PO2. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.dpd_postA_r2 in PO2.
    rewrite EPD0 in PO2. cbv beta iota zeta in PO2.
    destruct PO2 as (v0 & v1 & v2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & v3 & v4 & v5 & v6 & fc2 & m2 & -> & FRM2 & PRC0 & PDR0 & PBR0
                     & MC2 & PE2 & PB2 & PR2 & MU2 & WM2).
    destruct (pend14_cellA ds prc0 pend0 pb0 EPD0) as [EP EB]. rewrite EP in PE2. rewrite EB in PB2.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_PEND) by (unfold W9.AU9_RET_PEND; cbn; lia).
    pose proof (fr9_munchPP F m1 m2 (wz hn) (wz 0) (wz 0) (wz pend0) (wz pb0) _ _ AOK S1 MU2 WM2 FR91 PE2 PB2) as FR92.
    assert (PRA2 : presFA AI F (winArmA F) m0 m2).
    { eapply FA.presFA_trans; [exact PRA|]. eapply FA.presFA_trans; [exact PR1|].
      eapply FA.presFA_widen; [| exact PR2]. intros a Ha. cbv beta in Ha. unfold winArmA, SF.A_TR_LOCALS. do 5 right. lia. }
    pose proof FR92 as (PSL2 & _ & HN2 & _).
    (* ==== +0xed8: (hn & DEF_USED) != 0 || pend != 0 ? (au9_s5) ==== *)
    change DEF_USED with 256 in ENR.
    eapply (W9.au9_s5 FR fc2 (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m2 (nthN slot (pws c) 0) hn pend0);
      [ lia | lia | lia | lia | exact HNR | exact PDR0 | apply L9.c8_cb8; exact HN2 | exact PE2
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FFR| lia| lia] | | ].
    - (* ===== DEF_USED or pending output: stage RS ===== *)
      intros NT. rewrite NT in ENR. subst nr.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply (au9RS F RNG0 RNG d dM m0 m2 s c slot z ds dsr ds2r zr hn b0 b1 b2 rcr pcr pendr pbr K (wz pend0) (wz pb0));
        eassumption.
    - (* ===== neither: the join with the slot as it is, stage P ===== *)
      intros NF y10. rewrite NF in ENR. subst nr.
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      apply orb_false_iff in NF as [UZ PZ0]. apply negb_false_iff in UZ. apply negb_false_iff in PZ0.
      apply Z.eqb_eq in UZ. apply Z.eqb_eq in PZ0.
      destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG dM s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
      pose proof MO2 as (_ & _ & _ & _ & _ & _ & LR2 & _).
      eapply (au9P F RNG0 RNG d dM dM m0 m2 s c slot z ds ds2n hn b0 b1 b2 rcn pcn pendn pbn K (wz hn) (wz pend0) (wz pb0));
        try eassumption.
      + apply sd_h_same9; [exact SLL| exact NTH].
      + intros CHK. exact (L9A.pend_check14 ds prc0 pend0 pb0 EPD0 CHK PZ0).
      + intros _. exact (DEF_UNUSED m2 dM (pws c) LA2 LBL2 slot z ds hn LR2 SLT NTH UZ).
  Qed.

  (** the accounting after the op: QA9 is what implMDA of accountD 9 asks *)
  Lemma QA9_acct : forall F RNG0 (d : DS) (m0 : mem) (s0 : word) p s' RNG' ms',
    QA9 F RNG0 d m0 s0 p s' RNG' ms' ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG'
      ((fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N 9) r) (fst p) (snd p)) s'
      (fun r s'' RNG'' ms'' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG''
         /\ arm_postA librep hp AI glob_shzA F 9 d m0 (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0
              r s'' RNG'' ms'') ms'.
  Proof.
    intros F RNG0 d m0 s0 p s' RNG' ms' H. unfold QA9 in H. cbv beta.
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPureL.accountD_eqA.
    apply (A_hsiteA.implMDA_run RNG' _ (fun d0 => (tt, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.account_funA (Z.of_N 9) (fst p) d0)));
      [intros st0; reflexivity|].
    exact H.
  Qed.

  (** the row's model op (   ) and the want_def site (ED.3) *)
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  Hypothesis Z9 : zstepD 9%N = @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_prime OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
                                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa.
  Hypothesis want_def_siteA_r2 : WD.want_def_siteA_r2_stmt3 RESV librep hp AI glob_shzA.

  (** THE ARM: arm_stmtA 9 at the free librep / hp *)
  Theorem def_prime_A_r2_core : arm_stmtA RESV zstepD zkill_def zkill_inf zser_def zser_inf librep hp AI glob_shzA 9%N.
  Proof.
    unfold arm_stmtA.
    intros F RNG d s ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 FR fc m
           AOK S1 TOP FP [c MC] PSL PSCR DI ROOM RSV NOK NLE NSK NB0 -> -> -> -> FRM.
    pose proof (actx_okA_site F AOK) as AOKs.
    destruct ROOM as (ROOM0 & PRG). pose proof ROOM0 as (RPC & RTK & ROB).
    destruct (frame9_facts F AOK S1) as (AFr & F8 & AS & DJ & S32 & F32 & S0 & S47 & F0 & F47 & SHI).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOPA & FKR & FKA & VFK & SMF3 & U2 & U1 & RV & VIM
                       & VAB & SMF0 & SMF2 & ATR).
    unfold ARM_STACK_A in ALS.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN).
    destruct (L9.pscr9_split F m S32 F32 S0 S47 F0 F47 PSCR) as (F9 & (j8 & C504) & ZH & WH & (j1 & PE) & (j2 & PB) & C22 & C24).
    assert (ES : ac_s1 F = 8 * (ac_s1 F / 8)) by (clear - S32; Z.div_mod_to_equations; lia).
    assert (SH5 : SHO (ac_s1 F + 504) = ac_s1 F / 8 + 63 + 2147450880).
    { rewrite L9.sho8 by lia. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
      replace ((ac_s1 F + 504) / 8) with (ac_s1 F / 8 + 63) by (rewrite <- Z.div_add by lia; f_equal; lia). reflexivity. }
    (* ==== the model: the op, then the accounting (QA9_acct) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono; [| exact (QA9_acct F RNG d m s0)].
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 9%N d)
      with (zstepD 9%N d).
    rewrite Z9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.op_def_prime.
    change (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.want_def OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa)
      with (WD.want_defA RESV).
    unfold arm_regsA. rewrite <- AU9_ENTRY_arm.
    (* ==== +0xe6c: s9 := op ; hn := 0 ; want_def(V, &hn) (au9_s0) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s0 FR fc (ac_sp F) (ac_s1 F) (V_A F) (ac_fr F) _ RNG m j8);
      [ lia | lia | exact MI | exact C504 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| lia| lia] | ].
    intros m1 MU1 WM1 MI1 C504'.
    replace (ac_s1 F + 512) with (ac_s1 F + 504 + 8) in MU1 by lia.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    assert (MO1 : AM.MemInvAo librep hp AI glob_shzA F RNG d s m1 c LA LBL errv).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.minvo_hnA;
        first [exact LR_FRAME | exact GS_FRAME | exact AOKs | exact MO | exact MU1 | exact WM1 | exact MI1 | lia]. }
    assert (PR01 : presFA AI F (WD.hnWinA F (ac_s1 F + 504)) m m1).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hnslotA.presFA_hnA;
        first [exact AOKs | exact HP | exact MU1 | exact WM1 | lia]. }
    assert (SHB5 : 0 <= SHO (ac_s1 F + 504) < 2^64) by (rewrite SH5; clear - ES S0 S47; lia).
    assert (SHO5 : outside [(ac_s1 F + 504, ac_s1 F + 504 + 8)] (SHO (ac_s1 F + 504)))
      by (cbn [outside]; split; [rewrite SH5; clear - ES SHI S0; lia| exact I]).
    assert (FR91 : fr9 F m1 (wz 0) (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248)).
    { eapply fr9_keepH;
        [ exact AOK | exact S1 | | exact (proj1 (keep_of_munch9 _ m m1 _ MU1 WM1 SHB5 SHO5))
        | exact (proj2 (keep_of_munch9 _ m m1 _ MU1 WM1 SHB5 SHO5)) | exact PSL | exact F9 | exact ZH | exact WH
        | apply cb4_c4A; exact PE | apply cb4_c4A; exact PB | exact C22 | exact C24 | exact C504' ].
      intros x Hx R N1 N2. apply (keep_of_munch9 _ m m1 x MU1 WM1 Hx). cbn [outside]. split; [lia| exact I]. }
    pose proof FR91 as (_ & _ & _ & ZH1 & _).
    pose proof MO1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZS1 & SW1 & _).
    destruct (stk_room_sub9 m1 (ac_sp F) ARM_STACK_A WD.WD_STACK_A
                ltac:(unfold ARM_STACK_A, WD.WD_STACK_A, KILL_STACK_A; lia) ltac:(unfold ARM_STACK_A; lia) ltac:(lia) SZS1 SW1)
      as (SZWD & SWWD).
    (* ==== want_def(V, &hn) (ED.3) ==== *)
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (want_def_siteA_r2 F RNG d s m1 c LA LBL errv (ac_s1 F + 504));
        first [ exact AOKs | exact FP | exact MO1 | exact DI | exact SMF0 | exact SMF3 | exact PRG | exact ROOM0 | exact RSV
              | exact S1 | exact SZWD | exact SWWD | exact FRM
              | (apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity])
              | exact (d2w_free_in9 _ ATR)
              | (right; split; [reflexivity| split; [eexists; exact C504'| split; [exact ZH1| split; lia]]])
              | (match goal with |- bv_unsigned _ mod 2 = 0 => vm_compute; reflexivity end) ]. }
    cbv beta. intros [w d2] st2 RNG2 ms2 (FPLE2 & PO2).
    cbv beta iota in PO2.
    destruct PO2 as (o0 & o1 & o2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR2 & fc2 & m2 & c2 & pv & -> & FRM2 & MC2
                     & PR2 & DI2 & MF2 & WVW & HNC & HNSH & WRES).
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_WD) by (unfold W9.AU9_RET_WD; cbn; lia).
    assert (HN0 : ac_s1 F + 504 <> 0) by lia.
    destruct (HNC HN0) as (hw2 & HC2 & HW2). destruct (HNSH HN0) as (SH12 & SW12).
    (* the frame at m2 *)
    pose proof FR91 as (PSL1 & F91 & _ & ZH1' & WH1 & PE1 & PB1 & C221 & C241).
    assert (FR92 : fr9 F m2 hw2 (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248)).
    { eapply fr9_keepH;
        [ exact AOK | exact S1 | | exact SH12 | exact SW12 | exact PSL1 | exact F91 | exact ZH1' | exact WH1
        | exact PE1 | exact PB1 | exact C221 | exact C241 | exact HC2 ].
      intros x Hx R N1 N2. apply (PR2 x Hx). apply (fr9_client AI F _ x AOK S1); [| exact R| exact N1| exact N2].
      intros a [Ha|[_ Ha]]; [left; exact Ha| right; lia]. }
    assert (PRA2 : presFA AI F (winArmA F) m m2).
    { eapply FA.presFA_widen; [| exact (FA.presFA_trans AI F _ m m1 m2 PR01 PR2)].
      intros x [X|[_ X]]; [left; exact X| right; right; right; right; left; unfold SF.A_SCR4; lia]. }
    assert (FP2 : fpA F RNG2) by exact (AFpZoneA.fpA_fpk AI F RNG RNG2 RNG _ _ m AOKs HP FPLE2 FP).
    assert (PCFE2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_pc d2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_fe d2)
      by (pose proof (KS.mfa_pc _ _ _ MF2); pose proof (KS.mfa_fe _ _ _ MF2); lia).
    assert (PLP2 : 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d2))
      by (rewrite (KS.mfa_prog _ _ _ MF2); exact PRG).
    destruct (proj1 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG2 d2 st2 m2 c2) MC2) as (LA2 & LBL2 & errv2 & MO2).
    pose proof (ax8A_entry9 librep hp AI glob_shzA F RNG2 d2 st2 m2 c2 LA2 LBL2 errv2 AOKs PCFE2 DI2 MO2) as AX2.
    (* ==== +0xe80: s2 := pv ; b <- dsl_choice 18 (au9_s1 ; A8_axA.ax8A_u8c) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s1 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.ax8A_u8c librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
              F RNG2 m2 d2 d2 LA2 LBL2 (pws c2) (ac_sp F) [] 0 d2 st2 m2 c2 [] errv2 18%N);
      [ exact AX2 | exact AOKs | exact FP2 | exact PLP2 | lia | lia | lia | ].
    intros m3 y1 y11 y12 y13 y14 y15 AX3 KS3 UV3.
    pose proof KS3 as (_ & PR23).
    pose proof (fr9_presVA AI F m2 m3 _ _ _ _ _ AOK S1 PR23 FR92) as FR93.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_U1) by (unfold W9.AU9_RET_U1; cbn; lia).
    (* ==== +0xe8c: s3 := the bits byte ; value <- dsl_u16: two dsl_u8 calls (au9_s2 ; AU_A02_proof.ax8A_u8M) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (W9.au9_s2 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F)).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply AU2.ax8A_u8M; try eassumption.
    + rewrite AU2.u8DA_progA. exact PLP2.
    + lia.
    + lia.
    + intros m4 z1 z11 z12 z13 z14 z15 AX4 KS4 MU4 WM4 UV4.
      pose proof KS4 as (_ & PR34).
      pose proof (fr9_presVA AI F m3 m4 _ _ _ _ _ AOK S1 PR34 FR93) as FR94.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_U2) by (unfold W9.AU9_RET_U2; cbn; lia).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
      eapply (W9.au9_s3 FR2 fc2 (ac_sp F) (ac_s1 F) (V_A F)).
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta.
      eapply AU2.ax8A_u8M; try eassumption.
      * rewrite !AU2.u8DA_progA. exact PLP2.
      * lia.
      * lia.
      * intros m5 u1 u11 u12 u13 u14 u15 AX5 KS5 MU5 WM5 UV5.
        pose proof KS5 as (_ & PR45).
        pose proof (fr9_presVA AI F m4 m5 _ _ _ _ _ AOK S1 PR45 FR94) as FR95.
        rewrite UV4, UV5.
        apply A_hsiteA.implMDA_retD'.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even W9.AU9_RET_U3) by (unfold W9.AU9_RET_U3; cbn; lia).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done. cbv beta zeta.
        (* ==== the invariant, the frame and the meter at m5 ==== *)
        pose proof AX5 as (MO5 & _ & _ & _ & PR25 & EH5 & _ & _ & _ & MF25 & DI5 & EPS5 & _).
        assert (MC5 : MemInvAc librep hp AI glob_shzA F RNG2 _ st2 m5 _)
          by (apply (proj2 (AM.MemInvAc_iff librep hp AI glob_shzA F RNG2 _ st2 m5 _)); eexists _, _, _; exact MO5).
        assert (PRA5 : presFA AI F (winArmA F) m m5) by exact (FA.presFA_trans AI F _ m m2 m5 PRA2 PR25).
        assert (MF5 : KS.mfA (6 + 0) d _) by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A8_axA.mfA_trans; [exact MF2| exact MF25| lia| lia]).
        set (b0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d2))) in *.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d2))) as B0R.
        fold b0 in B0R.
        rewrite UV3, <- (M9.bits18_9A b0 B0R).
        destruct w as [[[[slot hnv] z] ds]|].
        -- (* ===== the stream at pv: stage MS ===== *)
           destruct WRES as (PVP & SLT & HNR & NTH2 & PWS2). cbv beta iota in HW2. subst hw2.
           assert (NTH5 : nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA
                             (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.u8DA d2)))))))
                             h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
             by (rewrite EH5; exact NTH2).
           assert (PV5 : nthN slot (pws (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2))
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2))))
                                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc
                                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2))
                                                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_pc c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pc c2)))))))
                               0 = pv)
             by (rewrite EPS5; exact PWS2).
           rewrite <- PV5. rewrite <- PV5 in PVP.
           cbn [fst snd].
           match type of UV4 with _ = ?v => set (b1 := v) in * end.
           match type of UV5 with _ = ?v => set (b2 := v) in * end.
           assert (B1R : 0 <= b1 < 256) by (unfold b1; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range).
           assert (B2R : 0 <= b2 < 256) by (unfold b2; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_val_range).
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds) as [[prc0 pend0] pb0] eqn:EPD0.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:ER.
           cbv beta iota zeta.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m ds (b0 mod 18) (b1 + 256 * b2)) as [ds2n rcn] eqn:EPRn.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2n) as [[pcn pendn] pbn] eqn:EPDn.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.deflatePrime14_m dsr (b0 mod 18) (b1 + 256 * b2)) as [ds2r rcr] eqn:EPRr.
           destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds2r) as [[pcr pendr] pbr] eqn:EPDr.
           destruct ((negb (Z.land hnv DEF_USED =? 0) || negb (pend0 =? 0))%bool) eqn:ENR; cbv beta iota.
           ++ rewrite EPRr. cbv beta iota. rewrite EPDr. cbv beta iota.
              eapply (au9MS F RNG RNG2 d _ m m5 st2 _ slot z ds dsr ds2r ds2n zr hnv b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn
                        (6 + 0) true (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248));
                try eassumption.
              lia.
           ++ change (negb (Z_OK =? Z_OK)) with false. cbv beta iota.
              rewrite EPRn. cbv beta iota. rewrite EPDn. cbv beta iota.
              eapply (au9MS F RNG RNG2 d _ m m5 st2 _ slot z ds dsr ds2r ds2n zr hnv b0 b1 b2 prc0 pend0 pb0 rcr pcr pendr pbr rcn pcn pendn pbn
                        (6 + 0) false (wz (bytes_le_to_Z j1)) (wz (bytes_le_to_Z j2)) (Z_to_bv 8 248) (Z_to_bv 8 248));
                try eassumption.
              lia.
        -- (* ===== want_def gave NULL: stage MN ===== *)
           subst pv.
           eapply (au9MN F RNG RNG2 d _ m m5 st2 _ (6 + 0) hw2); try eassumption.
           lia.
  Qed.
End Stages9.
