(*                      (                                   , re-opened        for the PROOF;                   ; ROUTE
                    option (A); Section                 ): THE PROOF of the AU site                                         
   (ed.2, 7be33979's successor, placed), module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflate_push_siteA_r2_proof,
   at the CONCRETE instance LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA / LibRepA.hpA (AU_A10_proof's
   LIBA / HPA, inflate_push_siteA_r2_proof's form).
   ROUTE:             's DUA                             (        ) dfl10A, the ASan twin of exactly this call (deflate entry to
   its return, the slot's re-file), COPIED by                  (   , its l.76-170 and l.237-594) with ONLY these changes:
   (1) vocabulary DUA -> DUAU (D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU);
   (2) the frame: the AU arm calls deflate at sp = ac_sp F with ra = the site's x1 (the DUA original: ac_sp F + -704 and
       A10_segA1.A10_RET_DEFL, a frame [fr] at sp): `ac_sp F + -704` reads `ac_sp F`, the ra is a variable with its even-ness a
       premise (RAE), the [fr] cells are gone (premise, continuation argument, FRM' block); s1 (x9) is a free word;
   (3) the guard: not a premise; it is the never-fires law ZdNoGuardU.rdi_deflate_bad_false over srep_defA_hz's last conjunct
       dsk_rdi (ZdRepA l.178), as DUA's A10_topCA l.604-606 supplies it;
   (4) helpers with no AU home in      are restated here word for word (   ), each naming its                 's (         's AU
       relabel         ), ZdSetDictBrA's (            's AU         ), A_refileOA's C8_detO (         's AU         ), DUA
       A_A04_cur's la_lbl_neq4 and DUA A_wisiteA's                  (relabelled; same text);
   (5) names: the Section's deflate hypothesis is DEFLG (   ; DUA: DEFL); DUA ArmFrameA's lb_ablk_LBa is DUAU
       Sp/NoteKitA.lb_ablk_LBa (the same statement, cited by its full path);
   (6) speed (    ): the call's munch case split ends in `clear - R1 HO HF Hx2 ALS; lia`, and the stack shadow sub-window's
       seven lia's try `clear - ALO ALS AL AH AB47; lia` before the full-context lia (DUA: lia over the whole context).
   Then the site: dflA_r2 at Q := the site's post, its continuation turned into dpush_postA_r2 (MemInvAcR at the OLD d: vm_rel /
   vm_wf from the pre, every other conjunct of REFILEO's refile_dA .. hn form by conversion; dinv at hn | DEF_USED; the cursors,
   the output bytes, sc_in / sc_out by the image-cell transport).
   SECTION (                ) and the CLOSER of each hypothesis at the instance:
   - DEFLG : ZdDeflW4A.deflate_hkGA AI ZRepA.HKA_FA (         's Zd/ZdDeflW4A         ,     copy): AU-DEFL (          +          ,
                's rows       );
   - REFILEO : A_refileOS.refile_def_outA_stmt .. (         's Sp/A_refileOS         ,     copy): Sp/A_refileOA         ;
   - FHB / FGEO : FrameShA.frame_hb_a / frame_geo_a AI: the placed                               / frame_geo_AI_of;
   - GS_TT : Sp/GlobShzImg2A.gs_ttHeapA (         ,         ); GS_CK : Sp/GlobShzImgA.gs_ckTopA (         ,         ).
   PROVISIONAL (    ) over the     copies Zd/ZdDeflW4A         , D6A/DeflApiF6a         , D6A/DeflBlkApiF6a          (         )
   and Sp/A_refileOS          (         ). Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2 GzHeader DeflateGz DeflInvBk DeflateHdrpDef Deflate.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem InitMem SysStep Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA ZtRepA ZtLawsA LibRepFullA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdRepLawsA ZdStmtA ZdDeflRepA ZdParamsStmtA ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA ImplA ImplAKit FrameA GlobRelroA DeflPremA DeflKitA6a CalleeF6a Callee6a Segs6a FakeOkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU ZdNoGuardU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD ZDefKeepG LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA ArmKit25A ArmFrameA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA LibRepAP A_hsiteA A_refileS A_refileOS A_refileA A_ksiteA A_pendGLA A8_tailA NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflate_push_siteA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF.
Local Notation wz z := (Z_to_bv 64 z).

(* ================================================================== *)
(** **     copies of the helpers with no AU home in                    *)
(* ================================================================== *)
(**          's AU A4_parLA (        ) l.78-90, word for word *)
Lemma disj_ofF4p : forall W A0 n0, Forall (fun iv : Z * Z => A0 + n0 <= fst iv \/ snd iv <= A0) W -> disjoint_from W A0 n0.
Proof.
  induction W as [|[l h] W IH]; intros A0 n0 H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [cbn in H1; lia| exact (IH _ _ H2)].
Qed.

Lemma outside_ofF4p : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

(**             's AU ZdSetDictBrA (        ) l.123-125 and l.157-190 (slice_subA, shw_subA, rwin_of_winA), word for word *)
Lemma slice_subA : forall RNG (m : mem) A k A' k', ZdStmtA.slice_okA RNG m A k -> A <= A' -> A' + k' <= A + k ->
  ZdStmtA.slice_okA RNG m A' k'.
Proof. intros RNG m A k A' k' H H1 H2 P n HP Hn Hn0. apply H; lia. Qed.

Lemma shw_subA : forall (m : mem) P len P' len',
  P <= P' -> 0 < len' -> P' + len' <= P + len ->
  ShadowWrA.shw Segs6a.s6a_segs m P len -> ShadowWrA.shw Segs6a.s6a_segs m P' len'.
Proof.
  intros m P len P' len' HPP HL' HE H.
  unfold ShadowWrA.shw, Mem.wr_at, shadow_of, nshz in *.
  rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  destruct H as (H0 & H1 & H).
  rewrite Z2Nat.id in H1, H by (Z.div_mod_to_equations; lia).
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi. specialize (H (P' / 8 - P / 8 + i) ltac:(Z.div_mod_to_equations; lia)).
  replace (P' / 8 + SHB + i) with (P / 8 + SHB + (P' / 8 - P / 8 + i)) by lia. exact H.
Qed.

Lemma rwin_of_winA : forall (m : mem) P k n, Callee6a.asan_win m P k -> 0 < k -> 0 <= n <= k ->
  DeflKitA6a.rwin m P n.
Proof.
  intros m P k n (HA & HK & RLO & RHI & H1 & H2 & H3 & H4 & H5) Hk Hn.
  assert (P0 : 0 <= P /\ P + k + 8 <= 2 ^ 47) by (unfold amem_rng, SHB, HIGHMEM_LO in HA; lia).
  split; [unfold amem_rng in *; lia|].
  apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia].
  destruct H1 as (qL & EL). destruct H2 as (qH & EH).
  assert (A1 : qL <= P / 64) by (apply Z.div_le_lower_bound; lia).
  assert (A2 : (P + k + 63) / 64 < qH + 1) by (apply Z.div_lt_upper_bound; lia).
  exists (64 * (P / 64)), (64 * ((P + k + 63) / 64)).
  split; [rewrite Z.mul_comm; apply Z_mod_mult|]. split; [rewrite Z.mul_comm; apply Z_mod_mult|].
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  split; [Z.div_mod_to_equations; lia|].
  apply (shw_subA m RLO (RHI - RLO)); [Z.div_mod_to_equations; lia | Z.div_mod_to_equations; lia
                                      | Z.div_mod_to_equations; lia | exact H5].
Qed.

(**          's AU A_refileOA (        ) l.117-127, C8_detO, word for word *)
Lemma C8_detO : forall m A (w w' : word), rw_cells psegs m A [C8 w] -> ro_cells psegs m A [C8 w'] -> w = w'.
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

(** DUA A_wisiteA (    ) l.293-317 (disjoint_from_aboveW, cells_size_CB1W,                 ), AddrA -> AddrAU, else word for
    word *)
Lemma disjoint_from_aboveW : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

Lemma cells_size_CB1W : forall n x, cells_size [CB n x] = n.
Proof. intros n x. cbn [cells_size csize]. apply Nat.add_0_r. Qed.

Lemma aef_cells_munchW : forall W m m' (d : DS), aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegs m m' -> Forall (fun iv : Z * Z => AddrAU.img_hi <= fst iv) W -> aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (disjoint_from_aboveW W _ _ _ FW)].
  rewrite cells_size_CB1W. lia.
Qed.

Section Par4L.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.

  (** DUA A_A04_cur (    ) l.110-120, la_lbl_neq4 (DUA -> DUAU), else word for word *)
  Lemma la_lbl_neq4 : forall L RNG st F LA LBL m b b', AHEAPa L RNG st (LBa F LA LBL) m -> In b LA -> In b' LBL ->
    to_ablock b <> to_ablock b'.
  Proof.
    intros L RNG st F LA LBL m b b' HP Hb Hb'.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
    assert (E1 : LBa F LA LBL = map to_ablock (ac_lb F ++ LA) ++ (map to_ablock LBL ++ ac_fk F))
      by (unfold LBa; rewrite !map_app, <- !app_assoc; reflexivity).
    rewrite E1 in ND.
    exact (nodup_app_neq _ _ _ _ ND (in_map _ _ _ (in_or_app _ _ _ (or_intror Hb)))
             (in_or_app _ _ _ (or_introl (in_map _ _ _ Hb')))).
  Qed.
  (** r2: the rows fk_keep_out names (the stream's and the output's) lie in strm_XoA *)
  Lemma in_rngs_XoA : forall L pv ds outp oc a,
    MemRel.in_franges (ZdParamsStmtA.strm_rngsA L pv ds ++ [(outp, oc)]) a -> A_refileOS.strm_XoA L pv ds outp oc a.
  Proof.
    intros L pv ds outp oc a. unfold ZdParamsStmtA.strm_rngsA, A_refileOS.strm_XoA, A_refileS.strm_XA.
    cbn [app MemRel.in_franges]. intros [H|H]; [left; left; unfold fp_strmA; lia|].
    assert (G : forall ids, (forall b, In b ids -> In b (def_blksA ds)) ->
               MemRel.in_franges (flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end)
                                           ids ++ [(outp, oc)]) a ->
               fp_blksA L (def_blksA ds) a \/ outp <= a < outp + oc).
    { induction ids as [|b ids IH]; intros SUB R; cbn [flat_map app MemRel.in_franges] in R.
      - destruct R as [R|[]]. right. lia.
      - revert R. destruct (L b) as [blk|] eqn:E; cbn [app MemRel.in_franges]; intros R.
        + destruct R as [R|R].
          * left. exists b, blk. split; [apply SUB; left; reflexivity|]. split; [exact E|].
            unfold ab3_addr, ab3_size. exact R.
          * apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R].
        + apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R]. }
    destruct (G (def_blksA ds) (fun b Hb => Hb) H) as [X|X]; [left; right; exact X| right; exact X].
  Qed.

  (** r2: a call whose write set also names the fake region and its shadow (ZdParamsStmtA r2's post) keeps every client
      address off X: a live block or the shadow of a live fake frame by fk_keep_out, the rest by munch as in
      A8_tailA.call_frame_okA (the fake region lies below ATOP and apart from the image, its shadow below HighMem) *)
  Lemma call_frame_fkA : forall F RNG s LA LBL m m' (X : Z -> Prop) (W WK : list (Z * Z)) sp,
    actx_siteA F -> AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_geom (ac_L F) ->
    munch ((W ++ ZdParamsStmtA.fake_ivlsA (ac_L F)) ++ [(ac_lo F, sp)]) m m' -> wmono psegs m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> X a) W -> ac_lo F <= sp <= ac_sp F ->
    FrameA.fk_keep_out WK (LBa F LA LBL) m m' -> (forall a, MemRel.in_franges WK a -> X a) ->
    forall a, 0 <= a < 2^64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None).
  Proof.
    intros F RNG s LA LBL m m' X W WK sp AOK HP GEO MU WM FW SPS FK WKX a Ha HC NX.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof GEO as (G4096 & GBLK & GTOP & _).
    set (FK0 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F)) in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in GBLK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in GTOP, GBLK.
    assert (F8 : FK0 mod 8 = 0) by (clear - G4096; Z.div_mod_to_equations; lia).
    split; [| intros Y; exact (WM _ Y)].
    assert (NWK : ~ MemRel.in_franges WK a) by (intros R; exact (NX (WKX a R))).
    assert (OW : outside W a).
    { clear - FW NX. induction FW as [|[lo hi] W' H1 _ IH]; cbn [outside]; [exact I|].
      split; [intros R; exact (NX (H1 a R))| exact IH]. }
    (* the munch case: [a] off the fake region, its shadow and the free stack *)
    assert (MUa : ~ (FK0 <= a < FK0 + 11571200) -> ~ (shadow_of FK0 <= a < shadow_of FK0 + 11571200 / 8) ->
                  ~ (ac_lo F <= a < sp) -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros N1 N2 N3. apply MU. rewrite Mem.wa_unsigned by lia.
      apply A8_tailA.outside_appA; [apply A8_tailA.outside_appA; [exact OW|]|].
      - unfold ZdParamsStmtA.fake_ivlsA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ. fold FK0.
        cbn [outside]. split; [exact N1| split; [exact N2| exact I]].
      - cbn [outside]. split; [exact N3| exact I]. }
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr in HC.
    destruct HC as [H|[(iv & Hiv & Hr)|[HB|(a' & Ha' & Ea)]]].
    - (* above sp *)
      apply MUa; [lia| |lia]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      unfold HIGHMEM_LO in *. clear - H SPS ALO AL GBLK GTOP. Z.div_mod_to_equations. lia.
    - (* the image's client ranges *)
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X1.
      apply MUa; [lia| |lia]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      clear - Hr X1 GBLK. Z.div_mod_to_equations. lia.
    - (* a live block *)
      exact (FK a Ha NWK (or_introl HB)).
    - (* a shadow byte *)
      destruct Ha' as [STK|[(iv & Hiv & Hr)|FKa]].
      + apply MUa.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - STK AH GBLK. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - STK AH GBLK GTOP F8. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold HIGHMEM_LO in *. clear - STK AH ALO AL SPS. Z.div_mod_to_equations. lia.
      + pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X1.
        apply MUa.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hr X1 X2 GBLK. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - Hr X1 X2 GBLK F8. Z.div_mod_to_equations. lia.
        * rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold HIGHMEM_LO in *. clear - Hr X1 X2 ALO AL SPS. Z.div_mod_to_equations. lia.
      + apply (FK a Ha NWK). right. exists a'. split; [exact FKa|].
        rewrite Ea. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, shadow_of, SHB. lia.
  Qed.

  (** a K_DEF slot's stream: 16 bytes into a payload block of the library arena (its membership kept) *)
  Lemma slot_pay4A : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (LA LBL : list ablk3) (errv : word) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv : Z),
    MemInvAo LIB hp AI glob_shzA F RNG d s m c LA LBL errv ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    exists (p : aptrA) A k, In (p, A, k) (lib_arenaA LA) /\ pv = A + 16 /\ 128 <= k.
  Proof.
    intros F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL.
    pose proof MO as (_ & _ & _ & _ & _ & _ & LR & _). destruct LR as [HA LX].
    pose proof LX as (_ & (_ & SLOTS) & _).
    pose proof (SLOTS (N.to_nat slot) ltac:(lia)) as SR0.
    rewrite <- !nthN_nth in SR0. rewrite NTH, PWSL in SR0.
    unfold slot_repA in SR0. cbn [h_p h_kind h_n] in SR0.
    destruct SR0 as (_ & _ & (blk & INB & EPV & BSZ) & _).
    destruct blk as [[p A] k]. unfold ab3_addr, ab3_size in EPV, BSZ. cbn [fst snd] in EPV, BSZ.
    exists p, A, k. split; [exact (LibRepAP.pay_arenaA_sub _ _ INB)|]. split; [exact EPV| lia].
  Qed.

  (** the outside of a stream's footprint list, piece by piece *)
  Lemma outside_strm4 : forall L pv ds a, ~ (pv <= a < pv + 112) -> ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a ->
    outside (ZdStmtA.strm_ivlsA L pv ds) a.
  Proof.
    intros L pv ds a NS NB. apply outside_ofF4p. constructor; [cbn [fst snd]; exact NS|].
    apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E Ha. apply NB. exists b, blk. cbn [fst snd] in Ha.
    split; [exact Hb|]. split; [exact E| exact Ha].
  Qed.
End Par4L.

(** deflate() keeps the stream's blocks (U's A10_push.deflate_gm_blks at LibRepA.def_blksA) *)
Lemma deflate_gm_blksA : forall gzh ds zc fl ds' zr, DeflateGz.deflate_gm gzh ds zc fl = (ds', zr) ->
  Deflate.deflateStateCheck ds = false -> LibRepA.def_blksA ds' = LibRepA.def_blksA ds.
Proof.
  intros gzh ds zc fl ds' zr E D.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZDefKeepG.deflate_gm_facts _ _ _ _ _ _ E D) as [B _].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflInvBk.bk in B. injection B as E1 E2 E3 E4 E5 _ _ _.
  unfold LibRepA.def_blksA. rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

(** the stream's (start, length) rows from its (lo, hi) intervals: apart from the free stack *)
Lemma rngs_apart10 : forall L pv ds lo sp,
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (ZdStmtA.strm_ivlsA L pv ds) ->
  Forall (fun r => fst r + snd r <= lo \/ sp <= fst r) (ZcDeflStmtA.strm_rngsA L pv ds).
Proof.
  intros L pv ds lo sp H. unfold ZdStmtA.strm_ivlsA, ZcDeflStmtA.strm_rngsA, ZdDeflRepA.blk_ivlsA in *.
  apply Forall_cons_iff in H as [H1 H2]. constructor; [cbn [fst snd] in *; lia|].
  clear H1. revert H2. generalize (LibRepA.def_blksA ds) as ids.
  induction ids as [|b ids IH]; intros H2; cbn [flat_map] in *; [constructor|].
  destruct (L b) as [blk|]; cbn [app] in *.
  - apply Forall_cons_iff in H2 as [H3 H4]. constructor; [cbn [fst snd] in *; lia| exact (IH H4)].
  - exact (IH H2).
Qed.

(** an address of the stream's rows: the z_stream or one of its blocks (A4_parLA.in_rngs_XoA without the output) *)
Lemma in_rngs_strm10 : forall L pv ds a, MemRel.in_franges (ZcDeflStmtA.strm_rngsA L pv ds) a ->
  pv <= a < pv + 112 \/ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a.
Proof.
  intros L pv ds a. unfold ZcDeflStmtA.strm_rngsA. cbn [MemRel.in_franges]. intros [H|H]; [left; lia|]. right.
  assert (G : forall ids, (forall b, In b ids -> In b (LibRepA.def_blksA ds)) ->
             MemRel.in_franges (flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end)
                                         ids) a -> LibRepA.fp_blksA L (LibRepA.def_blksA ds) a).
  { induction ids as [|b ids IH]; intros SUB R; cbn [flat_map MemRel.in_franges] in R; [destruct R|].
    revert R. destruct (L b) as [blk|] eqn:E; cbn [app MemRel.in_franges]; intros R.
    - destruct R as [R|R].
      + exists b, blk. split; [apply SUB; left; reflexivity|]. split; [exact E|].
        unfold ab3_addr, ab3_size. exact R.
      + apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R].
    - apply IH; [intros b' Hb'; apply SUB; right; exact Hb'| exact R]. }
  exact (G (LibRepA.def_blksA ds) (fun b Hb => Hb) H).
Qed.

(** a row property of the stream's blocks' rows, block by block *)
Lemma blk_rngs_forall10 : forall (L : N -> option ablk3) ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (snd (fst blk), snd blk)) ->
  Forall P (flat_map (fun b => match L b with Some blk => [(snd (fst blk), snd blk)] | None => [] end) ids).
Proof.
  intros L ids P H. induction ids as [|b ids IH]; cbn [flat_map]; [constructor|].
  destruct (L b) as [blk|] eqn:E; cbn [app].
  - constructor; [exact (H b blk (or_introl eq_refl) E)| apply IH; intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E')].
  - apply IH; intros b' blk' Hb' E'; exact (H b' blk' (or_intror Hb') E').
Qed.

(** the shadow window of a prefix of a slice *)
Lemma wsr_sub10 : forall RNG P k n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P k -> 0 <= P ->
  0 <= n <= k -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.
Proof.
  intros RNG P k n H P0 N. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in *.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact H| lia|].
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
  rewrite ?Z.shiftr_div_pow2 by (Z.div_mod_to_equations; lia). change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

(** franges and intervals, piece by piece *)
Lemma in_franges_app10 : forall F1 F2 a, MemRel.in_franges (F1 ++ F2) a -> MemRel.in_franges F1 a \/ MemRel.in_franges F2 a.
Proof.
  induction F1 as [|[l n] F1 IH]; intros F2 a H; cbn [app MemRel.in_franges] in *; [right; exact H|].
  destruct H as [H|H]; [left; left; exact H|]. destruct (IH F2 a H) as [X|X]; [left; right; exact X| right; exact X].
Qed.
Lemma outside_app_inv10 : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H; cbn [app outside] in *; [split; [exact I| exact H]|].
  destruct H as [H1 H2]. destruct (IH W2 x H2) as [X1 X2]. split; [split; [exact H1| exact X1]| exact X2].
Qed.
(** outside the stream's intervals: off its (start, length) rows *)
Lemma strm_out10 : forall L pv ds a, outside (ZdStmtA.strm_ivlsA L pv ds) a ->
  ~ MemRel.in_franges (ZcDeflStmtA.strm_rngsA L pv ds) a.
Proof.
  intros L pv ds a. unfold ZdStmtA.strm_ivlsA, ZcDeflStmtA.strm_rngsA, ZdDeflRepA.blk_ivlsA.
  cbn [outside MemRel.in_franges]. intros [H0 H]. intros [R|R]; [lia|]. revert H R.
  generalize (LibRepA.def_blksA ds) as ids. induction ids as [|b ids IH]; cbn [flat_map]; intros H R; [exact R|].
  destruct (L b) as [blk|]; cbn [app outside MemRel.in_franges] in H, R.
  - destruct H as [H1 H2]. destruct R as [R|R]; [lia| exact (IH H2 R)].
  - exact (IH H R).
Qed.

(** the two zlength's in scope (Prelim's and ZIface's), unfolded for lia (A_ipushCA's zl) *)
Ltac zl10 := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength,
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *.
(** a goal by [t], or by [t] after unfolding the two zlength's *)
Ltac zt10 t := first [ solve [ t ] | solve [ zl10; t ] ].
(** a disjunctive fact kept out of every lia's case split until a goal unfolds it (A_ipushCA's HIDE20) *)
Definition HIDE10 (P : Prop) : Prop := P.
Ltac hide10 H := let T := type of H in change (HIDE10 T) in H.


Section DPushSiteAProof.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation LIBX := (LibRepA.librepAx ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  #[local] Abbreviation hp := LibRepA.hpA.
  #[local] Abbreviation srep_defA := ZdRepA.srep_defA.
  #[local] Abbreviation srep_infA := ZiRepA.srep_infA.
  #[local] Abbreviation trepA := ZtRepA.trepA.
  #[local] Abbreviation tfpA := ZtRepA.tfpA.
  (**                   dfl10A's Section, DUA -> DUAU (closers in the header) *)
  Hypothesis DEFLG : ZdDeflW4A.deflate_hkGA AI ZRepA.HKA_FA.
  Hypothesis REFILEO : A_refileOS.refile_def_outA_stmt srep_defA srep_infA trepA tfpA hp AI glob_shzA.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_hb_a AI.
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_geo_a AI.
  Hypothesis GS_TT : forall L RNG st LB m, AHEAPa L RNG st LB m -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.trees_tab_shz m.
  Hypothesis GS_CK : forall m, glob_shzA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.

  (** NEW: the invariant at a re-filed D-state back at the old one, when the library part does not read the D-state:
      vm_rel / vm_wf (memory-free) from the pre, every other conjunct the same (sd_h touches d_h only) *)
  Lemma minvo_backA : forall (LIBF : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) F RNG (d : DS) slot z' ds' n s
      (m' : mem) c LA LBL errv,
    MemInvAo LIBF hp AI glob_shzA F RNG (A_refileS.refile_dA d slot z' ds' n) s m' c LA LBL errv ->
    vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    (forall m0 ps LA0 LBL0, LIBF m0 (A_refileS.refile_dA d slot z' ds' n) ps LA0 LBL0 -> LIBF m0 d ps LA0 LBL0) ->
    MemInvAo LIBF hp AI glob_shzA F RNG d s m' c LA LBL errv.
  Proof.
    intros LIBF F RNG d slot z' ds' n s m' c LA LBL errv (V & REL & WF & CH & SCR & HP & LR & REST) R0 W0 LL.
    exact (conj V (conj R0 (conj W0 (conj CH (conj SCR (conj HP (conj (LL _ _ _ _ LR) REST))))))).
  Qed.

  (** NEW: dinv after a slot's entry is replaced by a non-free entry in range *)
  Lemma dinv_setA : forall (d : DS) slot (e : handle zobj), dinv d -> 0 <= h_kind e <= 64 -> 0 <= h_n e < 2^64 ->
    h_kind e <> 0 -> hbytes_ok e -> dinv (sd_h d (set_nthN slot (d_h d) e)).
  Proof.
    intros d slot e [WF LIVE AR H0 BY IDS] K1 N1 K0 HB.
    destruct WF. constructor; try assumption.
    - constructor; try assumption.
      + rewrite length_set_nthN. assumption.
      + rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [assumption| split; assumption].
    - rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; [assumption|]. intros E. exfalso. exact (K0 E).
    - rewrite set_nthN_set_nth. apply LibInvD.Forall_set_nth; assumption.
  Qed.

  (** dfl10A (DUA A10_topDA l.193-594) at the AU frame: deflate(s, flush) and the re-file, from the site's jal to its return *)
  Lemma dflA_r2 : forall (F : actxA) (FR : bvmap 5 word) (fc : bv 32) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hn pv DI DO oc fl : Z) (inb : list Z)
      (Q : machine_state -> Prop)
      (ra x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    actx_siteA F -> fpA F RNG -> MemInvAc LIB hp AI glob_shzA F RNG d s m c -> dinv d -> frm0 fc ->
    (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> bv_unsigned ra mod 2 = 0 ->
    0 <= oc <= 16384 -> 0 <= fl <= Z_TREES -> zlength inb <= 8192 -> Forall (fun b => 0 <= b < 256) inb ->
    ZdDeflRepA.zs_cursorsA m pv DI (zlength inb) DO oc ->
    rw_cells psegs m AddrAU.d_sc_in [C8 (wz DI)] -> rw_cells psegs m AddrAU.d_sc_out [C8 (wz DO)] ->
    0 <= DI < 2^64 -> 0 <= DO < 2^64 -> bytes_at psegs m DI (to_bytes inb) ->
    (forall (m' : mem) (fc' : bv 32) (ds' : deflate_state) (zr : ZRet) (LA LBL : list ablk3) (errv : word)
            (HA : Z -> option Z) (q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word),
       DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb oc z) fl = (ds', zr) ->
       MemInvAo (fun m0 (_ : DS) ps0 LA0 LBL0 =>
                   LIB m0 (A_refileS.refile_dA d slot (zr_strm zr) ds' (Z.lor hn 256)) ps0 LA0 LBL0) hp AI glob_shzA
                F RNG (A_refileS.refile_dA d slot (zr_strm zr) ds' hn) s m' c LA LBL errv ->
       LIBX m' (A_refileS.refile_dA d slot (zr_strm zr) ds' (Z.lor hn 256)) (pws c) LA LBL HA ->
       dinv (A_refileS.refile_dA d slot (zr_strm zr) ds' hn) -> frm0 fc' -> mem_inv psegs m' ->
       presFA AI F (winVA F) m m' ->
       (forall A cs, 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi -> rw_cells psegs m A cs ->
                     rw_cells psegs m' A cs) ->
       -2^31 <= zr_rc zr < 2^31 ->
       ZdDeflRepA.zs_cursorsA m' pv (DI + zr_consumed zr) (zlength inb - zr_consumed zr)
         (DO + zlength (zr_output zr)) (oc - zlength (zr_output zr)) ->
       (exists junk', rw_cells psegs m' DO [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                            CB (Z.to_nat (oc - zlength (zr_output zr))) junk']) ->
       0 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= oc ->
       Forall (fun b => 0 <= b < 256) (zr_output zr) ->
       evtF psegs RNG Q
         (MS (mkR ra (wz (ac_sp F)) x3 (wz RATP_A) q5 q6 q7 x8 x9
                  (wz (zr_rc zr)) q11 q12 q13 q14 q15 q16 q17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 q28 q29 q30 q31)
             FR (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    evtF psegs RNG Q
      (MS (mkR ra (wz (ac_sp F)) x3 (wz RATP_A) x5 x6 x7 x8 x9 (wz pv)
               (wz fl) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAU.f_deflate) fc None m (seg_rom psegs)).
  Proof.
    intros F FR fc RNG d s m c slot z ds hn pv DI DO oc fl inb Q ra x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 AOK FP MC DI0 FC SLT NTH PWSL RAE OCR FLR INL INB CUR SCI SCO DIR DOR
           BYI
           K.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                      & RT & SZ0 & SW & SHZV & GLOB & _).
    fold (LBa F LA LBL) in HP. destruct LR as [HA LX].
    pose proof (FGEO _ _ _ _ _ HP) as GEO.
    pose proof GEO as (G4096 & GBLK & GTOP & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ
      in GBLK, GTOP.
    set (L := bmapA (d_blocks d) LBL) in *.
    (* ---- the stream's block (in the library arena) ---- *)
    destruct (slot_pay4A AI glob_shzA F RNG d s m c LA LBL errv slot z ds hn pv MO SLT NTH PWSL)
      as (pb & Ab & kb & INLb & EPV & BSZ).
    assert (INLb' : In (pb, Ab, kb) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ INLb)).
    pose proof (blkA_range AI _ _ _ F LA LBL m (pb, Ab, kb) HP INLb') as (BKb & _ & BTb).
    unfold ab3_addr, ab3_size in BKb, BTb. cbn [fst snd] in BKb, BTb.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BKb.
    (* ---- the scratch layer: sc_in's block (p1, A1, 8208), sc_out's (p2, A2, 16400) ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & S1c & S2c & S3c & S4c & J1 & J2 & J3).
    assert (TL3 : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)])
      by (rewrite ELA; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_pendGLA.scr3_tailA).
    assert (HBO : In (p2, A2, 16400) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    assert (HBI : In (p1, A1, 8208) (scr_tailA LA)) by (rewrite TL3; cbn; tauto).
    assert (INO : In (p2, A2, 16400) LA) by exact (In_scr_tailA _ _ HBO).
    assert (INI : In (p1, A1, 8208) LA) by exact (In_scr_tailA _ _ HBI).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p2, A2, 16400) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INO)) as (BKo & BSo & BTo).
    pose proof (blkA_range AI _ _ _ F LA LBL m (p1, A1, 8208) HP
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact INI)) as (BKi & BSi & BTi).
    unfold ab3_addr, ab3_size in BKo, BSo, BTo, BKi, BSi, BTi. cbn [fst snd] in BKo, BSo, BTo, BKi, BSi, BTi.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BKo, BKi.
    (* the blocks' and the fake region's lower bounds, then their two-band facts hidden from every lia *)
    assert (BKb0 : AddrAU.img_hi <= Ab) by (clear - BKb; lia).
    assert (BKo0 : AddrAU.img_hi <= A2) by (clear - BKo; lia).
    assert (BKi0 : AddrAU.img_hi <= A1) by (clear - BKi; lia).
    assert (GBLK0 : AddrAU.img_hi <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F)) by (clear - GBLK; lia).
    hide10 BKb. hide10 BKo. hide10 BKi. hide10 GBLK.
    assert (EO : DO = A2 + 16).
    { pose proof (C8_detO m _ _ _ SCO (proj1 S2c)) as E.
      apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in E. rewrite !Z.mod_small in E by lia. lia. }
    assert (EI : DI = A1 + 16).
    { pose proof (C8_detO m _ _ _ SCI (proj1 S1c)) as E.
      apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
      change (2 ^ Z.of_N 64) with (2 ^ 64) in E. rewrite !Z.mod_small in E by lia. lia. }
    subst DO DI.
    (* the output: the first oc bytes of sc_out's payload *)
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 j2 [] [Z.to_nat oc; Z.to_nat (16384 - oc)] J2
                  ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia;
                        replace (oc + (16384 - oc)) with 16384 by lia; reflexivity)) as J2s.
    cbn [mk_CB_cells app] in J2s.
    lazymatch type of J2s with rw_cells _ _ _ (CB _ ?x1 :: CB _ ?x2 :: _) => set (jh := x1) in J2s; set (jt := x2) in J2s end.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A2 + 16)
                         [CB (Z.to_nat oc) jh] [CB (Z.to_nat (16384 - oc)) jt]) J2s) as [JO _].
    (* the two scratch blocks apart from every other block *)
    assert (APX : forall q B k, In (q, B, k) (scr_tailA LA) -> forall b, In b (ac_lb F ++ lib_arenaA LA ++ LBL) ->
                  ab3_addr b + ab3_size b <= B \/ B + k <= ab3_addr b).
    { intros q B k HX b Hb.
      assert (NEb : to_ablock (q, B, k) <> to_ablock b)
        by (apply (scr_neqA AI _ _ _ F LA LBL m _ _ HP HX); apply in_or_app; left; apply in_map; exact Hb).
      assert (Hb' : In b (ac_lb F ++ LA ++ LBL)).
      { apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [apply in_or_app; left; exact Hb|].
        apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; right; apply in_or_app;
          [left; exact (In_lib_arenaA _ _ Hb)| right; exact Hb]. }
      pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ HP
                    (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (In_scr_tailA _ _ HX))))))
                    (In_LBa_l _ _ _ _ Hb') NEb) as D.
      destruct b as [[q0 B0] k0].
      cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
        in D. cbn [fst snd] in D. unfold ab3_addr, ab3_size. cbn [fst snd]. lia. }
    pose proof (APX _ _ _ HBO (pb, Ab, kb) ltac:(apply in_or_app; right; apply in_or_app; left; exact INLb)) as APS.
    pose proof (APX _ _ _ HBI (pb, Ab, kb) ltac:(apply in_or_app; right; apply in_or_app; left; exact INLb)) as APSi.
    unfold ab3_addr, ab3_size in APS, APSi. cbn [fst snd] in APS, APSi.
    assert (NEio : to_ablock (p1, A1, 8208) <> to_ablock (p2, A2, 16400))
      by (intros E; cbn [to_ablock] in E; injection E; intros; lia).
    pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ HP
                  (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl INI)))))
                  (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl INO))))) NEio) as DIO.
    cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
      in DIO.
    cbn [fst snd] in DIO.
    hide10 APS. hide10 APSi. hide10 DIO.
    assert (BLB : forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> In blk LBL)
      by (intros b blk _ E; exact (LibRepAP.bmapA_In _ _ _ _ E)).
    assert (APB : forall q B k, In (q, B, k) (scr_tailA LA) ->
                  forall a, B <= a < B + k -> ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a).
    { intros q B k HX a Ha (b & blk & Hb & E & Ra).
      pose proof (APX _ _ _ HX blk ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLB b blk Hb E))) as X.
      lia. }
    (* ---- the slot's table facts (the library's ztinv) ---- *)
    pose proof LX as (_ & (TR & SLOTS) & _ & _ & SAPT & _ & HL & _ & _ & ZTI & _).
    pose proof ZTI as (_ & _ & DGN & _ & _ & _ & DGX & _ & _ & _ & DHP).
    assert (INE : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite HL; lia).
    assert (EPE : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite <- nthN_nth, NTH; reflexivity).
    pose proof (DGN _ z ds INE EPE) as GZ.
    pose proof (DHP _ z ds INE EPE) as DH. pose proof DH as (HDRP & _).
    assert (INC : forall b, In b LA -> In (to_ablock b) (LBa F LA LBL))
      by (intros b Hb; apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (DCFG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflPremA.dcfg_okA m).
    { split.
      - intros i Hi. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ m HP i Hi).
      - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobRelroA.cfg_shz_artA m
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ m HP)). }
    (* the stream's footprint: the struct and the state blocks, every one in LBL, above the image, below ATOP *)
    assert (FWL : Forall (fun iv : Z * Z => snd iv <= ATOP /\ AddrAU.img_hi <= fst iv) (ZdStmtA.strm_ivlsA L pv ds)).
    { constructor.
      - cbn [fst snd]. lia.
      - apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E. cbn [fst snd].
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (BLB b blk Hb E))) as (X1 & _ & X2).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in X1. lia. }
    (* the tables' footprint misses the stream, its blocks, the output with the byte below it, and the free stack *)
    assert (TFA : forall a, 0 <= a < 2^64 -> tfpA (d_t d) LA HA a ->
                  outside (ZdStmtA.strm_ivlsA L pv ds ++ [(A2 + 16 - 1, A2 + 16 + oc); (ac_lo F, ac_sp F)]) a).
    { intros a Ra TA. pose proof (ZtRepLawsA.trepA_fp m (d_t d) LA HA a TR TA) as [IH|(b & Hb & Rb)].
      - unfold ihdr_rangeA in IH. apply A8_tailA.outside_appA.
        + apply outside_ofF4p. eapply Forall_impl; [| exact FWL]. intros [l h] (X1 & X2) X3. cbn [fst snd] in *.
          lia.
        + cbn [outside]. repeat split; try exact I; lia.
      - apply A8_tailA.outside_appA.
        + apply outside_strm4.
          * intros Rs. apply (SAPT (N.to_nat slot) a ltac:(lia)); [rewrite EPE; reflexivity| |exact TA].
            rewrite <- nthN_nth, PWSL. unfold fp_strmA. exact Rs.
          * intros (b' & blk & Hb' & E & Ra'). pose proof (BLB b' blk Hb' E) as INbl.
            assert (NEq : to_ablock b <> to_ablock blk)
              by exact (la_lbl_neq4 AI _ _ _ F LA LBL m b blk HP (In_lib_arenaA _ _ Hb) INbl).
            pose proof (blkA_disjoint AI _ _ _ F LA LBL m _ _ HP
                          (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (In_lib_arenaA _ _ Hb))))))
                          (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror INbl))))) NEq) as D.
            destruct b as [[q0 B0] k0], blk as [[q1 B1] k1].
            cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D.
            unfold in_ablk3, ab3_addr, ab3_size in *. cbn [fst snd] in *. lia.
        + pose proof (APX _ _ _ HBO b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as X.
          pose proof (blkA_range AI _ _ _ F LA LBL m b HP
                        ltac:(apply in_or_app; right; apply in_or_app; left; exact (In_lib_arenaA _ _ Hb))) as (_ & _ & X2).
          unfold in_ablk3, ab3_addr, ab3_size in *. cbn [outside]. repeat split; try exact I; lia. }
    assert (TRK : forall m' : mem, munch (ZdStmtA.strm_ivlsA L pv ds ++ [(A2 + 16 - 1, A2 + 16 + oc);
                                                                       (ac_lo F, bv_unsigned (wz (ac_sp F)))]) m m' ->
                                    wmono psegs m m' -> trepA m' (d_t d) LA HA).
    { intros m' MU' WM'. rewrite unsigned_lit in MU' by lia.
      apply (ZtRepLawsA.trepA_frame m m' (d_t d) LA HA TR). intros a Ra TA. split; [| apply WM'].
      apply MU'. rewrite Mem.wa_unsigned by lia. exact (TFA a Ra TA). }
    (* ---- the slices of the two scratch payloads ---- *)
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p2 A2 16400 (A2 + 16) 16384 HP (INC _ INO) ltac:(lia) ltac:(lia) ltac:(lia))
      as (SZO & AWO & RO & WSO).
    destruct (A_ksiteA.blk_factsK AI _ _ _ _ m p1 A1 8208 (A1 + 16) 8192 HP (INC _ INI) ltac:(lia) ltac:(lia) ltac:(lia))
      as (SZI & AWI & RI & WSI).
    (* ---- DEFL's premises at the call ---- *)
    destruct (A8_tailA.a8A_callpreA AI glob_shzA F RNG d s m c LA LBL errv HA slot z ds hn pv (ac_sp F)
                ZcDeflStmtA.DEFL_STACK_A ra fc AOK FP MO LX SLT NTH PWSL
                ltac:(unfold ZcDeflStmtA.DEFL_STACK_A; lia)
                ltac:(unfold ARM_STACK_A, ZcDeflStmtA.DEFL_STACK_A; lia) ltac:(lia)
                ltac:(clear - A32; Z.div_mod_to_equations; lia) RAE FC)
      as (SR & ZP & SA & ZF).
    (* r2 AU: the guard by the never-fires law over the stream's representation (DUA A10_topCA l.604-606's form) *)
    assert (GRD : ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (zlength inb) oc fl = false).
    { pose proof SR as SRx. unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz in SRx.
      destruct SRx as (_ & _ & _ & _ & _ & _ & RDI).
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdNoGuardU.rdi_deflate_bad_false _ ds z _ _ _ RDI). }
    pose proof ZP as (MI0 & RT0 & STK0 & LOS & IMGL & HML & SP47 & SP16 & SZK & RA2 & _).
    destruct (DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb oc z) fl)
      as [ds' zr] eqn:ESP.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_cut.
    { eapply (DEFLG (ac_L F) RNG (psa_m s) (LBa F LA LBL) m L HA (d_t d) LA (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds))
                FR fc) with (lo := ac_lo F) (pv := pv) (flush := fl) (inp := A1 + 16) (outp := A2 + 16) (out_cap := oc)
        (inb := inb) (z := z) (ds := ds) (junk := jh).
      - zt10 ltac:(exact SR).
      - zt10 ltac:(reflexivity).
      - zt10 ltac:(exact TR).
      - zt10 ltac:(exact TRK).
      - zt10 ltac:(exact HDRP).
      - zt10 ltac:(intros NZ; destruct GZ as [G0|(HIn & HN1 & HN2)]; [exfalso; exact (NZ G0)|];
                     split; [exact HIn|]; split; [exact HN1|]; split; [exact HN2| exact (DGX _ z ds INE EPE NZ)]).
      - zt10 ltac:(intros [[pq Aq] kq] Hq P n X1 X2 X3; cbn [fst snd] in X1, X2;
                     exact (A_ksiteA.blk_factsK AI _ _ _ _ m pq Aq kq P n HP (INC _ Hq) X1 X2 X3)).
      - zt10 ltac:(exact INC).
      - zt10 ltac:(apply Forall_forall; intros [[q B] k] Hq; pose proof (FHB _ _ _ _ _ q B k HP (INC _ Hq)) as X;
                     cbn [fst snd]; exact X).
      - zt10 ltac:(intros b blk Hb E; apply In_LBa_l; apply in_or_app; right; apply in_or_app; right;
                     exact (BLB b blk Hb E)).
      - zt10 ltac:(exists (to_ablock (pb, Ab, kb)); split; [exact (INC _ (In_lib_arenaA _ _ INLb))|]; cbn; lia).
      - zt10 ltac:(exact HP).
      - zt10 ltac:(pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FKA & _);
                     eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk_LBa AI); [exact HP | exact FKA]).
      - zt10 ltac:(pose proof FP as (_ & _ & _ & _ & FAKR & _); exact FAKR).
      - zt10 ltac:(unfold amem_rng, SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ;
                     unfold HIDE10 in GBLK; destruct GBLK as [GB|GB]; [left| right]; lia).
      - zt10 ltac:(clear - G4096; Z.div_mod_to_equations; lia).
      - zt10 ltac:(exact MI).
      - zt10 ltac:(exact RT).
      - zt10 ltac:(exact STK0).
      - zt10 ltac:(exact ALO).
      - zt10 ltac:(exact LOS).
      - zt10 ltac:(rewrite unsigned_lit by lia; pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & ATP & _); lia).
      - zt10 ltac:(exact SP16).
      - zt10 ltac:(exact SZK).
      - zt10 ltac:(rewrite unsigned_lit by (first [ (clear - ALO ALS AL AH AB47; lia) | lia ]); unfold stk_shw in SW |- *;
                     apply (ShadowKitA.shw_sub psegs m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
                     [unfold ARM_STACK_A; first [ (clear - ALO ALS AL AH AB47; lia) | lia ] | unfold ARM_STACK_A, ZcDeflStmtA.DEFL_STACK_A; first [ (clear - ALO ALS AL AH AB47; lia) | lia ]
                     | unfold ZcDeflStmtA.DEFL_STACK_A; first [ (clear - ALO ALS AL AH AB47; lia) | lia ] | unfold ZcDeflStmtA.DEFL_STACK_A; first [ (clear - ALO ALS AL AH AB47; lia) | lia ]
                     | unfold ARM_STACK_A; first [ (clear - ALO ALS AL AH AB47; lia) | lia ] | exact SW]).
      - zt10 ltac:(reflexivity).
      - zt10 ltac:(exact RA2).
      - zt10 ltac:(exact FC).
      - zt10 ltac:(exact (GS_TT _ _ _ _ m HP GLOB)).
      - zt10 ltac:(exact DCFG).
      - zt10 ltac:(exact (GS_CK m GLOB)).
      - zt10 ltac:(lia).
      - zt10 ltac:(lia).
      - zt10 ltac:(exact (rngs_apart10 L pv ds (ac_lo F) (bv_unsigned (wz (ac_sp F))) SA)).
      - zt10 ltac:(exact CUR).
      - zt10 ltac:(exact BYI).
      - zt10 ltac:(exact INB).
      - zt10 ltac:(lia).
      - zt10 ltac:(exact JO).
      - zt10 ltac:(lia).
      - zt10 ltac:(lia).
      - zt10 ltac:(lia).
      - zt10 ltac:(lia).
      - zt10 ltac:(lia).
      - zt10 ltac:(lia).
      - zt10 ltac:(rewrite unsigned_lit by lia; right; lia).
      - zt10 ltac:(rewrite unsigned_lit by lia; right; lia).
      - (* the output apart from the stream and from the input (APS, DIO) *)
        zl10. intros a Ha. split.
        + intros R. destruct (in_rngs_strm10 L pv ds a R) as [R1|R1].
          * unfold HIDE10 in APS. clear - Ha R1 APS EPV BSZ OCR. lia.
          * exact (APB _ _ _ HBO a ltac:(clear - Ha OCR; lia) R1).
        + unfold HIDE10 in DIO. clear - Ha DIO INL OCR. lia.
      - zt10 ltac:(pose proof (FHB _ _ _ _ _ p2 A2 16400 HP (INC _ INO)) as X;
                     unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in X;
                     intros a Ha; unfold FrameA.fake_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ;
                     cbn [MemRel.in_franges]; intros [R|[R|[]]]; [lia|];
                     unfold shadow_of, SHB in R; rewrite Z.shiftr_div_pow2 in R by lia; change (2 ^ 3) with 8 in R;
                     unfold HIGHMEM_LO in *; clear - R Ha BKo GBLK GTOP AH OCR; unfold HIDE10 in *; Z.div_mod_to_equations; lia).
      - zt10 ltac:(intros _; apply (slice_subA RNG m A1 8208);
                     [ intros P n X1 X2 X3; exact (A_ksiteA.blk_factsK AI _ _ _ _ m p1 A1 8208 P n HP (INC _ INI) X1 X2 X3)
                     | lia | lia ]).
      - zt10 ltac:(intros _; apply (slice_subA RNG m A2 16400);
                     [ intros P n X1 X2 X3; exact (A_ksiteA.blk_factsK AI _ _ _ _ m p2 A2 16400 P n HP (INC _ INO) X1 X2 X3)
                     | lia | lia ]).
      - zt10 ltac:(exact (rwin_of_winA m (A2 + 16) 16384 oc AWO
                            ltac:(lia) ltac:(lia))).
      - zt10 ltac:(exact (wsr_sub10 RNG (A2 + 16) 16384 oc WSO ltac:(lia) ltac:(lia))).
      - zt10 ltac:(eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RO| lia| lia]).
      - (* B: the input, sc_in's payload *)
        zl10. right. split; [lia|]. split; [lia|]. split.
        { intros a Ha R. destruct (in_rngs_strm10 L pv ds a R) as [R1|R1].
          - unfold HIDE10 in APSi. clear - Ha R1 APSi EPV BSZ INL. lia.
          - exact (APB _ _ _ HBI a ltac:(clear - Ha INL; lia) R1). }
        split.
        { pose proof (FHB _ _ _ _ _ p1 A1 8208 HP (INC _ INI)) as X.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in X.
          intros a Ha. unfold FrameA.fake_out, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
          cbn [MemRel.in_franges]. intros [R|[R|[]]].
          { clear - X Ha INL R. lia. }
          unfold shadow_of, SHB in R. rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R.
          unfold HIGHMEM_LO in *. clear - R Ha BKi GBLK GTOP AH INL. unfold HIDE10 in *. Z.div_mod_to_equations. lia. }
        split; [exact (rwin_of_winA m (A1 + 16) 8192
                         (Z.of_nat (length inb)) AWI ltac:(lia) ltac:(lia))|].
        split; [exact (wsr_sub10 RNG (A1 + 16) 8192 (Z.of_nat (length inb)) WSI ltac:(lia) ltac:(lia))|].
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RI| lia| lia].
      - zt10 ltac:(pose proof ZF as (_ & _ & _ & ZS & _); exact ZS).
      - zt10 ltac:(right; exists (to_ablock (p2, A2, 16400)); split; [exact (INC _ INO)|]; cbn; lia).
      - zt10 ltac:(unfold ZdDeflW4A.blk_rngsA; apply blk_rngs_forall10; intros b [[q B] k] Hb E;
                     pose proof (FHB _ _ _ _ _ q B k HP
                                   (In_LBa_l _ _ _ _ (in_or_app _ _ _ (or_intror (in_or_app _ _ _
                                      (or_intror (BLB b _ Hb E))))))) as X;
                     cbv beta; cbn [fst snd]; exact X).
      - zt10 ltac:(pose proof (FHB _ _ _ _ _ pb Ab kb HP (INC _ (In_lib_arenaA _ _ INLb))) as X;
                     unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FakeOkA.fake_okA; cbn [fst snd];
                     destruct X as [X|X]; [left; lia| right; left; lia]).
      - zt10 ltac:(pose proof FP as (FS1 & _); exact FS1).
      - zt10 ltac:(pose proof FP as (_ & FS2 & _); exact FS2).
      - zt10 ltac:(pose proof FP as (_ & _ & FS3 & _); exact FS3).
      - zt10 ltac:(pose proof FP as (_ & _ & _ & FS4 & _); exact FS4).
      - zt10 ltac:(unfold Z_NO_FLUSH, Z_TREES in *; lia).
      - zt10 ltac:(exact GRD). }
    cbv beta. intros ms1 PO. rewrite ESP in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & junk'
                    & -> & FC' & RCR & AG & FKK & SOME & MI' & RT' & ST' & SZ' & HP2 & TT' & DCF' & CK' & SREP' & EGZ
                    & HDRP' & CUR' & OUT' & CONR & OLEN & OBY).
    rewrite !unsigned_lit in ST', AG by lia.
    pose proof (ShadowKitA.wmono_grow psegs m m' SOME) as WM.
    set (W := ZdStmtA.strm_ivlsA L pv ds ++ [(A2 + 16, A2 + 16 + oc)]) in *.
    (* the call's writes as intervals: the stream, the output, the fake region, the free stack *)
    assert (MU : munch ((W ++ ZdParamsStmtA.fake_ivlsA (ac_L F)) ++ [(ac_lo F, ac_sp F)]) m m').
    { intros x Hx. apply AG. intros R.
      destruct (outside_app_inv10 _ _ _ Hx) as [Hx1 Hx2]. destruct (outside_app_inv10 _ _ _ Hx1) as [HW HF].
      subst W. destruct (outside_app_inv10 _ _ _ HW) as [HS HO].
      cbn [outside] in Hx2, HO. unfold ZdParamsStmtA.fake_ivlsA in HF. cbn [outside] in HF.
      destruct (in_franges_app10 _ _ _ R) as [R1|R1]; [exact (strm_out10 L pv ds _ HS R1)|].
      cbn [app MemRel.in_franges] in R1. unfold FrameA.fake_out in R1. cbn [MemRel.in_franges] in R1.
      unfold ZcDeflStmtA.DEFL_STACK_A in *.
      destruct R1 as [R1|[R1|[R1|[R1|[]]]]]; clear - R1 HO HF Hx2 ALS; lia. }
    assert (FW : Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> A_refileOS.strm_XoA L pv ds (A2 + 16) oc a) W).
    { subst W. apply Forall_app. split.
      - constructor.
        + intros a Ha. left. left. unfold LibRepA.fp_strmA. cbn [fst snd] in Ha. lia.
        + apply A8_tailA.blk_ivlsA_forall. intros b blk Hb E a Ha. left. right. exists b, blk. cbn [fst snd] in Ha.
          split; [exact Hb|]. split; [exact E| exact Ha].
      - constructor; [intros a Ha; right; cbn [fst snd] in Ha; lia| constructor]. }
    pose proof (call_frame_fkA AI F RNG s LA LBL m m' (A_refileOS.strm_XoA L pv ds (A2 + 16) oc) W
                  (ZdParamsStmtA.strm_rngsA L pv ds ++ [(A2 + 16, oc)]) (ac_sp F) AOK HP GEO MU WM FW
                  ltac:(lia) FKK (in_rngs_XoA L pv ds (A2 + 16) oc)) as FRA.
    assert (HP' : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m') by exact HP2.
    assert (WIMG : Forall (fun iv : Z * Z => AddrAU.img_hi <= fst iv)
                     ((W ++ ZdParamsStmtA.fake_ivlsA (ac_L F)) ++ [(ac_lo F, ac_sp F)])).
    { subst W. apply Forall_app. split; [apply Forall_app; split; [apply Forall_app; split|]|].
      - eapply Forall_impl; [| exact FWL]. intros iv X. exact (proj2 X).
      - constructor; [cbn [fst]; lia| constructor].
      - unfold ZdParamsStmtA.fake_ivlsA. constructor; [cbn [fst]; lia| constructor; [| constructor]].
        cbn [fst]. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia.
        pose proof (Z.div_pos (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F)) (2 ^ 3) ltac:(lia)
                      ltac:(lia)). lia.
      - constructor; [cbn [fst]; lia| constructor]. }
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d)
      by exact (aef_cells_munchW _ m m' d AEF MU WM WIMG).
    assert (JO' : exists jo : list byte, rw_cells psegs m' (A2 + 16) [CB (Z.to_nat oc) jo]).
    { exists (to_bytes (zr_output zr) ++ junk').
      pose proof OUT' as [[OW _] _]. cbn in OW.
      eapply ZtRepLawsA.rw_cells_resplitA; [exact OUT'| | |].
      - cbn. unfold to_bytes in *. rewrite ?length_app, ?length_map in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *. intuition lia.
      - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
      - cbn [cells_size csize]. unfold to_bytes in *. rewrite ?length_map in *. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *. intuition lia. }
    pose proof SR as (dsq & _ & _ & _ & (LEG & _) & _).
    pose proof (deflate_gm_blksA _ _ _ _ _ _ ESP LEG) as EBLK.
    assert (WR : Z.abs (ds_wrap ds') = Z.abs (ds_wrap ds)).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdHdrpApiU.wr_deflate_gm
                    (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb oc z) fl) as X.
      rewrite ESP in X. exact X. }
    assert (DSTEP : ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) (Z.lor hn 256) ds')
      by (intros D; exact (A_deffU.dho_used (d_t d) hn ds ds' D HDRP' EGZ WR)).
    destruct (REFILEO F RNG d s m m' c LA LBL errv HA slot z (zr_strm zr) ds ds' hn (Z.lor hn 256) pv (ac_sp F)
                (A2 + 16) oc AOK MO LX DI0 SLT NTH PWSL SCO ltac:(lia) OCR ltac:(lia) ltac:(lia) FRA JO' HP' AEF' MI' RT'
                ST' SREP' EBLK EGZ DSTEP)
      as (MOr & PR & DIr & LXr).
    (* ---- what the continuation reads at m' ---- *)
    assert (IMGK : forall A cs, 0 <= A -> A + Z.of_nat (cells_size cs) <= AddrAU.img_hi -> rw_cells psegs m A cs ->
                                rw_cells psegs m' A cs).
    { intros A0 cs A00 AH0 CC. eapply rw_cells_transport; [exact CC| exact MU| exact WM|].
      apply disj_ofF4p. eapply Forall_impl; [| exact WIMG]. intros iv X. cbv beta in X. left. clear - X AH0. lia. }
    exact (K m' fc' ds' zr LA LBL errv HA t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' eq_refl MOr LXr DIr FC'
             MI' PR IMGK RCR CUR' (ex_intro _ junk' OUT') CONR OLEN OBY).
  Qed.

  (** the image cells sc_in / sc_out lie below the image's top (the AddrAU names are Notations: lia reads them) *)
  Ltac au_cell_lia := cbn [cells_size csize]; lia.

  Theorem deflate_push_siteA_r2_proof : deflate_push_siteA_r2.deflate_push_siteA_r2_stmt LIB hp AI glob_shzA.
  Proof.
    unfold deflate_push_siteA_r2.deflate_push_siteA_r2_stmt.
    intros F RNG d s m c slot z ds hnv inb cap flush sin sout x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC DI SLT NTH SCI SCO SINR SOUTR CUR BYI INB INL CAPR FLR SZK RA FRM.
    (* the pre's memory-free conjuncts (vm_rel, vm_wf) and the slot's n in range *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA0 & LBL0 & errv0 & MO0).
    pose proof MO0 as (_ & REL0 & WF0 & _).
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h d WF0) as VH. rewrite Forall_forall in VH.
      assert (INE : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len d WF0); lia).
      pose proof (VH _ INE) as (_ & X). rewrite <- nthN_nth, NTH in X. cbn [h_n] in X. exact X. }
    eapply (dflA_r2 F FR fc RNG d s m c slot z ds hnv (nthN slot (pws c) 0) sin sout cap flush inb _
              x1 (wz (ac_gp F)) x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              AOK FP MC DI FRM SLT NTH eq_refl RA CAPR ltac:(unfold Z_TREES; lia) INL INB CUR SCI SCO SINR SOUTR BYI).
    intros m' fc' ds' zr LA LBL errv HA q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 ESP MOr LXr DIr FC' MI' PR IMGK
      RCR CUR' (junk' & OUT') CONR OLEN OBY.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.
    unfold deflate_push_siteA_r2.dpush_postA_r2. rewrite ESP. cbv beta iota zeta.
    exists q5, q6, q7, q11, q12, q13, q14, q15, q16, q17, q28, q29, q30, q31, fc', m'.
    split; [reflexivity|]. split; [exact FC'|]. split; [exact RCR|]. split; [exact CONR|].
    split; [zl10; lia|]. split; [exact OBY|].
    split.
    { (* MemInvAcR at the OLD d: REFILEO's conjuncts back from refile_dA .. hnv (minvo_backA) *)
      unfold deflate_push_siteA_r2.MemInvAcR.
      apply (proj2 (MemInvAc_iff _ hp AI glob_shzA F RNG d s m' c)). exists LA, LBL, errv.
      exact (minvo_backA _ F RNG d slot (zr_strm zr) ds' hnv s m' c LA LBL errv MOr REL0 WF0 (fun _ _ _ _ X => X)). }
    split.
    { (* dinv at the library's n, hn | DEF_USED *)
      apply dinv_setA; [exact DI| cbn [h_kind]; unfold K_DEF; lia
                       | cbn [h_n]; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Bytes.lor_lt_pow2 hnv DEF_USED 64 HNR
                                              ltac:(unfold DEF_USED; lia))
                       | cbn [h_kind]; unfold K_DEF; lia | intros bs [E|E]; cbn [h_p] in E; discriminate E]. }
    split; [exact CUR'|].
    split.
    { (* the output's bytes: the first cell of the call's two *)
      assert (X : rw_cells psegs m' sout [CB (length (zr_output zr)) (to_bytes (zr_output zr))])
        by exact (proj1 (proj1 (Startup_kit.rw_cells_app psegs m' sout [CB (length (zr_output zr)) (to_bytes (zr_output zr))] _)
                                OUT')).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ X) as Xb. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app] in Xb.
      rewrite app_nil_r in Xb. exact Xb. }
    split; [apply IMGK; [au_cell_lia| au_cell_lia| exact SCI]|].
    split; [apply IMGK; [au_cell_lia| au_cell_lia| exact SCO]|].
    exact PR.
  Qed.
End DPushSiteAProof.
