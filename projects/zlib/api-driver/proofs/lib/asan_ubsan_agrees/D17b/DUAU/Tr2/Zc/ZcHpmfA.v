(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* EDITS (         ,                   ,                ): R1: the tables' block end -> (AddrAU.d_inflate_table__dext + 0x40) (l.155); R3: TD's Hx' 11-15 shadow indices -> addr! of the tables by name (the A port's form); R4: AddrEval import; R5: the comment's addresses become words. ALIGNED (                  ) with                                  1 x (AddrAU.d_inflate_table__dext + 0x40) -> -> (addr! (AddrAU.d_inflate_table__dext + 0x40)) ->. *)
(* EDITS PIN (         ,                 ; the     's        rule): 5 Section lemma(s) pinned with `Proof using` = the exact Section variables their proofs use (Set Suggest Proof Using      , round zcp2): HP_mfXZ [FBLK FSH], HP_mfIZ [FBLK FSH], HP_mfSIZ [FBLK FSH], HP_mfSHIZ [FBLK FSH], HP_enIZ [FBLK FSH]. Closed types unchanged by construction. *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                          (1 patches). G4's HP_mf / ITC at the zc heap-read premise HPZ (ITCZ, HP_mfXZ, HP_mfIZ, HP_mfSIZ, HP_mfSHIZ, HP_enIZ) on the both image: the template's text with the 12 token runs by which the laid both twin of its source                  differs from the ASan text (in 1 declarations: HP_mfXZ 12), each applied where this text's tokens are the source's, in the laid twin's own words; nothing else changes. *)
(* reloc14 4e2cc9cc7f357b04f97e25dff23d360d *)
(* unit-d            (zc item 6, piece Z6;           item 2): G4's HP_mf / ITC at THE zc HEAP-READ PREMISE ZcHpA.HPZ,
   the twin of g-residue's                  Section HPA (generated from its lines 160-379 by unit-d's                  ):
   - ITCZ: G4's ITC at HPZ, from ZcItBraA.itcall_ia_of_itableZ (InflA_ItBra's call at the punched scratch list);
   - HP_mfXZ: HPZ across a frame that may change MFRAMEA's ranges, the scratch ranges but keepA, and XW, as HP_mfX. The
     one change: the fake stack's header and flags lie apart from every range the frame lets change through DJM, which
     reads ia_fkapartZ: a range apart from the fake region, or (the z_stream / output) inside live fake frames, which
              's frame_blk_a keeps off the header and flags, and whose shadow lies below the fake region (ablk);
   - HP_mfIZ / HP_mfSIZ / HP_mfSHIZ / HP_enIZ: HP_mfI / HP_mfSI / HP_mfSHI / HP_enI at HPZ, through HP_mfXZ.
   The Section hypotheses are A_infwHPA's (ITF, FFIX, FSH, FBLK). NEW. *)
(* zlib 1.4 (              ,           ): the state block is 7176 bytes (HP_mfXZ's state line and its FIX case), as in
   A_infwHPA's 1.4 edition (its l.210 / l.241). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* AU: addr! (image values by name) *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateArms Inflate
  GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AInstanceF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import Callee6iaF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ItBra. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_infwHPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHpA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcItBraA.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Section HPZm.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** inflate_table's contract (       ) and the fake stack's fixed bytes across the heap (         's frame_fixed_a) *)
  Hypothesis ITF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.Callee6iaF.itable_run6aF AHEAPa.
  Hypothesis FFIX : forall L0 RNG0 RNG1 st0 st1 LB0 (m m' : word -> option byte),
    AHEAPa L0 RNG0 st0 LB0 m -> AHEAPa L0 RNG1 st1 LB0 m' ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L0 + 88 <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L0 + 97 -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a))
    /\ (forall c pos, 0 <= c < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FK_NCLS -> 0 <= pos < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes c ->
          m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L0 c pos)) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L0 c pos))).

  Theorem ITCZ : forall v RNG, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.itcall_ia v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG) RNG.
  Proof using ITF FFIX.
    intros v RNG C FP. apply itcall_ia_pack. intros (CST & FPK & SCR & DJF & NFB & _ & _) st.
    exact (ZcItBraA.itcall_ia_of_itableZ v C RNG FP AHEAPa ITF (ca_L v) st (ca_LB v) CST FPK SCR DJF NFB eq_refl eq_refl FFIX).
  Qed.

  (**          's laws over AI (DUA/FrameShA; for the instance FrameShA.frame_sh_AI_of / frame_blk_AI_of) *)
  Hypothesis FSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_sh_a AI.
  Hypothesis FBLK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameShA.frame_blk_a AI.

  (** HPI across a frame that may change MFRAMEA's ranges, the scratch ranges but keepA, and XW (in live blocks or in
      the fake region's shadow) *)
  Lemma HP_mfXZ : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte)
      (XW : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.ivl),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M -> Forall (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.xw_okI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v)) XW ->
    (forall x : word, M x <> None -> M' x <> None) ->
    (forall x : word,
       ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v) <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v + 32 <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v + 36)
       -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v)
       -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) <= bv_unsigned x
             < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK))
       -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v + 7176) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v + 112)
       -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v + put0 <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v + put1)
       -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside XW (bv_unsigned x)
       -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.scr_keepA v (bv_unsigned x) -> M' x = M x) ->
    0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M'.
  Proof using FBLK FSH.
    intros v RNG put0 put1 M M' XW C (HC & st & HM) HXB G E H0 H1. split; [exact HC|]. exists st.
    destruct HC as (CST & _ & _ & DJF & NFB & HCL & SCRF). destruct HM as [Hh T1 T2 T3 T4 Sw].
    pose proof (ic_fk _ _ _ _ _ CST) as GBLK. pose proof (ic_lb _ _ _ _ _ CST) as CLB.
    pose proof (ABase.ablk_lin _ _ GBLK) as (GL1 & GL2 & GL3 & GL4).
    (* zc: a byte of the fake stack's header / flag area in a range ia_fkapartZ covers is impossible: the range is
       apart from the fake region, or (the z_stream / output case) inside live fake frames, which frame_blk_a keeps
       off [al_fake + 88, al_fake + 36864), and whose shadow lies below the fake region (both ablk) *)
    assert (DJM : forall a0 n0, (ia_rdn v a0 n0 \/ (fa_ofA (ca_sp v) <= a0 /\ a0 + n0 <= ca_sp v)
                     \/ (a0 = ca_CSP v - IA_CSTK /\ n0 = IA_CSTK)
                     \/ (a0 = shadow_of (ca_CSP v - IA_CSTK) /\ n0 = Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK))) ->
              forall x, a0 <= x < a0 + n0 -> ABase.al_fake (ca_L v) + 88 <= x < ABase.al_fake (ca_L v) + 36864 ->
              in_franges (fake_out (ca_L v)) x -> False).
    { intros a0 n0 Hr x Hx Hm Hf. destruct (DJF a0 n0 Hr) as [D|(_ & K)]; [exact (D x Hx Hf)|].
      destruct (K x Hx) as [(cls & A & n & Hin & HA)|(x' & (cls & A & n & Hin & HA) & Ex)].
      - destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; cbn [ABase.ab_addr ABase.ab_size] in B; lia.
      - pose proof (ABase.ablk_lin _ _ (CLB _ Hin)) as AB. cbn [ABase.ab_addr ABase.ab_size] in AB.
        subst x. rewrite ShadowSym.shadow_of_div in Hm. change (2 ^ 3) with 8 in Hm.
        clear -AB HA Hm GBLK. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
        Z.to_euclidean_division_equations; lia. }
    (* the fake stack's fixed bytes: keepA's, and apart from every other range the frame lets change *)
    assert (FIX : forall a, ABase.al_fake (ca_L v) + 88 <= a < ABase.al_fake (ca_L v) + 36864 ->
              fk_metaA v a -> M' (Mem.wa a) = M (Mem.wa a)).
    { intros a Ha Hk.
      assert (Ua : bv_unsigned (Mem.wa a) = a).
      { apply Mem.wa_unsigned. unfold AFake_iface.FAKESZ in GL4. change (2 ^ 47) with 140737488355328 in GL4.
        change (2 ^ 64) with 18446744073709551616. lia. }
      assert (Fa : in_franges (fake_out (ca_L v)) a)
        by (unfold fake_out; cbn [in_franges]; left; unfold AFake_iface.FAKESZ; lia).
      apply E; rewrite Ua.
      - intros Hx. refine (DJM (fa_ofA (ca_sp v)) (ca_sp v - fa_ofA (ca_sp v)) _ a _ Ha Fa); [|lia].
        right. left. lia.
      - intros Hx. destruct NFB as [NFK|[_ NFR]].
        + destruct (NFK a ltac:(unfold IA_NFR; lia)) as (cls & A & n & Hin & Ha').
          destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; cbn [ABase.ab_addr ABase.ab_size] in B; lia.
        + exact (NFR a ltac:(unfold IA_NFR; lia) Fa).
      - intros Hx. refine (DJM (ca_CSP v - IA_CSTK) IA_CSTK _ a _ Ha Fa); [|lia].
        right. right. left. split; reflexivity.
      - intros Hx. refine (DJM (shadow_of (ca_CSP v - IA_CSTK)) (Z.of_nat (nshz (ca_CSP v - IA_CSTK) IA_CSTK)) _ a _ Ha Fa);
          [|lia].
        right. right. right. split; reflexivity.
      - intros Hx. refine (DJM (ca_S v) 7176 _ a _ Ha Fa); [|lia].
        left. unfold ia_rdn. right. right. right. left. lia.
      - intros Hx. refine (DJM (ca_ZP v) 112 _ a _ Ha Fa); [|lia].
        left. unfold ia_rdn. right. right. left. lia.
      - intros Hx. refine (DJM (ca_P0 v) (ca_NO v) _ a _ Ha Fa); [|lia].
        left. unfold ia_rdn. right. right. right. right. right. left. lia.
      - apply (xw_outsideI (ca_LB v) (ca_L v) XW a HXB).
        + intros b Hin. destruct (FBLK _ _ _ _ _ _ Hh Hin) as [B|B]; lia.
        + (* the fake region lies apart from its shadow *)
          clear -Ha GBLK. rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8.
          unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
          Z.to_euclidean_division_equations; lia.
      - right. right. right. exact Hk. }
    assert (HDR : AInstanceF.fk_hdr_same (ca_L v) M M').
    { intros a Ha. apply FIX; [lia | left; exact Ha]. }
    assert (FLG : AInstanceF.fk_flags_same (ca_L v) M M').
    { intros c pos Hc Hp. pose proof (AFake_iface.fk_flag_range (ca_L v) c pos Hc Hp).
      apply FIX; [lia|]. right. exists c, pos. split; [exact Hc|]. split; [exact Hp | reflexivity]. }
    (* the frame's ranges, XW, and the fake region with its shadow, as an agree_out list *)
    assert (HA : agree_out (ia_mf_rngs v ++ ivl_fr XW ++ fake_out (ca_L v)) M M').
    { intros x Hn.
      assert (Hn1 : ~ in_franges (ia_mf_rngs v) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; left; exact H).
      assert (Hn2 : ~ in_franges (ivl_fr XW) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; right; apply in_franges_appA; left; exact H).
      assert (Hn3 : ~ in_franges (fake_out (ca_L v)) (bv_unsigned x))
        by (intros H; apply Hn, in_franges_appA; right; apply in_franges_appA; right; exact H).
      clear Hn. unfold ia_mf_rngs in Hn1. cbn [in_franges] in Hn1.
      apply E; try (intros H; apply Hn1; lia).
      - exact (outside_of_frI XW _ Hn2).
      - left. intros Hin. exact (Hn3 (SCRF _ Hin)). }
    (* the static tables' shadows: apart from the frame's ranges (tab_sh_apartA), from every block (ablk) and from the
       fake region and its shadow (ablk) *)
    assert (TD : forall P n, AddrAU.d_inflate_table__lbase <= P -> P + n <= (addr! (AddrAU.d_inflate_table__dext + 0x40)) -> 0 < n ->
              disj_franges (ia_mf_rngs v ++ ivl_fr XW ++ fake_out (ca_L v)) (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n Hp1 Hp2 Hn x Hx Hin.
      (* zlib 1.4 (      ): the tables' shadow indices are their addresses >> 3 (by name in Hx' below)
         (the 1.3.1 indices were other values; the mover moved the addresses only) *)
      assert (Hx' : 2147450880 + addr! (AddrAU.d_inflate_table__lbase / 8) <= x
                    < 2147450880 + addr! ((AddrAU.d_inflate_table__dext + 0x40 - 1) / 8 + 1)).
      { rewrite ShadowSym.shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
        change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.to_euclidean_division_equations; lia).
        Z.to_euclidean_division_equations; lia. }
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin]; [exact (tab_sh_apartA v C P n Hp1 Hp2 Hn x Hx Hin)|].
      apply in_franges_appA in Hin. destruct Hin as [Hin|Hin].
      - destruct (xw_frI _ XW x HXB Hin) as ([lo hi] & [(b & Hb & B1 & B2)|[B1 B2]] & Bx); cbn [fst snd] in *.
        + pose proof (CLB b Hb) as AB. clear -Hx' B1 B2 Bx AB. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI in AB. lia.
        + clear -Hx' B1 B2 Bx GBLK. rewrite ShadowSym.shadow_of_div in B1, B2. change (2 ^ 3) with 8 in B1, B2.
          unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
          Z.to_euclidean_division_equations; lia.
      - unfold fake_out in Hin. cbn [in_franges] in Hin. rewrite ShadowSym.shadow_of_div in Hin.
        change (2 ^ 3) with 8 in Hin.
        clear -Hx' Hin GBLK. unfold ABase.ablk, ABase.KLS, ABase.AIMG_HI, AFake_iface.FAKESZ in *.
        Z.to_euclidean_division_equations; lia. }
    constructor.
    - refine (FSH (ca_L v) RNG st (ca_LB v) M M'
                (ivl_ne (ia_mf_ivls v) ++ XW ++ [(ABase.al_fake (ca_L v), ABase.al_fake (ca_L v) + AFake_iface.FAKESZ);
                                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (ABase.al_fake (ca_L v)),
                                          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (ABase.al_fake (ca_L v))
                                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen AFake_iface.FAKESZ)])
                Hh _ _ _ HDR FLG).
      + intros x Hout. apply outside_appI in Hout. destruct Hout as [Hout HoutF].
        apply outside_neI in Hout.
        apply outside_appI in HoutF. destruct HoutF as [OX HoutF].
        unfold ia_mf_ivls in Hout. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in Hout, HoutF.
        destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & _). destruct HoutF as (O8 & O9 & _).
        apply E; [exact O1 | exact O2 | exact O3 | exact O4 | exact O5 | exact O6 | intros Hp; apply O7; lia | exact OX |].
        left. intros Hin. apply SCRF in Hin. unfold fake_out in Hin. cbn [in_franges] in Hin.
        rewrite shad_shadow_ofI in O9. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen in O9.
        change (Z.shiftr AFake_iface.FAKESZ 3) with (AFake_iface.FAKESZ / 8) in O9. lia.
      + intros x Hx. exact (wview_grows _ M M' x G Hx).
      + apply Forall_app. split; [apply Forall_neI; refine (Forall_impl _ _ HCL); intros iv Hiv Hne; left; exact (Hiv Hne)|].
        apply Forall_app. split.
        * refine (Forall_impl _ _ HXB). intros iv [Hiv|[B1 B2]]; [left; right; left; exact Hiv|].
          right. right. rewrite shad_shadow_ofI. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen.
          change (Z.shiftr AFake_iface.FAKESZ 3) with (AFake_iface.FAKESZ / 8). lia.
        * constructor; [cbv beta; right; left; cbn [fst snd]; lia|].
          constructor; [cbv beta; right; right; cbn [fst snd]; lia|]. constructor.
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) HA (TD AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ M M' AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) HA (TD AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dbase 64 HA (TD AddrAU.d_inflate_table__dbase 64 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ M M' AddrAU.d_inflate_table__dext 64 HA (TD AddrAU.d_inflate_table__dext 64 ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - unfold stk_shw, shw, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at in *. destruct Sw as (A1 & A2 & A3).
      split; [exact A1|]. split; [exact A2|]. intros i Hi. exact (wview_grows s6a_segs M M' _ G (A3 i Hi)).
  Qed.

  (** G4's HP_mf: HPI across an arm's own writes MFRAMEA0 *)
  Theorem HP_mfIZ : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4Sa.MFRAMEA0 v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M'.
  Proof using FBLK FSH.
    intros v RNG put0 put1 M M' C HM (_ & G & E) H0 H1.
    refine (HP_mfXZ v RNG put0 put1 M M' [] C HM (Forall_nil _) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 _ _. exact (E x O1 O2 O3 O4 O5 O6 O7).
  Qed.

  (** the loop's KH (InflLoopTH6a): HPI across any arm's frame MFRAMEA *)
  Theorem HP_mfSIZ : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (put0 put1 : Z) (M M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M'.
  Proof using FBLK FSH.
    intros v RNG put0 put1 M M' C HM (_ & G & E) H0 H1.
    refine (HP_mfXZ v RNG put0 put1 M M' [] C HM (Forall_nil _) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 _ K. exact (E x O1 O2 O3 O4 O5 O6 O7 K).
  Qed.

  (** the header loop's KH (InflHdLoopATH): HPI across MFRAMEAH, the record's ranges in live blocks *)
  Theorem HP_mfSHIZ : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (hb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.hbufsA) (g : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gz_header) (put0 put1 : Z)
      (M M' : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.inblkI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) (fst iv) (snd iv - fst iv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.hfp_ivlsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v) hb g) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflHdSA.MFRAMEAH v hb g put0 put1 M M' -> 0 <= put0 -> put1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M'.
  Proof using FBLK FSH.
    intros v RNG hb g put0 put1 M M' C HB HM (_ & G & E) H0 H1.
    refine (HP_mfXZ v RNG put0 put1 M M' (hfp_ivlsA (ca_hd v) hb g) C HM
              (Forall_impl _ (fun iv H => or_introl H) HB) G _ H0 H1).
    intros x O1 O2 O3 O4 O5 O6 O7 OX K. exact (E x O1 O2 O3 O4 O5 O6 O7 (hfp_outsideA _ _ _ _ OX) K).
  Qed.

  (** the entry's change (InflA_En6a.en_F and the mode word: InflA_CallA's CKK premise form), from the stack_malloc
      return memory to the loop's entry: HPI kept, the hbuf frame's first 24 bytes in a live block and its shadow in the
      fake region's shadow *)
  Theorem HP_enIZ : forall (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (M M1 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_infwHPA.inblkI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_LB v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) 24 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v)) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v) + 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_L v)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ / 8 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_En6a.en_F v ++ [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v + 8, 4)]) M M1 -> (forall x, M x <> None -> M1 x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHpA.HPZ AI v RNG M1.
  Proof using FBLK FSH.
    intros v RNG M M1 C HM HB HS1 HS2 AG G.
    pose proof (ia_P0 v C) as (_ & _ & HNO & _).
    refine (HP_mfXZ v RNG 0 0 M M1 [(ca_NF v, ca_NF v + 24); (shadow_of (ca_NF v), shadow_of (ca_NF v) + 8)] C HM _ G _
              ltac:(lia) ltac:(lia)).
    - constructor; [left; cbn [fst snd]; replace (ca_NF v + 24 - ca_NF v) with 24 by lia; exact HB|].
      constructor; [right; cbn [fst snd]; lia|]. constructor.
    - intros x O1 O2 O3 O4 O5 O6 _ OX _. apply AG. unfold InflA_En6a.en_F.
      cbn [app in_franges OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.outside] in *.
      destruct OX as (OX1 & OX2 & _). intros [H|[H|[H|[H|[H|[]]]]]].
      + apply O1. lia.
      + apply OX1. lia.
      + apply OX2. lia.
      + apply O3. lia.
      + apply O5. lia.
  Qed.
End HPZm.
End FXG.
