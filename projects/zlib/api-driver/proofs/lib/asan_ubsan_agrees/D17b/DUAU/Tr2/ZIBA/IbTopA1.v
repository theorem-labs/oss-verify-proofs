(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/ZIBA/IbTopA1.v (unit-d (               ),           ; OWNERS: unit-d): the both port of
   ZIBA/IbTopA1.v. What changes: the Require lines and paths (Both); TAB_STMT's frame cell of `left` is FA + 376
   (the both IbCtx6a.ib_arm_post and IbArmL6a; ASan FA + 392), so TAB_STMT is RE-STATED. The template's comments
   below describe the ASan image. *)
(*            (ZIB_A, the top's heap record,           ): the heap predicate HP that inflateBack's loop carries
   (IbLoopA's Section variable) for the call's constants v: TABLE's record (J6A/ItRec6a.itb_mem at the callees' sp,
   over the caller's blocks LBk and `next`'s fake frame), the fake frame's flag pointer (the epilogue clears the flag
   through it), and the live blocks' bytes and the fake frames' shadow outside the four objects the call writes, as
   at the loop's start M0 (the frame rule's live-block half: TABLE's scratch frame lies in the fake region, which
   ib_mframeS leaves free). HPA_mf is IbLoopA's HP_mf for it; TAB_STMT is TABLE's arm in IbLoopA's form for this HP,
   with the call facts the top proves (       's to discharge from IbA_TabArmBra.tab_stepL_it). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabBra.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Notation FKBo c F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)).

Section Top1.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the live blocks' bytes and the fake frames' shadow, outside the state, the z_stream, the ctx and the window *)
  Definition hp_keep (v : ibcv) (LBk : list ABase.ablock) (M0 M : word -> option byte) : Prop :=
    forall a, 0 <= a < 2 ^ 64 ->
      (ABase.in_block LBk a \/ exists a', ABase.in_fake LBk a' /\ a = shadow_of a') ->
      ~ (bc_S v <= a < bc_S v + 7176) -> ~ (bc_ZP v <= a < bc_ZP v + 56) -> ~ (bc_CP v + 12 <= a < bc_CP v + 36) ->
      ~ (bc_CP v + 40 <= a < bc_CP v + 48) ->
      ~ (bc_W v <= a < bc_W v + bc_WN v) -> M (Z_to_bv 64 a) = M0 (Z_to_bv 64 a).

  Definition HPA (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ABase.ablock) (v : ibcv)
             (M0 M : word -> option byte) : Prop :=
    itb_mem AHEAPa L RNG st (FKBo 0 (bc_NF v) :: LBk) (bc_CSP v) M
    /\ cell s6a_segs M (bc_NF v + 56) 8 (AFake_iface.fflag L 0 (bc_NF v))
    /\ hp_keep v LBk M0 M.

  (** the blocks of the heap list: below ATOP and in client memory (heap blocks by AI_block, fake frames inside the
      fake region by fake_flag_a); apart from `next`'s frame *)
  Lemma hp_blocks : forall L RNG st LBk v M,
    FrameFlagA.fake_flag_a AI -> ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    AHEAPa L RNG st (FKBo 0 (bc_NF v) :: LBk) M ->
    forall b, In b LBk ->
      ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b) /\ 0 <= ABase.ab_size b
      /\ ABase.ab_addr b + ABase.ab_size b <= ATOP
      /\ (ABase.ab_addr b + ABase.ab_size b <= bc_NF v \/ bc_NF v + 64 <= ABase.ab_addr b).
  Proof.
    intros L RNG st LBk v M FFA FKA HA b Hb.
    pose proof (AMalloc_iface.AI_block_bounds AI L RNG st _ M b HA (or_intror Hb)) as (B1 & B2 & B3).
    pose proof (AMalloc_iface.AI_blocks_nodup AI L RNG st _ M HA) as ND.
    assert (NE : FKBo 0 (bc_NF v) <> b) by (intros E; subst b; inversion ND; contradiction).
    pose proof (AMalloc_iface.AI_blocks_disjoint AI L RNG st _ M _ _ HA (or_introl eq_refl) (or_intror Hb) NE) as DJ.
    cbn [ABase.ab_addr ABase.ab_size] in DJ. unfold AFake_iface.fk_fsize in DJ. change (2 ^ (6 + 0)) with 64 in DJ.
    split; [| split; [exact B2 | split; [exact B3 | lia]]].
    destruct b as [[p | c] A n].
    - pose proof (AMalloc_iface.AI_block AI L RNG st _ M p A n HA (or_intror Hb)) as (_ & (AB1 & _) & _).
      exact AB1.
    - pose proof (FFA L RNG st _ M c A n HA (or_intror Hb)) as (_ & _ & _ & _ & _ & _ & _ & F1 & F2).
      cbn [ABase.ab_addr ABase.ab_size]. eapply ABase.ablk_sub; [exact FKA | lia | lia].
  Qed.

  Lemma HPA_mf : forall L RNG st LBk v M0, ATOP + 16384 <= bc_CSP v -> bc_CSP v = fa_of (bc_sp v) ->
    ibctx v -> FrameFlagA.fake_flag_a AI ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    Forall (fun iv => AMalloc_iface.aclient_range CI (FKBo 0 (bc_NF v) :: LBk) (ATOP + 4096) (fst iv) (snd iv - fst iv))
           (ib_mf_ivls v) ->
    forall M M', HPA L RNG st LBk v M0 M -> ib_mframe v M M' -> HPA L RNG st LBk v M0 M'.
  Proof.
    intros L RNG st LBk v M0 HQ CSPe C FFA FKA HCL M M' (HI & HF & HK) MF.
    pose proof (itb_mem_mf v C AHEAPa CI (FrameHeapA.aheap_frame_of_AI AI) _ HCL L RNG st M M' HI MF) as HI'.
    pose proof (mf_agree v M M' MF) as AG.
    pose proof (im_heap _ _ _ _ _ _ _ HI) as HA.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CQ1 & CQ2 & CQ3). pose proof (bx_CShi v C) as CShi.
    pose proof (bx_d_fN v C) as DfN. pose proof (bx_d_NC v C) as DNC.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    assert (ShC : shadow_of (ATOP) <= shadow_of (bc_CSP v - 16384)).
    { rewrite !ShadowSym.shadow_of_div. apply Z.add_le_mono_r. apply Z.div_le_mono; [lia|].
      lia. }
    split; [exact HI'|]. split.
    - (* the flag pointer: `next`'s frame lies outside every range an arm writes but next *)
      eapply cell_agree_out; [exact AG | | lia | lia | exact HF].
      intros x Hx Hin. unfold ib_mf_rngs, IB_CSTK in Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      pose proof (fun H => proj2 (proj2 (bx_d_sS v C x H))) as XS. pose proof (fun H => proj2 (proj2 (bx_d_sZ v C x H))) as XZ.
      pose proof (fun H => proj2 (proj2 (bx_d_sC v C x H))) as XC. pose proof (fun H => proj2 (proj2 (bx_d_sW v C x H))) as XW.
      unfold IB_NFR in XS, XZ, XC, XW.
      assert (SHx : ~ (shadow_of (bc_CSP v - 16384) <= x < shadow_of (bc_CSP v - 16384)
                                                          + Z.of_nat (nshz (bc_CSP v - 16384) 16384))).
      { intros H. rewrite ShadowSym.shadow_of_div in ShC, H. unfold nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia. change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in H by (clear - CQ1 CQ2 CShi; unfold HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
        assert (E : bc_NF v + 64 <= 2147450880 \/ 17594333495296 <= bc_NF v) by (unfold amem_rng, SHB, HIGHMEM_LO in Am_N; lia).
        unfold HIGHMEM_LO in *. clear - H ShC E Hx CNF1 CNF2 ALo AHi CShi CQ2. Z.div_mod_to_equations. lia. }
      destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]; try lia; try (apply SHx; exact H);
        first [ (apply XS; lia) | (apply XZ; lia) | (apply XC; lia) | (apply XW; lia) ].
    - (* the live blocks and the fake frames' shadow: below ATOP, apart from `next`, in client memory *)
      intros a Ha Hb X1 X2 X3 X3' X4. rewrite <- (HK a Ha Hb X1 X2 X3 X3' X4).
      unfold Mem.wa in *. change (Z_to_bv 64 a) with (zw a). rewrite (AG (zw a)); [reflexivity|].
      rewrite u_zw_small by lia. unfold ib_mf_rngs, IB_CSTK. cbn [in_franges].
      destruct Hb as [(b & Hin & B1 & B2) | (a' & (c & A & n & Hin & B1 & B2) & ->)].
      + destruct (hp_blocks L RNG st LBk v M FFA FKA HA b Hin) as (BK1 & BK2 & BK3 & BK4).
        unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in BK1.
        assert (E : a < ATOP) by lia.
        assert (E2 : ~ (shadow_of (bc_CSP v - 16384) <= a < shadow_of (bc_CSP v - 16384)
                                                          + Z.of_nat (nshz (bc_CSP v - 16384) 16384))).
        { intros H. rewrite ShadowSym.shadow_of_div in ShC, H. unfold nshz in H. rewrite !Z.shiftr_div_pow2 in H by lia. change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in H by (clear - CQ1 CQ2 CShi; unfold HIGHMEM_LO in *; Z.div_mod_to_equations; lia).
          clear - H ShC BK1 B1 B2 ALo AHi CShi CQ2. unfold HIGHMEM_LO in CShi. Z.div_mod_to_equations. lia. }
        intros [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]; try lia; try (apply E2; exact H).
      + destruct (hp_blocks L RNG st LBk v M FFA FKA HA _ Hin) as (BK1 & BK2 & BK3 & BK4).
        cbn [ABase.ab_addr ABase.ab_size] in BK1, BK2, BK3, BK4.
        assert (E : shadow_of a' < shadow_of ATOP).
        { rewrite !ShadowSym.shadow_of_div. apply Z.add_lt_mono_r. change (2 ^ 3) with 8.
          pose proof (@ATOP_al16 rc) as AA. clear - B1 B2 BK3 ALo AA. Z.div_mod_to_equations. lia. }
        assert (E3 : 2147450880 <= shadow_of a' /\ shadow_of a' + 1 <= 17594333495296).
        { rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. clear - B1 B2 BK1 BK3 AHi. unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in *.
          Z.div_mod_to_equations. lia. }
        unfold amem_rng, SHB, HIGHMEM_LO in Am_F, Am_N, Am_C, Am_S, Am_Z, Am_P, Am_W.
        intros [H|[H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]]]; lia.
  Qed.

  (** TABLE's arm in IbLoopA's form (Hypothesis TAB) for HP := HPA, given the call facts the top proves *)
  Definition TAB_STMT : Prop :=
    forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint)
           (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (M0 : word -> option byte),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v = 32768 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_cst L (FKBo 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v) :: LBk) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_R0 v) 4) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.ItRec6a.itb_fp L RNG ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabBra.ib_fkapart v L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabBra.ib_liveA v (FKBo 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v) :: LBk) ->   (* r1: TABLE's bridge (              ) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 16384 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v ->   (* r1: HPA_mf's (              ) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ) ->
      Forall (fun iv => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range CI (FKBo 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v) :: LBk) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) (fst iv) (snd iv - fst iv))
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabBra.ib_mf_ivls v) ->
      forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> HPA L RNG st LBk v M0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBARM v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R ->
        (* zlib 1.4 (unit-d           ): left's frame slot is FA + 392 (IbLoopA's TAB; 1.3.1: 400);
           both (unit-d           ): FA + 376, the both IbCtx6a.ib_arm_post's and IbArmL6a's cell *)
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v) + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
        0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
        0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 63 ->
        (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
                   0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
        (forall j, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_of_list (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b))) j < 256) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) < 2 ^ 31 ->
        snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) = [] ->
        exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_arm_postLS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_out L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.back_step OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_out b) M R' M' pc'
          /\ HPA L RNG st LBk v M0 M'.
End Top1.
