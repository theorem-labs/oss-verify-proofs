(* reloc14 42dc0d1722d750c27a867b81243dcd1a *)
(*                      (HELPER under                    ,            's             ;                    ZIBA input of
            's ASpMachTac): r2 edition D17b/DUA/Tr2/ZIBA/IbFkA =            's port          (        D17b/ZIBA/IbFkA.v
   through relabel_a1 + repath_a1) + kill/rules/IbFkA.rules in                        the zify flag line #[local] (lead
         );     , PROOF TEXT ONLY (four shadow-range cases: the needed apartness fact unfolded, lia on a cleared context, kill
   as the fallback). NO STATEMENT CHANGED. The 11-15 header follows. *)
(*            (ZIB_A r2,           ): the two facts TABLE's bridge takes (J6BA/IbA_TabBra r1,               ) from the
   call's layout: ib_liveA (next's slot, the z_stream and the ctx inside fake frames of the heap list) and ib_fkapart
   (every range IBMEM reads, but those three and their shadow, apart from the fake region and its shadow; inflateBack's
   frame, the state and the callees' stack apart from both). The ranges outside the fake region keep their shadow
   outside the fake region's shadow, as the region is 4096-aligned. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbMem6a IbA_TabBra.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbPostA.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module ZB := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.ZiBackStmtA.
Notation FKBo c F := (ABase.mkABlock (ABase.ABFake c) F (AFake_iface.fk_fsize c)).
Ltac hide1 H := lazymatch type of H with ?T => change (hidt T) in H end.

(** the shadow of [P, P + len) ends at the shadow of its last byte *)
Lemma nshz_end : forall P len, 0 <= P -> 0 < len ->
  shadow_of P + Z.of_nat (nshz P len) = shadow_of (P + len - 1) + 1.
Proof.
  intros P len HP Hl. unfold nshz, shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). lia.
Qed.

Lemma ib_liveA_of : forall (v : ibcv) (LBk FK : list ABase.ablock),
  (forall b, In b FK -> In b LBk) ->
  ZB.in_fake_listA FK (bc_ZP v) 112 -> ZB.in_fake_listA FK (bc_CP v) 48 ->
  ib_liveA v (FKBo 0 (bc_NF v) :: LBk).
Proof.
  intros v LBk FK INC (c1 & A1 & k1 & H1 & B1 & B2) (c2 & A2 & k2 & H2 & B3 & B4) a [Ha | [Ha | Ha]].
  - exists 0, (bc_NF v), (AFake_iface.fk_fsize 0). split; [left; reflexivity|].
    change (AFake_iface.fk_fsize 0) with 64. lia.
  - exists c1, A1, k1. split; [right; exact (INC _ H1)| lia].
  - exists c2, A2, k2. split; [right; exact (INC _ H2)| lia].
Qed.

Section FkA.
  Context {rc : runConstT}.

  Lemma ib_fkapart_of : forall (v : ibcv) (L : ABase.alayout),
    ibctx v -> bc_CSP v = fa_of (bc_sp v) -> ATOP + 4096 + 16384 <= bc_CSP v ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    ABase.AIMG_HI <= ABase.al_fake L -> ABase.al_fake L + 0xb09000 <= ATOP ->
    (bc_S v + 7176 <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= bc_S v) ->
    (bc_W v + bc_WN v <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= bc_W v) ->
    (0 < bc_INN v -> bc_INP v + bc_INN v <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= bc_INP v) ->
    (0 < bc_NN v -> bc_NIN v + bc_NN v <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= bc_NIN v) ->
    ib_fkapart v L.
  Proof.
    intros v L C CSPe HQ FKA AF1 AF2 SFK WFK IFK NFK.
    pose proof (bx_am v C) as (AmCS & AmFA & AmNF & AmZP & AmS & AmCP & AmW & AmINP & AmNIN & AmLF & AmDF & AmOR & AmSG
                               & AmSV).
    pose proof (bx_sp v C) as (Sp1 & Sp2 & Sp3 & Sp4). pose proof (bx_NF v C) as (NF1 & NF2 & NF3).
    pose proof (bx_CShi v C) as CSH. pose proof (bx_W v C) as (W1 & W2 & W3). pose proof (bx_INP v C) as (I1 & I2 & I3).
    pose proof (bx_NIN v C) as (N1 & N2 & N3 & _). pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2).
    pose proof (bx_S v C) as (S1 & S2 & S3). pose proof (bx_CSP v C) as (CP1 & CP2 & CP3).
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
    destruct (fake_al L) as (qk & Eqk). pose proof (sh_rng (ABase.al_fake L)) as RK.
    unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ, amem_rng, HIGHMEM_LO, SHB in *.
    hide_t.
    lazymatch type of IFK with ?T => change (hidt T) in IFK end.
    lazymatch type of NFK with ?T => change (hidt T) in NFK end.
    split.
    - (* the ranges IBMEM reads, but ib_live, against the fake region and its shadow *)
      intros a n Hrd x Hx Hin. apply frg_minus_ok in Hin. destruct Hin as (Hfk & Hnl).
      unfold FrameA.fake_out, AFake_iface.FAKESZ in Hfk. cbn [in_franges] in Hfk. change (11571200 / 8) with 1446400 in Hfk.
      unfold ib_live in Hnl. cbn [in_franges] in Hnl.
      lazymatch type of Hnl with ?T => change (hidt T) in Hnl end.
      unfold ib_rd in Hrd.
      destruct Hrd as [[H|H] | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]]]]].
      + destruct Hfk as [F1|[F1|[]]]; kill.
      + destruct Hfk as [F1|[F1|[]]]; kill.
      + unfold hidt in Hnl. apply Hnl. left. lia.
      + unfold hidt in Hnl. apply Hnl. right. left. lia.
      + destruct Hfk as [F1|[F1|[]]]; kill.
      + unfold hidt in Hnl. apply Hnl. right. right. left. lia.
      + destruct Hfk as [F1|[F1|[]]]; kill.
      + destruct (Z_lt_le_dec 0 (bc_INN v)) as [P0|P0]; [| lia].
        specialize (IFK P0). hide1 IFK. destruct Hfk as [F1|[F1|[]]]; kill.
      + destruct (Z_lt_le_dec 0 (bc_NN v)) as [P0|P0]; [| lia].
        specialize (NFK P0). hide1 NFK. destruct Hfk as [F1|[F1|[]]]; kill.
      + destruct Hfk as [F1|[F1|[]]]; kill.
      + unfold A_SHGOT in H. destruct Hfk as [F1|[F1|[]]]; kill.
      + unfold A_SHVAR in H. destruct Hfk as [F1|[F1|[]]]; kill.
      + (* a shadow range of IBMEM's *)
        destruct H as (P & len & HIn & Hl & -> & ->).
        unfold ib_shz_rngs in HIn. cbn [In] in HIn.
        destruct HIn as [E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]; injection E as <- <-.
        * rewrite (nshz_end (bc_S v) 7176 ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_S v)) as R1.
          pose proof (sh_rng (bc_S v + 7176 - 1)) as R2. destruct Hfk as [F1|[F1|[]]];
            first [ (unfold hidt in SFK, FKA, AmS; clear - Hx F1 R1 R2 RK Eqk SFK FKA AmS; lia) | kill ].
        * unfold hidt in Hnl. apply Hnl. right. right. right. right. left. lia.
        * unfold hidt in Hnl. apply Hnl. right. right. right. right. right. left. lia.
        * rewrite (nshz_end (bc_W v) (bc_WN v) ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_W v)) as R1.
          pose proof (sh_rng (bc_W v + bc_WN v - 1)) as R2. destruct Hfk as [F1|[F1|[]]];
            first [ (unfold hidt in WFK, FKA, AmW; clear - Hx F1 R1 R2 RK Eqk WFK FKA AmW; lia) | kill ].
        * specialize (IFK Hl). hide1 IFK.
          rewrite (nshz_end (bc_INP v) (bc_INN v) ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_INP v)) as R1.
          pose proof (sh_rng (bc_INP v + bc_INN v - 1)) as R2. destruct Hfk as [F1|[F1|[]]];
            first [ (unfold hidt in IFK, FKA, AmINP; clear - Hx F1 R1 R2 RK Eqk IFK FKA AmINP; lia) | kill ].
        * specialize (NFK Hl). hide1 NFK.
          rewrite (nshz_end (bc_NIN v) (bc_NN v) ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_NIN v)) as R1.
          pose proof (sh_rng (bc_NIN v + bc_NN v - 1)) as R2. destruct Hfk as [F1|[F1|[]]];
            first [ (unfold hidt in NFK, FKA, AmNIN; clear - Hx F1 R1 R2 RK Eqk NFK FKA AmNIN; lia) | kill ].
        * unfold IB_LENFIX in *. rewrite (nshz_end AddrA.d_infback__fixedtables__lenfix 2048 ltac:(lia) Hl) in Hx.
          pose proof (sh_rng AddrA.d_infback__fixedtables__lenfix) as R1.
          pose proof (sh_rng (AddrA.d_infback__fixedtables__lenfix + 2048 - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * unfold IB_DISTFIX in *. rewrite (nshz_end AddrA.d_infback__fixedtables__distfix 128 ltac:(lia) Hl) in Hx.
          pose proof (sh_rng AddrA.d_infback__fixedtables__distfix) as R1.
          pose proof (sh_rng (AddrA.d_infback__fixedtables__distfix + 128 - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * unfold IB_ORDER in *. rewrite (nshz_end AddrA.d_inflateBack__order 38 ltac:(lia) Hl) in Hx.
          pose proof (sh_rng AddrA.d_inflateBack__order) as R1.
          pose proof (sh_rng (AddrA.d_inflateBack__order + 38 - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
      + (* next's shadow byte *)
        destruct H as (-> & ->). unfold hidt in Hnl. apply Hnl. right. right. right. left. lia.
    - (* inflateBack's frame, the state, the callees' stack and its shadow *)
      intros a n Hr x Hx Hin. unfold IB_CSTK in Hr.
      unfold FrameA.fake_out, AFake_iface.FAKESZ in Hin. cbn [in_franges] in Hin. change (11571200 / 8) with 1446400 in Hin.
      destruct Hr as [H | [H | [H | H]]].
      + destruct Hin as [F1|[F1|[]]]; kill.
      + destruct H as (-> & ->). destruct Hin as [F1|[F1|[]]]; kill.
      + destruct H as (-> & ->). destruct Hin as [F1|[F1|[]]]; kill.
      + destruct H as (-> & ->). rewrite (nshz_end (bc_CSP v - 16384) 16384 ltac:(lia) ltac:(lia)) in Hx.
        pose proof (sh_rng (bc_CSP v - 16384)) as R1. pose proof (sh_rng (bc_CSP v - 16384 + 16384 - 1)) as R2.
        destruct Hin as [F1|[F1|[]]]; kill.
  Qed.
End FkA.
