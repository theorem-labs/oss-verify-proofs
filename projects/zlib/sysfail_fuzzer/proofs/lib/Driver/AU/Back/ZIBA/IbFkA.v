(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbA_TabBra.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.ZIBA Require Import IbPostA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module ZB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.InflateBackStmtA.
Notation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).
Ltac hide1 H := lazymatch type of H with ?T => change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.ZIBA.IbPostA.hidt T) in H end.
Lemma nshz_end : forall P len, 0 <= P -> 0 < len ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (P + len - 1) + 1.
Proof.
  intros P len HP Hl. unfold nshz, shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). lia.
Qed.
Lemma ib_liveA_of : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv) (LBk FK : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock),
  (forall b, In b FK -> In b LBk) ->
  ZB.in_fake_listA FK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_ZP v) 112 -> ZB.in_fake_listA FK (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CP v) 48 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_TabBra.ib_liveA v (FKBo 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v) :: LBk).
Proof.
  intros v LBk FK INC (c1 & A1 & k1 & H1 & B1 & B2) (c2 & A2 & k2 & H2 & B3 & B4) a [Ha | [Ha | Ha]].
  - exists 0, (bc_NF v), (AFake_iface.fk_fsize 0). split; [left; reflexivity|].
    change (AFake_iface.fk_fsize 0) with 64. lia.
  - exists c1, A1, k1. split; [right; exact (INC _ H1)| lia].
  - exists c2, A2, k2. split; [right; exact (INC _ H2)| lia].
Qed.
Section FkA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Lemma ib_fkapart_of : forall (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibctx v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CSP v = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 + 16384 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CSP v ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + 0xb09000 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v + 7176 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v) ->
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_WN v <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_W v) ->
    (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_INN v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_INP v + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_INN v <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_INP v) ->
    (0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NN v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NIN v + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NN v <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NIN v) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbA_TabBra.ib_fkapart v L.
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
    -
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
      +
        destruct H as (P & len & HIn & Hl & -> & ->).
        unfold ib_shz_rngs in HIn. cbn [In] in HIn.
        destruct HIn as [E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]; injection E as <- <-.
        * rewrite (nshz_end (bc_S v) 7176 ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_S v)) as R1.
          pose proof (sh_rng (bc_S v + 7176 - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * unfold hidt in Hnl. apply Hnl. right. right. right. right. left. lia.
        * unfold hidt in Hnl. apply Hnl. right. right. right. right. right. left. lia.
        * rewrite (nshz_end (bc_W v) (bc_WN v) ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_W v)) as R1.
          pose proof (sh_rng (bc_W v + bc_WN v - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * specialize (IFK Hl). hide1 IFK.
          rewrite (nshz_end (bc_INP v) (bc_INN v) ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_INP v)) as R1.
          pose proof (sh_rng (bc_INP v + bc_INN v - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * specialize (NFK Hl). hide1 NFK.
          rewrite (nshz_end (bc_NIN v) (bc_NN v) ltac:(lia) Hl) in Hx. pose proof (sh_rng (bc_NIN v)) as R1.
          pose proof (sh_rng (bc_NIN v + bc_NN v - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * unfold IB_LENFIX in *. rewrite (nshz_end AddrAUS.d_lenfix 2048 ltac:(lia) Hl) in Hx.
          pose proof (sh_rng AddrAUS.d_lenfix) as R1.
          pose proof (sh_rng (AddrAUS.d_lenfix + 2048 - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * unfold IB_DISTFIX in *. rewrite (nshz_end AddrAUS.d_distfix 128 ltac:(lia) Hl) in Hx.
          pose proof (sh_rng AddrAUS.d_distfix) as R1.
          pose proof (sh_rng (AddrAUS.d_distfix + 128 - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
        * unfold IB_ORDER in *. rewrite (nshz_end AddrAUS.d_inflateBack__order 38 ltac:(lia) Hl) in Hx.
          pose proof (sh_rng AddrAUS.d_inflateBack__order) as R1.
          pose proof (sh_rng (AddrAUS.d_inflateBack__order + 38 - 1)) as R2. destruct Hfk as [F1|[F1|[]]]; kill.
      +
        destruct H as (-> & ->). unfold hidt in Hnl. apply Hnl. right. right. right. left. lia.
    -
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
