(*                         (                   ;                ): NEW AU text, tree path D17b/DUAU/Tr2/Sp/A_serInfTopA.v.
   THE SI TOP: ser_inf_A : SerKindsA.ser_inf_A_stmt (r5; ASpMachI4's SI), by A_serWrapA.ser_wrap_kA (kind 4, + 0x148) and
   A_serInfA.ki_bodyA per slot; the body's zlib-call premises from A_serInfTA (ki_getP_ofA / ki_gdP_ofA), strm->msg's
   string from A_serKstrA (MSGS at glob_shzA, carried to ENT's memory), the slot from MemInvAc's librep (slot_repA:
   in_lib_arenaA + srep_infA), the stream by A_serZsA.zs_hd_out_zhead.
     [kmsg_lowA]: inflate's texts (J6A/MsgA.msgA_addrs, ids 10 .. 27) lie in [img_lo, d_fa_n - 32), checked once by
       computation (so they and their shadow miss every window of the K bodies).
   Statements                   *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_serKeptA A_serCallA A_vnvA A_serWrapA A_serKcallA NoteKitA A20_rihcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serKstrA A_msgbA MsgsTopA A_notemsgS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA A_uwbodyF A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA RtCellsHeapA Callee6a FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA ArmFrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState InflateApi2 InflateCarDef InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKkitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** inflate's texts lie below the dsl.c statics band *)
Definition kmsg_lowb : bool :=
  forallb (fun msg =>
    forallb (fun p => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <=? p)
                      && (p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1 + 8
                          <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_n - 32))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg))
    (map Z.of_nat (seq 10 18)).

Lemma kmsg_lowb_true : kmsg_lowb = true.
Proof. vm_compute. reflexivity. Qed.

Lemma kmsg_lowA : forall msg p, 10 <= msg <= 27 -> In p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.MsgA.msgA_addrs msg) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= p
  /\ p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) + 1 + 8
     <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_n - 32.
Proof.
  intros msg p R I. pose proof kmsg_lowb_true as B. unfold kmsg_lowb in B. rewrite forallb_forall in B.
  assert (IM : In msg (map Z.of_nat (seq 10 18))).
  { apply in_map_iff. exists (Z.to_nat msg). split; [lia| apply in_seq; lia]. }
  specialize (B msg IM). rewrite forallb_forall in B. specialize (B p I).
  apply andb_true_iff in B as [B1 B2]. apply Z.leb_le in B1, B2. split; lia.
Qed.

Section SerInfTopA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** a low image address (below the dsl.c statics band) or an image shadow byte misses the K bodies' window *)
  Lemma ki_img_outWA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (S SPF lo W1 F0 x : Z),
    A_serCallA.ser_geoA L RNG LB1 S SPF lo W1 -> 0 <= W1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    (0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_n \/ (SHB <= x < shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi)) ->
    outside (A_serWrapA.ser_kwinA L lo S SPF F0) x.
  Proof.
    intros L RNG LB1 S SPF lo W1 F0 x G W0 ABK Hx.
    destruct G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (VO : outside (A_vnvA.vnv_entW L lo SPF ++ [(S, S + 20)]) x).
    { apply (A_serKeptA.ser_img_outA L S lo SPF x SH LOI LOA ltac:(lia) SPH FKR). destruct Hx as [Hx|Hx]; [left; lia| right; exact Hx]. }
    unfold A_serWrapA.ser_kwinA.
    apply A_serKcallA.kc_outside_app; [| apply A_serKcallA.kc_outside_app; [| exact VO]].
    - unfold kownW. cbn [outside]. rewrite !A_minvA.shadow_of_div in *. unfold SHB in *.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK.
      clear - Hx ABK LOA AL LOW SPH W0 LOI. repeat split; try exact I; Z.div_mod_to_equations; lia.
    - cbn [outside]. rewrite !A_minvA.shadow_of_div in Hx. unfold SHB in Hx. split; [| exact I].
      clear - Hx. Z.div_mod_to_equations. lia.
  Qed.

  (** a range of image shadow bytes is apart from every window of the K bodies *)
  Lemma ki_shadow_disjA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (S SPF lo W1 F0 a n : Z),
    A_serCallA.ser_geoA L RNG LB1 S SPF lo W1 -> 0 <= W1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    SHB <= a -> a + n <= shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi -> 0 <= n ->
    disjoint_from (A_serWrapA.ser_kwinA L lo S SPF F0) a n.
  Proof.
    intros L RNG LB1 S SPF lo W1 F0 a n G W0 ABK A0 A1 N0.
    destruct G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold A_serWrapA.ser_kwinA, kownW, A_vnvA.vnv_entW. cbn [app disjoint_from].
    rewrite !A_minvA.shadow_of_div in *. unfold SHB, HIGHMEM_LO in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in *.
    clear - A0 A1 N0 ABK FKR LOA AL AH LOW SPH W0 LOI SH.
    repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the tail's outside fact (A_serInfA.ki_body_stmt l.62-65) *)
  Lemma ki_tail_outA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S SPF lo W1 F0 : Z) (m1 : mem) (x : Z),
    A_serCallA.ser_geoA L RNG (A_serWrapA.fkb1A F0 :: LB) S SPF lo W1 -> 0 <= W1 ->
    AHEAPa L RNG st (A_serWrapA.fkb1A F0 :: LB) m1 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    0 <= x < 2^64 -> A_serKeptA.ser_keptA LB (A_serWrapA.ser_kwinA L lo S SPF F0) x ->
    outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
             (F0 + 112, F0 + 116); (lo, SPF)] x.
  Proof.
    intros L RNG st LB S SPF lo W1 F0 m1 x G W0 HA F64 ABK X KX.
    pose proof G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (LKB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB) by (intros b Hb; apply LK; right; exact Hb).
    destruct KX as [O|BF].
    - unfold A_serWrapA.ser_kwinA in O. apply A_serWrapA.outside_appLA in O as [O1 O]. apply A_serWrapA.outside_appLA in O as [O2 O].
      apply A_serWrapA.outside_appLA in O as [O3 _].
      unfold kownW in O1. unfold A_vnvA.vnv_entW in O3. cbn [outside] in O1, O2, O3 |- *.
      destruct O1 as (_ & O1F & _). destruct O2 as (O2 & _). destruct O3 as (O3 & _).
      repeat split; try exact I; lia.
    - pose proof (A_serWrapA.ser_lbxA AI L RNG st LB F0 m1 x HA LKB F64 ABK BF) as (XA & XF & _).
      assert (XL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= x).
      { destruct BF as [(b & Hb & B1 & B2)|(a' & (cls & FA & fn & Hb & B1 & B2) & ->)].
        - pose proof (LKB b Hb) as AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB.
          lia.
        - pose proof (LKB _ Hb) as AB.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB.
          rewrite A_minvA.shadow_of_div. unfold SHB. clear - AB B1 B2. Z.div_mod_to_equations. lia. }
      cbn [outside]. repeat split; try exact I; lia.
  Qed.

  (** the z_stream's object facts for the K head (A_serKkitA.kobjA) at ENT's memory: a slice of a live arena block *)
  Lemma ki_kobjA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S SPF lo W1 F0 : Z) (m1 : mem)
      (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr) (A k pv : Z),
    A_serCallA.ser_geoA L RNG (A_serWrapA.fkb1A F0 :: LB) S SPF lo W1 -> 0 <= W1 ->
    AHEAPa L RNG st (A_serWrapA.fkb1A F0 :: LB) m1 ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) LB ->
    pv = A + 16 -> 128 <= k ->
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    kobjA AI L RNG st LB (A_serWrapA.fkb1A F0 :: LB) (A_serWrapA.ser_kwinA L lo S SPF F0) SPF F0 pv 112 m1.
  Proof.
    intros L RNG st LB S SPF lo W1 F0 m1 p A k pv G W0 HA Hb EPV K128 F0P F64 ABK.
    pose proof G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (IN1 : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k)
                     (A_serWrapA.fkb1A F0 :: LB)) by (right; exact Hb).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A k HA IN1)
      as (NB & (ABKb & K0 & KT & A16) & RB & RSB & _).
    pose proof (A_serWrapA.ser_f0_apartA AI L RNG st LB F0 m1 _ HA Hb) as DJ.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKb, ABK.
    subst pv.
    unfold kobjA. split.
    { intros x Hx. right. left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k).
      split; [exact Hb|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia. }
    split.
    { intros m' _ HA'.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A20_rihcA.shz_shz0D psegs m' (A + 16) 112);
        [clear - A16; Z.div_mod_to_equations; lia| lia| lia|].
      exact (A_serKeptA.ser_heap_shzA AI L RNG st _ m' p A k (A + 16) 112 HA' IN1 ltac:(lia) ltac:(lia) ltac:(lia)). }
    split.
    { intros j Hj. apply Nat2Z.inj_lt in Hj. rewrite A_minvA.nshz_val in Hj by lia. unfold kownW. cbn [outside].
      rewrite !A_minvA.shadow_of_div. unfold SHB.
      clear - Hj A16 F64 DJ ABKb ABK K128 KT LOA AL AH LOW W0 LOI. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [lia|]. split; [clear - A16; Z.div_mod_to_equations; lia|]. split; [lia|].
    split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RB| lia| lia]|].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in RSB.
    rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *. unfold SHB.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSB| |]; clear - A16 K128; Z.div_mod_to_equations; lia.
  Qed.

  (** strm->msg of an inflate stream at ENT's memory: the kit's kstrA (A_serKstrA), and the head's message option *)
  Lemma ki_kstr_infA : forall (glob_shzA : mem -> Prop) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBm : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S SP0 lo W1 F0 : Z) (m m1 : mem) (msg ma : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.MsgsTopA.msgs_lawA glob_shzA -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.zmsg_infA msg ma ->
    A_serCallA.ser_geoA L RNG (A_serWrapA.fkb1A F0 :: LB) S (SP0 - 128) lo W1 -> 8544 <= W1 -> SP0 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    munch (A_vnvA.vnv_entW L lo SP0) m m1 -> wmono psegs m m1 ->
    A_serCallA.ser_memA AI L RNG st (A_serWrapA.fkb1A F0 :: LB) S (SP0 - 128) lo W1 m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> AHEAPa L RNG st LBm m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    0 <= ma < 2^64 /\
    exists (str slack : list byte),
      kstrA AI L RNG st LB (A_serWrapA.fkb1A F0 :: LB) (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) (SP0 - 128) lo m1 ma str slack
      /\ (if ma =? 0 then None else Some (map bv_unsigned str))
         = (if msg =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL then None
            else Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg)).
  Proof.
    intros glob_shzA L RNG st LB LBm S SP0 lo W1 F0 m m1 msg ma MSGS GS MI ZM G WB SPH0 ABK MUE WM CM RT HPm RIMG RISH.
    pose proof G as G'. destruct G' as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & _).
    pose proof CM as (ST1 & MI1 & SHB1 & UAR1 & UGOT1 & H1 & SZ1 & SZS1).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ZM as [(EM & ->)|(R & I)].
    { split; [lia|]. exists [], []. split; [apply A_serKstrA.kstr_nullA|]. subst msg. reflexivity. }
    pose proof (kmsg_lowA msg ma R I) as (LO1 & HI1).
    set (strz := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg) in *.
    destruct (A_msgbA.msgb_A m1 msg ma MI1 R I) as (P0 & _).
    destruct (MSGS m MI GS msg ma R I) as (SHZ0 & AW0).
    assert (SHZ1 : shz psegs m1 ma (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1)).
    { eapply (A_serKeptA.ser_inblk_shzA AI L RNG st LB (A_serWrapA.fkb1A F0 :: LB) S lo SP0 ma _ m m1 SH LOI LOA ltac:(lia) SPH0 FKR);
        [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia| | exact SHZ0| | intros b Hb; right; exact Hb| exact H1].
      - left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
      - intros x O. apply MUE. apply A_serWrapA.outside_appLA in O as [O _]. exact O. }
    assert (AW1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m1 ma (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1))
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.asan_win_wmono m m1 ma _ AW0 WM).
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ m1 HPm H1 RT).
    assert (MSB : forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
                  shz psegs m' ma (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m' ma (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m' ma strz).
    { intros m' MI' SH' AW'. exact (proj2 (A_msgbA.msgb_A m' msg ma MI' R I) SH' AW'). }
    pose proof (MSB m1 MI1 SHZ1 AW1) as (sl1 & _ & _ & _ & RG & _).
    assert (NS : 0 <= Z.of_nat (nshz ma (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1))) by lia.
    assert (OUT : forall x, ma <= x < ma + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1 ->
                    outside (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) x).
    { intros x Hx. apply (ki_img_outWA L RNG _ S (SP0 - 128) lo W1 F0 x G ltac:(lia) ABK). left.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *. lia. }
    assert (DSH : disjoint_from (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) (shadow_of ma)
                    (Z.of_nat (nshz ma (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1)))).
    { apply (ki_shadow_disjA L RNG _ S (SP0 - 128) lo W1 F0 _ _ G ltac:(lia) ABK); [| | exact NS].
      + rewrite A_minvA.shadow_of_div. clear - P0. Z.div_mod_to_equations. lia.
      + rewrite A_minvA.nshz_val by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia).
        rewrite !A_minvA.shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
        clear - HI1 P0. Z.div_mod_to_equations. lia. }
    assert (LS4 : lo <= SP0 - 128 - 32 - 4096) by lia.
    assert (HM4 : HIGHMEM_LO <= SP0 - 128 - 32 - 4096) by (unfold HIGHMEM_LO; lia).
    assert (SP4 : SP0 - 128 - 32 <= 2 ^ 47) by lia.
    assert (RS4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP0 - 128 - 32 - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]).
    destruct (A_serKstrA.kstr_romA AI L RNG st LB (A_serWrapA.fkb1A F0 :: LB) (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) (SP0 - 128) lo m1 ma strz
                MSB P0 MI1 SHZ1 AW1 RT1 H1 OUT DSH LOI LS4 HM4 SP4 RIMG RISH RS4) as (slack & KS).
    { split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in HI1; lia|].
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes strz), slack. split; [exact KS|].
      assert (N0 : (ma =? 0) = false) by (apply Z.eqb_neq; lia).
      assert (N1 : (msg =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL) = false)
        by (apply Z.eqb_neq; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL; lia).
      rewrite N0, N1. f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes.
      exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_msgbA.map_bv8A strz RG). }
  Qed.

  (** a heap block's shadow is the same at two heap memories whose lists both hold it (AI_block's ablock_shadow;
      A_serWrapA.ser_heapsh_keepA's proof over two lists) *)
  Lemma ki_heapsh_keep2A : forall L RNG st (LB0 LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m m'' : mem) p A n x,
    AHEAPa L RNG st LB0 m -> AHEAPa L RNG st LB1 m'' ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB0 ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1 ->
    A <= x < A + n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA m m'' (shadow_of x).
  Proof.
    intros L RNG st LB0 LB1 m m'' p A n x H1 H2 Hb1 Hb2 Hx.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n H1 Hb1)
      as (_ & (ABK & N0 & AT & A16) & _ & _ & SB1 & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n H2 Hb2)
      as (_ & _ & _ & _ & SB2 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK.
    set (g := x / 8 - A / 8).
    assert (G0 : 0 <= g) by (unfold g; clear - Hx; Z.div_mod_to_equations; lia).
    assert (G1 : 8 * g < n) by (unfold g; clear - Hx A16; Z.div_mod_to_equations; lia).
    assert (E : shadow_of x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A + g).
    { unfold g, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
      rewrite A_minvA.shadow_of_div. rewrite Z.shiftr_div_pow2 by lia.
      change (2 ^ 3) with 8. unfold SHB. lia. }
    specialize (SB1 g G0 G1). specialize (SB2 g G0 G1). rewrite <- E in SB1, SB2.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ArmFrameA.rawkeepA.
    rewrite SB1, SB2. split; [reflexivity|]. intros _. unfold wview. rewrite SB2. discriminate.
  Qed.

  (** a step that keeps the live blocks (FrameA.fk_keep) and their writability keeps a footprint of heap blocks and
      its shadow (srep_*A's frame laws' keepsA), between two heap memories *)
  Lemma ki_keeps_entA : forall L RNG st (LB0 LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (m m1 : mem) (P : Z -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fk_keep LB0 m m1 -> wmono psegs m m1 ->
    AHEAPa L RNG st LB0 m -> AHEAPa L RNG st LB1 m1 ->
    (forall a, P a -> exists p A n,
        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB0
        /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1
        /\ A <= a < A + n) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.with_shadowA P).
  Proof.
    intros L RNG st LB0 LB1 m m1 P FK WM H0 H1 HB a R [Pa|(a' & Pa' & ->)].
    - destruct (HB a Pa) as (p & A & n & IN0 & _ & Ha). split; [| intros WV; exact (WM _ WV)].
      apply (FK a R). left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
      split; [exact IN0|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
      exact Ha.
    - destruct (HB a' Pa') as (p & A & n & IN0 & IN1 & Ha).
      exact (ki_heapsh_keep2A L RNG st LB0 LB1 m m1 p A n a' H0 H1 IN0 IN1 Ha).
  Qed.
End SerInfTopA.

(** the stream and its blocks lie below the floor lo (zi_apartA) *)
Lemma ki_apartA : forall (Lm : N -> option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)) pv
    (ist : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) lo (sp : word),
  pv + 112 <= lo ->
  (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA ist) -> Lm b = Some blk ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk <= lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA Lm pv ist lo sp.
Proof.
  intros Lm pv ist lo sp P1 HL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA.
  constructor; [right; cbn [fst snd]; lia|].
  apply Forall_forall. intros iv Hiv. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA in Hiv.
  apply in_flat_map in Hiv as (b & Hb & Hiv). destruct (Lm b) as [blk|] eqn:E; [|destruct Hiv].
  destruct Hiv as [<-|[]]. right. cbn [fst snd]. exact (HL b blk Hb E).
Qed.

(** inflateMark's long fits 64 bits, for a state with the carrier (CAR's SRNGq: is_back an int, is_length < 2^32) *)
Lemma ki_mark_rangeA : forall st, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateCarDef.CAR st ->
  -2^63 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m st < 2^63.
Proof.
  intros st CA. destruct CA as (CU & _). destruct CU as (CR & _). destruct CR as (SR & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.SRNGq in SR. cbn in SR.
  repeat match type of SR with _ /\ _ => let H := fresh "SRc" in destruct SR as [H SR] end.
  pose proof (Z.mod_pos_bound (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_was st
                               - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length st) (2 ^ 32) ltac:(lia)) as MB.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflateMark_m.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia.
Qed.

(** inflateGetDictionary's rc is Z_OK or Z_STREAM_ERROR *)
Lemma ki_gd_rcvA : forall st rcv (d : list Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflateGetDictionary_m st = (rcv, d) -> -2^31 <= rcv < 2^31.
Proof.
  intros st rcv d E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateApi2.inflateGetDictionary_m in E.
  repeat match type of E with context [if ?c then _ else _] => destruct c end; injection E as E1 _; rewrite <- E1;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK; lia.
Qed.
