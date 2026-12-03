(*                         (                   ; SerKindsA r4's ser_raw_A_stmt / ser_zbuf_A_stmt, approved): the byte-object
   tops. Tree path D17b/DUAU/Tr2/Sp/A_serRawA.v. NEW.
   - ser_bytes_topA (K_RAW and K_ZBUF alike): A_serWrapA.ser_frontA, A_serEntAW.ser_dispA's kind-1/2 exit (+ 0x2dc),
     A_serEntAW.ser_rawzA (dsl_ser_bytes (S, payload, n), a0 := 0, to + 0x540), A_serWrapA.ser_backA at r = 0. The
     payload's bytes and arena block come from lib_lawsA's ll_bytesA. The bytes are bytes by dinv's di_bytes. ENT keeps
     the payload (fk_keep: an arena block of the heap list), and the heap gives its shadow (A_serKeptA.ser_heap_shzA).
     After the call, the K kit's kinvA at the dispatch memory: ser_rawzA's two windows are kgeoA's third kept clause.
   - ser_raw_A / ser_zbuf_A: the two statements. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts VmRepA DState ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_serEntAW A_serKeptA A_serU32A A_serbytesF A_zallocA
  LibRepA SerKindsA A_serKglueA ASpMach ShadowKitA A_serinfW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKkitA A_serWrapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

(** dsl_ser_bytes' S cells from the empty stream are the K kit's cells of the stream bz, over an abstract cap K
    (A_serU32A.ser_cells_convA_K's device: a concrete Z.to_nat (4096 * 1024) in a lia goal makes the kernel build the unary
    numeral at Qed) *)
Lemma ser_cellsF_nilA_K : forall (K : nat) (m : mem) S (bz : list Z) n, Z.of_nat K = (4096 * 1024) -> Z.of_nat (length bz) = n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF m S [] 0 bz n ->
  rw_cells psegs m S
    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 (firstn K bz)));
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (firstn K bz)));
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4
       (Z_to_bv 64 (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bz <=? (4096 * 1024) then 0 else 1))].
Proof.
  intros K m S bz n HK LEN [(ROOM & SC)|(j & Hj & CAP & SC)].
  - cbn [app] in SC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in ROOM. cbn [length] in ROOM.
    rewrite firstn_all2 by lia.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bz <=? (4096 * 1024)) with true
      by (symmetry; apply Z.leb_le; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength [] + n) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bz) in SC
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; cbn [length]; lia).
    exact SC.
  - assert (J : j = Z.of_nat K) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in CAP; cbn [length] in CAP; lia).
    subst j. rewrite Nat2Z.id in SC. cbn [app] in SC.
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bz <=? (4096 * 1024)) with false
      by (symmetry; apply Z.leb_gt; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia).
    replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (firstn K bz)) with
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (@nil Z) + Z.of_nat K)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; rewrite length_firstn; cbn [length]; lia).
    exact SC.
Qed.

Lemma ser_cellsF_nilA : forall (m : mem) S (bz : list Z) n, Z.of_nat (length bz) = n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF m S [] 0 bz n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA m S bz.
Proof.
  intros m S bz n LEN SC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA.
  apply (ser_cellsF_nilA_K (Z.to_nat (4096 * 1024)) m S bz n); [rewrite Z2Nat.id by lia; reflexivity| exact LEN| exact SC].
Qed.

(** the shadow of a range inside a heap block, inside the block's shadow footprint (AI_block's rng) *)
Lemma ser_shrng_blkA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) A t P n,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad A)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (t + 7)) ->
  A mod 16 = 0 -> 0 <= A -> A <= P -> P + n <= A + t -> 0 < n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG A t P n R A16 A0 AP PE N0.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R| |];
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, nshz;
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div; unfold SHB;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    rewrite ?Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia.
Qed.

Section SerRawA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  Lemma ser_bytes_topA : forall (librep : mem -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr
                                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj ->
                                         list Z -> list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) ->
                                         list (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z) -> Prop)
      (hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lib_lawsA librep hp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_envA AI glob_shzA ->
    forall kind, kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW \/ kind = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF ->
    ser_stmtA librep hp AI glob_shzA kind OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_bytes_streamfA.
  Proof.
    intros librep hp LLAWS (LAWS & HSM1 & HSM0 & FREL) kind KK.
    intros F RNG d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           FR fc m AOK SM2 SM1 FP MC DI SC0 S1E SAB STOP SZS SWS Hi NTH SF -> HG -> _ -> -> -> -> FRM.
    apply (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.MemInvAc_iff librep hp AI glob_shzA F RNG d s m c)) in MC.
    destruct MC as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & _).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A1 & A2 & A3 & A4 & A5 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof A3 as A3'. unfold ARM_STACK_A in A3'.
    assert (HS : S_A F = ac_sp F + 504) by (unfold S_A, A_S_OFF; rewrite S1E; reflexivity).
    (* the payload *)
    assert (OB : exists bs, (o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_raw bs \/ o = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_zbuf bs)
                            /\ stream = bs).
    { destruct o as [bs|bs|z ds|z st]; cbn in SF; try discriminate SF; injection SF as <-; eauto. }
    destruct OB as (bs & OBS & ->).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ll_bytesA librep hp LLAWS m d (pws c) LA LBL i o bs LR Hi
                  ltac:(rewrite NTH; reflexivity) OBS) as (HN & BA & (p & A & t & HAR & HPA & HAT)).
    rewrite NTH in HN. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n] in HN.
    assert (BB : Forall (fun b => 0 <= b < 256) bs).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.di_bytes _ DI) as DB.
      set (e := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) in *.
      assert (INE : In e (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)).
      { unfold e. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth. apply nth_In.
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h_len _ WF). lia. }
      apply (proj1 (Forall_forall _ _) DB e INE). rewrite NTH. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p].
      destruct OBS as [-> | ->]; [left| right]; reflexivity. }
    set (pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (pws c) 0) in *.
    (* its arena block, in the heap list *)
    assert (INB : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A t)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa. apply in_or_app. left.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A t)
        with (to_ablock (p, A, t)).
      apply in_map. apply in_or_app. right. apply in_or_app. left.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_scr_tailA LA). apply in_or_app. left. exact HAR. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A t HP INB)
      as (BN & (BABK & BN0 & BAT & B16) & BR1 & BR2 & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BABK.
    assert (NB : n = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength bs) by exact HN.
    assert (LEN : Z.of_nat (length bs) = n) by (rewrite NB; reflexivity).
    pose proof (ser_frontA librep hp AI glob_shzA HSM1) as FRONT.
    pose proof (ser_backA librep hp AI glob_shzA LLAWS LAWS FREL) as BACK.
    unfold ser_frontA_stmt in FRONT. unfold ser_backA_stmt in BACK.
    assert (KR : kind = 1 \/ kind = 2)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_RAW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_ZBUF in KK; lia).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (FRONT kind F RNG d s c m LA LBL errv);
        [exact AOK| exact SM1| exact FP| exact MO| exact SC0| exact S1E| exact SAB| exact STOP| exact SZS|].
      intros m1 F0 w0 w1 w2 jk y1 y5 y6 y7 z12 z13 z14 z15 y16 y17 y28 y29 y30 y31 EF SC1 CF1 CSH1 SAV1.
      pose proof EF as (F0P & F64 & ABK & FLO & FHI & KG & SM & MU & FK & GR & SZ1).
      pose proof KG as (GEO & _ & _ & _ & _ & _ & _ & _ & _ & KK3 & _).
      pose proof GEO as (S8 & SHI & S47 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RLO & RIM & _ & RS20 & RSS3).
      pose proof SM as (ST1 & MI1 & SHB1 & UAR1 & UGOT1 & HA1 & SZ1' & SB1).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA1)
        as (_ & _ & _ & _ & _ & _ & FKLO & FKHI).
      assert (F0AT : F0 + 128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in FHI; lia).
      pose proof ABK as ABK'.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABK'.
      (* the payload at m1 (an arena block of the heap list, kept by ENT's fk_keep) *)
      assert (BA1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m1 pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.bytes_at_keep; [exact BA|]. intros j Hj.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes in Hj. rewrite length_map in Hj.
        assert (E : m1 (Z_to_bv 64 (pv + Z.of_nat j)) = m (Z_to_bv 64 (pv + Z.of_nat j))).
        { apply FK; [lia|]. left.
          exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A t).
          split; [exact INB|].
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
          lia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd.
        change (Z_to_bv 64 (pv + Z.of_nat j)) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (pv + Z.of_nat j)) in E.
        rewrite E. reflexivity. }
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntAW.ser_dispA _ RNG kind m1).
      - lia.
      - intros _.
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntAW.ser_rawzA _ RNG (ac_sp F - 128) (S_A F) pv n [] 0
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes bs) (ac_lo F) m1).
        + exact S8.
        + exact SHI.
        + exact S47.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serU32A.scellsA in SC1. rewrite firstn_nil in SC1. exact SC1.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength. cbn [length]. lia.
        + exact SB1.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes. rewrite length_map. exact LEN.
        + exact BA1.
        + left. lia.
        + intros N0. split; [lia|]. split; [lia|].
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_heap_shzA AI _ _ _ _ m1 p A t pv n HA1 (or_intror INB)
                   ltac:(lia) ltac:(lia) N0).
        + exact MI1.
        + exact ST1.
        + lia.
        + lia.
        + left. lia.
        + right. lia.
        + exact SHB1.
        + eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RLO| lia| lia].
        + exact RIM.
        + exact RS20.
        + exact RSS3.
        + intros N0. split.
          * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact BR1| lia|].
            lia.
          * eapply ser_shrng_blkA; [exact BR2| exact B16| lia| lia| lia| exact N0].
        + intros m' z1 z5 z6 z7 z11 z12' z13' z14' z15' z16 z17 z28 z29 z30 z31 MUW WMW MIW SCW BW STW.
          (* what dsl_ser_bytes' two windows miss *)
          assert (OW : forall x, (0 <= x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi
                                  \/ x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096) ->
                     outside [(S_A F, S_A F + 20); (ac_sp F - 128 - 16, ac_sp F - 128)] x).
          { intros x X. cbn [outside]. rewrite HS. clear - X A2 A3' AL AH. repeat split; try exact I; lia. }
          assert (OSH : forall a, 0 <= a <= 2^47 -> outside [(S_A F, S_A F + 20); (ac_sp F - 128 - 16, ac_sp F - 128)] (shadow_of a)).
          { intros a Ha. apply OW. right. pose proof (A_serKkitA.kk_shad_band a Ha) as BD.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in BD. lia. }
          assert (KI : kinvA AI (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
                         (fkb1A F0 :: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL)
                         (ser_kwinA (ac_L F) (ac_lo F) (S_A F) (ac_sp F - 128) F0) (S_A F) (ac_sp F - 128) F0 (ac_lo F) (ARM_STACK_A - 128)
                         (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag (ac_L F) 1 F0))
                         (-8) (-8) (-8) (-8) (-8) (-8) m1 m' bs).
          { unfold kinvA. split.
            { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serCallA.ser_memA.
              split; [exact STW|]. split; [exact MIW|].
              split.
              { destruct SHB1 as [G1 G2]. split.
                - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m' _ _ G1 MUW). intros x Hx. apply OW. left.
                  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
                  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT in Hx. lia.
                - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m' _ _ G2 MUW). intros x Hx. apply OW. left.
                  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
                  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR in Hx. lia. }
              split.
              { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.uar_on in UAR1 |- *.
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m' _ _ UAR1 MUW). intros x Hx. apply OW. left.
                cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.A_UAR in Hx. lia. }
              split.
              { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m' _ _ UGOT1 MUW). intros x Hx. apply OW. left.
                cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT in Hx. lia. }
              split.
              { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m1 m' _ HA1 MUW WMW).
                apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd]; left; left; split; rewrite ?HS; lia. }
              split.
              { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in SZ1' |- *.
                eapply (A_serKkitA.kk_shz0_keepA _ m1 m' _ _ SZ1' MUW). intros j Hj.
                pose proof (A_serKkitA.kk_nshz_al (ac_sp F - 128 - (ARM_STACK_A - 128)) (ARM_STACK_A - 128)
                              ltac:(unfold ARM_STACK_A; clear - A1; Z.div_mod_to_equations; lia) ltac:(reflexivity)
                              ltac:(unfold ARM_STACK_A in *; lia) ltac:(unfold ARM_STACK_A; lia)) as NZ.
                assert (NZ8 : (ARM_STACK_A - 128) / 8 = 16368) by reflexivity. rewrite NZ8 in NZ.
                rewrite <- (A_serKkitA.kk_shad_add8 (ac_sp F - 128 - (ARM_STACK_A - 128)) (Z.of_nat j))
                  by (first [unfold ARM_STACK_A; clear - A1; Z.div_mod_to_equations; lia | unfold ARM_STACK_A in *; lia]).
                apply OSH. unfold ARM_STACK_A in *. lia. }
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.bytes_at_munch psegs _ m1 m' _ _ SB1 MUW).
              intros j Hj. rewrite repeat_length in Hj.
              rewrite <- (A_serKkitA.kk_shad_add8 (S_A F) (Z.of_nat j)) by (first [rewrite HS; clear - A1; Z.div_mod_to_equations; lia | lia]).
              apply OSH. lia. }
            split.
            { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_keep_stepA _ _ _ m1 m1 m'
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKeptA.ser_keep_refl _ _ m1) MUW).
              exact KK3. }
            split; [exact WMW|].
            split.
            { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serinfW.kw_to_bytes_unsigned bs BB) in SCW.
              exact (ser_cellsF_nilA m' (S_A F) bs n LEN SCW). }
            apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serKglueA.kframe_ofA m' F0 w0 w1 w2 _ jk).
            - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m' _ _ CF1 MUW). intros x Hx.
              apply OW. right. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx. lia.
            - eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.rw_cells_munch psegs _ m1 m' _ _ CSH1 MUW). intros x Hx.
              apply OW. right. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serEntA.ser_shpat in Hx.
              cbn [map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add] in Hx.
              rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div in Hx. unfold SHB in Hx.
              clear - Hx F0AT AL. Z.div_mod_to_equations. lia. }
          eapply (BACK 0 F RNG d s c m LA LBL errv m1 m' F0 bs (-8) (-8) (-8) (-8) (-8) (-8) ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
            [exact AOK| exact FP| exact MO| exact S1E| exact SAB| exact SZS| exact SWS| exact EF| exact SAV1| exact KI| exact FRM].
      - intros E; exfalso; lia.
      - intros E; exfalso; lia.
      - intros E; exfalso; lia. }
    intros ms' P. exact P.
  Qed.

  Theorem ser_raw_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_raw_A_stmt AI glob_shzA.
  Proof. intros librep hp LL ENV. exact (ser_bytes_topA librep hp LL ENV _ (or_introl eq_refl)). Qed.

  Theorem ser_zbuf_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_zbuf_A_stmt AI glob_shzA.
  Proof. intros librep hp LL ENV. exact (ser_bytes_topA librep hp LL ENV _ (or_intror eq_refl)). Qed.
End SerRawA.
