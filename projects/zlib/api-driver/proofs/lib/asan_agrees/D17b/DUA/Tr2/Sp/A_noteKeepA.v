(*                      (api r2         , ASan pin         , lps         ;                         ,              FREE row):
                                 = the r2 twin (            same base name, same lemma names note_outside_heapA,
   note_keeps_heapA, note_keeps_heap_bytesA, note_outside_heap_shadowA, note_keeps_heap_shzA) of        
   D17b/DUA/Sp/A_noteKeepA.v (replay-free by grep -c). Made by       's        recipe with           's tools:              
   (no change: no image address),              (11 From lines, 22 qualified names: the r2 ASan vocabulary, FrameShA, and
        's D17b/DUA/Tr2/Sp/{A_minvA, A_nsiteS, ShadowKitA}), strmap_a1 apply (0 renames); no hand row applies. Section
   hypotheses FHB, FGEO as 11-15 (FrameShA's laws; discharged at the top). *)
(*         (r0           ,          's               on                       , option (ii)): a note keeps every byte of
   a live heap block. note_postAo (A_nsiteSo) gives only `munch (noteWA F sp) m m'`, and noteWA holds the whole fake
   region; FrameShA r3's frame_hb_a (a heap block lies apart from the fake region) is what separates them. The other
   windows of noteWA miss a heap block by the layout: the stack and its shadow sit above ATOP (actx_siteA), V's cells
   sit in a fake block (AI_blocks_disjoint), and RSTDOUT / RSTDOUT_BUF lie below the heap's low window. Shared by
   arm 20 (inf_push,        ) and arm 10 (def_push,        ): sc_out's produced bytes survive the notes before the
   report and keep. FHB is a Section hypothesis (FrameShA.frame_hb_AI_of discharges it at the top).
   r2 (                  , for the reports' shadow facts): the same for the block's SHADOW bytes
   (note_outside_heap_shadowA, note_keeps_heap_shzA), which also need the fake region's alignment: Section hypothesis
   FGEO : FrameShA.frame_geo_a AI (FrameShA.frame_geo_AI_of at the top). r1's three lemmas are unchanged. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_nsiteS ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Section NK.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis FHB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_hb_a AI.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** an address of a live heap block lies outside a note's write window *)
  Lemma note_outside_heapA : forall F LA LBL RNG st m sp b a,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    ab3_addr b <= a < ab3_addr b + ab3_size b ->
    0 <= a < 2^64 /\ outside (A_nsiteS.noteWA F sp) a.
  Proof.
    intros F LA LBL RNG st m sp [[p A0] n] a AOK SPS HP Hb Ha.
    unfold ab3_addr, ab3_size in Ha. cbn [fst snd] in Ha.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FHB _ _ _ _ _ p A0 n HP (In_LBa_l _ _ _ _ Hb)) as HF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FL1 & FL2).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (B0 & _ & B1).
    unfold ab3_addr, ab3_size in B0, B1. cbn [fst snd] in B0, B1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in B0.
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as DV.
    cbn in DV.
    unfold A_nsiteS.noteWA. cbn [outside]. rewrite !shadow_of_div.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      V_A, A_V_OFF, A_V_SIZE, SHB, ARM_STACK_A, HIGHMEM_LO in *.
    clear - Ha B0 B1 HF FL1 FL2 DV VSZ ALO ALS AAB AB47 AL AH SPS.
    Z.div_mod_to_equations. repeat split; lia.
  Qed.

  (** THE LAW: a note keeps every byte of a live heap block (ac_lb F ++ LA ++ LBL, MemInvAo's lists) *)
  Lemma note_keeps_heapA : forall F LA LBL RNG st m m' sp b a,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    munch (A_nsiteS.noteWA F sp) m m' ->
    ab3_addr b <= a < ab3_addr b + ab3_size b ->
    m' (Mem.wa a) = m (Mem.wa a).
  Proof.
    intros F LA LBL RNG st m m' sp b a AOK SPS HP Hb MU Ha.
    destruct (note_outside_heapA F LA LBL RNG st m sp b a AOK SPS HP Hb Ha) as (A64 & OUT).
    apply MU. rewrite Mem.wa_unsigned by lia. exact OUT.
  Qed.

  (** the same for a bytes_at fact inside one live heap block *)
  Lemma note_keeps_heap_bytesA : forall F LA LBL RNG st m m' sp b A bs,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    munch (A_nsiteS.noteWA F sp) m m' ->
    ab3_addr b <= A -> A + Z.of_nat (length bs) <= ab3_addr b + ab3_size b ->
    bytes_at psegs m A bs -> bytes_at psegs m' A bs.
  Proof.
    intros F LA LBL RNG st m m' sp b A bs AOK SPS HP Hb MU H1 H2 BY.
    apply (ShadowKitA.bytes_at_munch psegs _ m m' A bs BY MU). intros i Hi.
    apply (note_outside_heapA F LA LBL RNG st m sp b); [assumption ..| lia].
  Qed.

  (** r2: the SHADOW of a live heap block too (its shadow bytes lie below the high heap window, above the image, and
      apart from the fake region's shadow because the fake region is 4096-aligned: FrameShA.frame_geo_a) *)
  Hypothesis FGEO : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.frame_geo_a AI.

  Lemma note_outside_heap_shadowA : forall F LA LBL RNG st m sp b x,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    shadow_of (ab3_addr b) <= x <= shadow_of (ab3_addr b + ab3_size b - 1) ->
    0 <= x < 2^64 /\ outside (A_nsiteS.noteWA F sp) x.
  Proof.
    intros F LA LBL RNG st m sp [[p A0] n] x AOK SPS HP Hb Hx.
    unfold ab3_addr, ab3_size in Hx. cbn [fst snd] in Hx.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FHB _ _ _ _ _ p A0 n HP (In_LBa_l _ _ _ _ Hb)) as HF.
    pose proof (FGEO _ _ _ _ _ HP) as (FA & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & FL1 & FL2).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (B0 & BN & B1).
    unfold ab3_addr, ab3_size in B0, BN, B1. cbn [fst snd] in B0, BN, B1.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in B0.
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as VBK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in VBK.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in VBK, FKR.
    unfold A_nsiteS.noteWA. cbn [outside]. rewrite !shadow_of_div in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
      V_A, A_V_OFF, A_V_SIZE, SHB, ARM_STACK_A, HIGHMEM_LO in *.
    clear - Hx B0 BN B1 HF FA FL1 FL2 VBK VSZ ALO ALS AAB AB47 AL AH SPS FKR.
    Z.div_mod_to_equations. repeat split; lia.
  Qed.

  (** a shadow-zero fact (shz) inside one live heap block survives a note *)
  Lemma note_keeps_heap_shzA : forall F LA LBL RNG st m m' sp b P n,
    actx_siteA F -> sp <= ac_sp F ->
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    munch (A_nsiteS.noteWA F sp) m m' ->
    ab3_addr b <= P -> 0 < n -> P + n <= ab3_addr b + ab3_size b ->
    shz psegs m P n -> shz psegs m' P n.
  Proof.
    intros F LA LBL RNG st m m' sp b P n AOK SPS HP Hb MU H1 N0 H2 (r & RL & U).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (B0 & BN & B1).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in B0.
    exists r. split; [exact RL|]. unfold u8ro in *.
    apply (ShadowKitA.bytes_at_munch psegs _ m m' _ _ U MU). intros i Hi.
    unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
    pose proof (nshz_pos P n ltac:(lia) N0) as NP.
    unfold nshz in Hi, NP.
    apply (note_outside_heap_shadowA F LA LBL RNG st m sp b); [assumption ..|].
    rewrite !shadow_of_div. rewrite !Z.shiftr_div_pow2 in Hi, NP by lia. change (2 ^ 3) with 8 in Hi, NP.
    unfold SHB in *. clear - Hi NP H1 H2 B0 BN N0. Z.div_mod_to_equations. lia.
  Qed.
End NK.
