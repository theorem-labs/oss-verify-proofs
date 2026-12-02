(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/D6A/RtCellsHeapA.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/D6A/RtCellsHeapA.v (            unreplayed edition, md5
   8eb5f4037e6da144523ab87c0e15bca5) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 (           ,                    +              ): the 11-15 GNU_RELRO [       ,        ) (AddrA seg2) -> [AddrAU.seg2_lo, AddrAU.seg2_hi) (segment 2 = GNU_RELRO in both builds, RETARGET-METHOD). *)
(*           (ASan line, shared kit, r0 DRAFT,           ): the runtime cells D6A/RtCellsA.rt_cellsA survive any heap
   call. The heap interface's posts (AMalloc_iface.AI_malloc / AI_free) keep only the client addresses (aci, the blocks,
   the stack and shadow), and none of the runtime cells is a client address. But every cell is either a .got slot in
   the RELRO page, which every AHEAP state leaves unmapped (AI_relro: the image's own bytes), or a runtime datum that
   AHEAP fixes to one value (AI_rtcells: ABase.artcells). So rt_cellsA moves from any AHEAP state to any other. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Cells Step PropExec MState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA.
Import ListNotations.
Local Open Scope Z_scope.

Section WithSegs.
Variable segs : list Segment.

(** what a cell needs of a byte to carry from [m] to [m']: the same reading, and still writable *)
Definition rd_keep (m m' : word -> option byte) (x : Z) : Prop :=
  mrd segs m' (wa x) = mrd segs m (wa x) /\ (wview segs m (wa x) <> None -> wview segs m' (wa x) <> None).

Lemma rd_keep_none : forall m m' x, m (wa x) = None -> m' (wa x) = None -> rd_keep m m' x.
Proof.
  intros m m' x H H'. unfold rd_keep, mrd. rewrite H, H'. split; [reflexivity|].
  unfold wview. rewrite H, H'. intros W; exact W.
Qed.

(* two cell facts on the same cells give every byte the same reading, and writability in the second *)
Lemma rd_keep_cells : forall m m' G gcs x,
  rw_cells segs m G gcs -> rw_cells segs m' G gcs -> G <= x < G + Z.of_nat (cells_size gcs) -> rd_keep m m' x.
Proof.
  intros m m' G gcs x ((WF & B0 & B1 & B) & _) ((_ & _ & _ & B') & _ & _ & W') Hx.
  pose proof (cells_bytes_length gcs WF) as BL.
  assert (Hi : (Z.to_nat (x - G) < length (cells_bytes gcs))%nat) by (rewrite BL; lia).
  assert (Ex : G + Z.of_nat (Z.to_nat (x - G)) = x) by lia.
  split.
  - rewrite <- Ex. rewrite (B' _ Hi), (B _ Hi). reflexivity.
  - intros _. specialize (W' (x - G) ltac:(lia)). replace (G + (x - G)) with x in W' by lia. exact W'.
Qed.

Lemma rw_cells_keep : forall m m' A cs,
  rw_cells segs m A cs -> (forall x, A <= x < A + Z.of_nat (cells_size cs) -> rd_keep m m' x) -> rw_cells segs m' A cs.
Proof.
  intros m m' A cs ((WF & B0 & B1 & B) & W0 & W1 & W) K.
  pose proof (cells_bytes_length cs WF) as BL.
  split; [split; [exact WF|]|].
  - split; [exact B0|]. split; [exact B1|]. intros i Hi. rewrite <- (B i Hi).
    rewrite BL in Hi. exact (proj1 (K (A + Z.of_nat i) ltac:(lia))).
  - split; [exact W0|]. split; [exact W1|]. intros i Hi. apply (proj2 (K (A + i) ltac:(lia))). apply W. exact Hi.
Qed.

Lemma rdn_ext_mrd : forall k m1 m2 (a : word),
  bv_unsigned a + Z.of_nat k <= 2^64 ->
  (forall x : word, bv_unsigned a <= bv_unsigned x < bv_unsigned a + Z.of_nat k -> mrd segs m1 x = mrd segs m2 x) ->
  rdn segs m1 a k = rdn segs m2 a k.
Proof.
  intros k. induction k as [|k IH]; intros m1 m2 a Hnw Hext; [reflexivity|].
  cbn [rdn].
  pose proof (Hext a ltac:(pose proof (u64_range a); lia)) as E. unfold mrd in E. rewrite E.
  destruct k as [|k'].
  - reflexivity.
  - assert (Hu1 : bv_unsigned (a + 1)%bv = bv_unsigned a + 1) by (apply u_add1; lia).
    rewrite (IH m1 m2 (a + 1)%bv ltac:(lia) ltac:(intros x Hx; apply Hext; lia)). reflexivity.
Qed.

Lemma cell_keep : forall m m' a w v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell segs m a w v -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  (forall x, a <= x < a + Z.of_nat w -> rd_keep m m' x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell segs m' a w v.
Proof.
  intros m m' a w v H Ha Hw K. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in *.
  destruct w as [|w']; [exact H|].
  rewrite <- H. apply rdn_ext_mrd.
  - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw. rewrite unsigned_lit by lia. lia.
  - intros x Hx. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw in Hx. rewrite unsigned_lit in Hx by lia.
    pose proof (proj1 (K (bv_unsigned x) Hx)) as E. unfold wa in E. rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

End WithSegs.

Section Heap.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

(** the runtime cells hold in every heap state once they hold in one *)
Lemma rt_cellsA_heap : forall (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface) L RNG st LB m
    L' RNG' st' LB' m',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI L' RNG' st' LB' m' ->
  rt_cellsA m -> rt_cellsA m'.
Proof.
  intros AI L RNG st LB m L' RNG' st' LB' m' H H' RT.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ H) as AC.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ H') as AC'.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ H) as RR.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ H') as RR'.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in AC, AC'.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with s6a_segs in AC, AC'.
  destruct AC as (_ & _ & _ & G4ab & Gd38 & Gd40 & Ge18 & Ge20 & _).
  destruct AC' as (_ & _ & _ & G4ab' & Gd38' & Gd40' & Ge18' & Ge20' & _).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in RR, RR'.
  assert (KR : forall x, AddrAU.seg2_lo <= x < AddrAU.seg2_hi -> rd_keep s6a_segs m m' x)
    by (intros x Hx; apply rd_keep_none; [apply RR| apply RR']; lia).
  destruct RT as ((SG & SV) & UO & UG & (C1 & C2 & C3 & C4) & (L1 & L2)).
  unfold A_SHGOT, A_SHVAR in SG, SV. unfold uar_on, A_UAR in UO. unfold A_UARGOT, A_UAR in UG.
  split; [split|]; [| | split; [| split; [| split]]].
  - unfold A_SHGOT. eapply rw_cells_keep; [exact SG|]. intros x Hx. cbn in Hx. apply KR. lia.
  - unfold A_SHVAR. eapply rw_cells_keep; [exact SV|]. intros x Hx. cbn in Hx.
    eapply rd_keep_cells; [exact Gd38| exact Gd38'|]. cbn. lia.
  - unfold uar_on, A_UAR. eapply rw_cells_keep; [exact UO|]. intros x Hx. cbn in Hx.
    eapply rd_keep_cells; [exact Gd40| exact Gd40'|]. cbn. lia.
  - unfold A_UARGOT, A_UAR. eapply rw_cells_keep; [exact UG|]. intros x Hx. cbn in Hx. apply KR. lia.
  - unfold rt_asan_mem. split; [| split; [| split]].
    + eapply cell_keep; [exact C1| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply KR. lia.
    + eapply cell_keep; [exact C2| lia| cbn; lia|]. intros x Hx. cbn in Hx.
      eapply rd_keep_cells; [exact Ge18| exact Ge18'|]. cbn. lia.
    + eapply cell_keep; [exact C3| lia| cbn; lia|]. intros x Hx. cbn in Hx.
      eapply rd_keep_cells; [exact G4ab| exact G4ab'|]. cbn. lia.
    + eapply cell_keep; [exact C4| lia| cbn; lia|]. intros x Hx. cbn in Hx.
      eapply rd_keep_cells; [exact G4ab| exact G4ab'|]. cbn. lia.
  - unfold rt_layoutA. split.
    + eapply rw_cells_keep; [exact L1|]. intros x Hx. cbn in Hx. apply KR. lia.
    + eapply rw_cells_keep; [exact L2|]. intros x Hx. cbn in Hx.
      eapply rd_keep_cells; [exact Ge20| exact Ge20'|]. cbn. lia.
Qed.

End Heap.
