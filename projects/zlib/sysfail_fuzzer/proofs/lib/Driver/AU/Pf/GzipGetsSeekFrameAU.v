(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Frame Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU GzCallAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsFetchFrameAU GzipGetcCallerAU
  GzipGetcIdleAU GzipGetsLineAU CharNativeRepresentationAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipGetsFetchFrameAU.
Local Notation io := AddrAUS.d_sc_io.
Local Notation image := psegsAUS.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation window d lib p g := (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g a \/ GzReadP.in_buf io 1 a).

Theorem terminated {rc:runConstT} resv D T R m st d lb lib fk L ra sp tp fc lo B p g Rx mx sx dx libx h fcx final old :
  let top:=bv_unsigned sp in let zero:=Z_to_bv 8 0 in
  4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  F.tracked D L lb fk lo B p 1 sp tp R m d lib g Rx mx sx dx libx h ->
  pre resv D 0 L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> hand mx dx libx p h ->
  rw_cells image mx io [CB 32769 old] -> rw_cells image final io [C1 zero] ->
  munch [(io,io+1);(top-144,top)] mx final -> wmono image mx final -> mem_inv image final -> stk image final lo top ->
  GzipGetcIdleAU.native_post D sp tp L R lb lib fk (window d lib p g) lo m sx dx final libx fcx B Rx /\
  GzCallAU.gz_lkeepA d dx lib libx /\ hand final dx libx p h /\ GzipGetsLineAU.line final (Some [0]) /\
  rw_cells image final io [CB 32769 (zero::skipn 1 old)].
Proof.
  intros top zero depth before active parent represented data written edits wm valid free.
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D 0 L Rx mx sx dx lb libx fk ra sp tp fcx lo B p h
    depth parent represented) as (above & upper & floor & low & _). fold top in low.
  assert (current:GzipGetcIdleAU.native_post D sp tp L Rx lb libx fk (window dx libx p h) lo mx sx dx final libx fcx B Rx).
  { eapply GzipReadBufferLoopFrameAU.caller;first [exact parent|exact represented|eassumption|lia|idtac].
    eapply munch_weaken;[|exact edits]. intros a outside_;fold top in outside_;cbn [outside] in *;intuition lia. }
  pose proof (F.stored D L lb fk lo B p 1 ra sp tp resv T R m st d lib g fc before ltac:(lia) 0 Rx mx sx dx libx h fcx
    final h active parent represented eq_refl eq_refl current) as ((f & all) & _ & keep & _).
  split;[exact (conj (proj1 all) (conj (proj1 (proj2 current)) (proj2 (proj2 all))))|]. split;[exact keep|].
  split.
  - eapply (CharNativeRepresentationAU.handle_kept mx final dx lb libx fk p h represented wm).
    pose proof parent as [(heap & _) _].
    intros id addr len member. pose proof (Heap.AI_block_bounds AI _ _ _ _ _ _ heap member) as (bottom & _ & hi).
    pose proof (Heap.AI_block AI _ _ _ _ _ _ _ _ heap member) as (positive & _).
    change (AddrAUS.img_hi<=addr) in bottom. change (addr+len<=ATOP) in hi.
    assert (io+1<=AddrAUS.img_hi /\ io+1<=SHB) by (split;apply Z.leb_le;reflexivity).
    split;[lia|]. intros x inside. pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
    assert (shadow:SHB<=shadow_of x<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    split;apply edits;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in *;lia);
      unfold ATOP_MIN,HIGHMEM_LO in *;cbn [outside];intuition lia.
  - split;[exact (GzipGetsLineAU.one final written)|].
    change 32769%nat with (1+32768)%nat. apply (stage_siteSA_io_proof.rw_cells_CB_appA final io 1 32768 [zero]).
    + destruct written as ((_ & z) & wr);split;[split;[cbn;auto|exact z]|exact wr].
    + eapply rw_cells_transport;[apply stage_siteSA_io_proof.rw_cells_CB_suffixA;exact data|exact edits|exact wm|].
      change (disjoint_from [(io,io+1);(top-144,top)] (io+1) 32768).
      assert (io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity). pose proof (@ATOP_lo rc). cbn [disjoint_from];intuition lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipFetchCallerFrameAU
  GzRdOpsNrLeafPfAU GzipGetsMemchrWindowAU.
Module Saved := GzipFetchCallerFrameAU.
Local Notation pin := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).

Theorem header {rc:runConstT} resv D T0 T R m st d lb lib fk L ra sp tp fc lo B p n g Rx mx sx dx libx h fcx mid old cells :
  let top:=bv_unsigned sp in
  4368<=D -> 0<=n<=32768 -> pre resv D T0 L R m st d lb lib fk ra sp tp fc lo B ->
  F.tracked D L lb fk lo B p n sp tp R m d lib g Rx mx sx dx libx h ->
  pre resv D T L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> pin mx tp -> hand mx dx libx p h ->
  gz_blkA mx p -> gz_fpA Rx p -> GzRdOpsNrLeafPfAU.nrl_geoA 144 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA Rx 144 top ->
  rw_cells image mx io [CB 32769 old] -> Z.of_nat (cells_size cells)=144 ->
  munch [(top-144,top)] mx mid -> wmono image mx mid -> mem_inv image mid ->
  stk image mid lo (top-144) -> rw_cells image mid (top-144) cells ->
  F.tracked D L lb fk lo B p n sp tp R m d lib g Rx mid sx dx libx h /\
  pre resv D T L Rx mid sx dx lb libx fk ra sp tp fcx lo B /\ pin mid tp /\
  hand mid dx libx p h /\ Saved.saved Saved.gzgets p mid Rx top lo cells /\ rw_cells image mid io [CB 32769 old].
Proof.
  intros top depth width original sofar before pinned represented block footprint geometry area data size writes wm valid short frame.
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D T L Rx mx sx dx lb libx fk ra sp tp fcx lo B p h depth before represented)
    as (above & hi & floor & enough & _). fold top in enough.
  pose proof before as [(heap & _ & _ & _ & _ & _ & _ & _ & heap_floor & _) _].
  change (ATOP+4096<=lo) in heap_floor. pose proof geometry as (_ & _ & ceiling & _);change (top<=2^47) in ceiling.
  pose proof (stk_release image mid lo (top-144) cells short frame ltac:(lia)) as stack.
  rewrite size in stack;replace (top-144+144) with top in stack by ring.
  assert (current:GzipGetcIdleAU.native_post D sp tp L Rx lb libx fk
    (fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks dx) libx) p h a \/ GzReadP.in_buf io n a) lo mx sx dx mid libx fcx B Rx).
  { eapply GzipReadBufferLoopFrameAU.caller;first [exact before|exact represented|eassumption|lia|idtac].
    eapply munch_weaken;[|exact writes]. intros a outside_;fold top in outside_;cbn [outside] in *;intuition lia. }
  split;[exact (F.stored D L lb fk lo B p n ra sp tp resv T0 R m st d lib g fc original ltac:(lia)
    T Rx mx sx dx libx h fcx mid h sofar before represented eq_refl eq_refl current)|].
  destruct (GzipReadBufferLoopFrameAU.reenter resv D T L Rx mx mid sx dx lb libx fk ra sp tp fcx lo B p h n
    ltac:(lia) width before pinned represented current) as [next strong].
  split;[exact next|]. split;[exact strong|]. split.
  - exact (proj2 (GzipGetsMemchrWindowAU.stack_preserves L Rx (ModelA.psa_m sx) lb libx fk mx mid dx p h
      (top-144) top heap represented ltac:(lia) ceiling writes wm)).
  - split.
    + assert (kept:gz_blkA mid p).
      { eapply gz_blkA_munch;[| |exact block|exact writes].
        - assert (0<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity);lia.
        - intros a hit. pose proof (@ATOP_lo rc). unfold ATOP_MIN,HIGHMEM_LO in *;cbn [outside];intuition lia. }
      assert (apart:p+248<=top-144) by lia.
      exact (conj kept (conj (conj frame (conj short (conj valid (conj geometry area)))) (conj (or_introl apart) footprint))).
    + eapply rw_cells_transport;[exact data|exact writes|exact wm|].
      assert (io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity). pose proof (@ATOP_lo rc).
      change (disjoint_from [(top-144,top)] io 32769);cbn [disjoint_from];intuition lia.
Qed.
