(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Cells Mem Step MState ZBridge RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LayoutA GzCallAU GzCallInstSAU GzDeflCvSAU ArmStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateBlkA ZHooksS GzipDeflateInvariant GzipOutputState GzipOutputCursor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDeflBridgeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU AsanW.AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDriverInputAU GzipLiveInputAU GzipCompressErrorStateAU.

Local Opaque deflate_gm.
Section Input.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation kept := (GzCallAU.gz_str_keptA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA
    GzCallInstSAU.gzc_sys_fpA (GzCallInstSAU.gzc_aclientA AI)).
  #[local] Abbreviation cpre := (@GzDeflCvSAU.cpreA rc (Heap.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
    ArmStmtSAU.atraces_okA (fun L => Heap.aresv_ok L resv)).
  #[local] Abbreviation cpost := (@GzDeflCvSAU.cpostA rc (Heap.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA
    GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
    GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).

  #[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
  #[local] Abbreviation map_for d LBL := (bmapA (DState.d_blocks d) LBL).
  #[local] Abbreviation footprint d LBL p g := (GzStateBlkA.gzfpA (map_for d LBL) p g).
  #[local] Abbreviation dstate := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

  Definition readable L R m (d : dstate) LB LBL FK sp tp p g ext :=
    forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
      GzipLiveInputAU.window L R m LB LBL FK sp tp a (gz_avail_in g) ext /\
      forall x, a <= x < a+gz_avail_in g -> ~ footprint d LBL p g x.

  Lemma entry L R m d LB LBL FK sp tp p g ext :
    (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
      0<a /\ gz_avail_in g<2^31 /\ Mem.bytes_at psegsAUS m a (GzStateP.zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\
      GzWrite_m.byte_list ext /\ gz_avail_in g<=Z.of_nat (length ext) /\
      kept (GzCallAU.gz_blocksA LB LBL FK) sp tp a (gz_avail_in g) /\ TrampSysStmt2SAU.buf_asanA m R a (gz_avail_in g) /\
      forall x, a<=x<a+gz_avail_in g -> ~ footprint d LBL p g x) ->
    GzipDriverInputAU.origin GzCallInstSAU.gzc_glob_shzA (GzCallInstSAU.gzc_aclientA AI) L g ->
    readable L R m d LB LBL FK sp tp p g ext.
  Proof.
    intros bytes origin a ptr pos. destruct (bytes a ptr pos) as (lo & hi & mbytes & each & len & client & sh & apart).
    destruct (origin a ptr pos) as (fake & static). split; [|exact apart].
    exact (conj lo (conj (conj pos hi) (conj len (conj each (conj mbytes (conj sh (conj client (conj static fake)))))))).
  Qed.

  Lemma app_memory L R m d LB LBL FK st p g :
    Heap.AHEAP AI L R st (GzCallAU.gz_blocksA LB LBL FK) m -> handle m d LBL p g ->
    forall x, footprint d LBL p g x -> LayoutA.amem_rng x 1.
  Proof.
    intros heap (_ & rep & _ & _ & owned) x inside.
    assert (inside_block : exists k, In k LBL /\ ab3_addr k<=x<ab3_addr k+ab3_size k).
    { destruct owned as (_ & listed & _).
      destruct inside as [state|(b & k & id & _ & mapped & range)].
      - destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (k & located & address & size) & _).
        destruct (listed (gz_self g) ltac:(now left)) as (k' & found & live).
        rewrite located in found. injection found as <-. exists k. split; [exact live|lia].
      - destruct (listed b id) as (k' & found & live).
        rewrite mapped in found. injection found as <-. exists k. exact (conj live range). }
    destruct inside_block as (k & member & low & high).
    assert (listed : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app; now right. }
    destruct (GzCallInstSAU.gzc_aheap_winA AI AciLocaleSAU.LOCP_SAU ltac:(split;apply Z.leb_le;reflexivity)
      L R st _ m k x 1 heap listed low ltac:(lia) ltac:(lia)) as ((ok & _) & _). change (LayoutA.amem_rng x 9) in ok. unfold LayoutA.amem_rng in ok |- *. lia.
  Qed.

  Lemma after_deflate D T L R st d LB LBL FK m m' lo B ra sp tp fc fc' p g ext z ds ds' zr flush :
    let g' := GzDeflBridgeP.gz_dupd g (zr_strm zr) ds' (zr_output zr) (zr_consumed zr) in
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> 0 <= D ->
    cpost D sp tp L R LB LBL FK (footprint d LBL p g) lo m st d m' LBL fc' B R ->
    handle m d LBL p g -> gz_size g <> 0 -> gz_direct g = 0 -> gz_strm g = GzDef z ds ->
    deflate_gm gz_header_zero ds (mkZCall (GzWrite_m.in_src g ext) (gz_avail_out g) z) flush = (ds',zr) ->
    GzipCompressErrorStateAU.state m d LBL g m' d LBL g' p ->
    readable L R m d LB LBL FK sp tp p g ext ->
    readable L R m' d LB LBL FK sp tp p g' (snd (GzWrite_m.in_adv g ext (zr_consumed zr))).
  Proof.
    intros g' pre depth post physical size direct stream call returned prior a newptr active.
    pose proof returned as (_ & _ & _ & decreasing & _).
    change (gz_avail_in g-zr_consumed zr<=gz_avail_in g) in decreasing.
    change (0<gz_avail_in g-zr_consumed zr) in active.
    change (GzWrite_m.ptr_add (gz_next_in g) (zr_consumed zr) = GpAt a) in newptr.
    destruct (gz_next_in g) as [off|addr] eqn:oldptr; [discriminate newptr|]. injection newptr as <-.
    destruct (prior addr oldptr ltac:(lia)) as (old & apart).
    pose proof (app_memory L R m d LB LBL FK _ p g (proj1 (proj1 pre)) physical) as app.
    assert (same : GzipLiveInputAU.window L R m' LB LBL FK sp tp addr (gz_avail_in g) ext).
    { eapply GzipLiveInputAU.across; [exact pre|exact depth|exact post|exact old|exact apart|exact app]. }
    split.
    { change (GzipLiveInputAU.window L R m' LB LBL FK sp tp (addr+zr_consumed zr) (gz_avail_in g-zr_consumed zr)
       (match gz_next_in g with GpAt _ => GzWrite_m.zskip (zr_consumed zr) ext | GpBuf _ => ext end)).
      rewrite oldptr. apply GzipLiveInputAU.consume; [exact same|lia]. }
    destruct physical as (_ & _ & _ & ((simple & extra) & _) & _).
    pose proof ((proj1 (proj2 extra)) z ds stream) as (checked & _).
    pose proof (GzipDeflateInvariant.blocks _ _ _ _ _ checked call) as ids.
    pose proof simple as (_ & _ & _ & _ & _ & _ & _ & _ & _ & init).
    destruct (init size) as (_ & _ & _ & _ & compressed).
    destruct (compressed direct) as (b & os & z0 & ds0 & q & output & _).
    intros x range keyed. apply (apart x ltac:(change (addr+zr_consumed zr <= x < addr+zr_consumed zr+(gz_avail_in g-zr_consumed zr)) in range;lia)).
    unfold GzStateBlkA.gzfpA in keyed |- *. unfold g' in keyed.
    rewrite (GzDeflBridgeP.gz_blks_dupd_d _ _ _ _ _ _ _ _ _ stream output ids) in keyed. exact keyed.
  Qed.

  Lemma unchanged D T L R R' st st' d d' LB LBL FK m m' lo B ra sp tp fc fc' p g ext :
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> 0 <= D ->
    cpost D sp tp L R LB LBL FK (footprint d LBL p g) lo m st' d' m' LBL fc' B R' ->
    DState.d_blocks d' = DState.d_blocks d -> handle m d LBL p g -> readable L R m d LB LBL FK sp tp p g ext ->
    readable L R' m' d' LB LBL FK sp tp p g ext.
  Proof.
    intros pre depth post blocks physical prior a ptr active.
    destruct (prior a ptr active) as [old apart]. split; [|now rewrite blocks].
    eapply GzipLiveInputAU.across; [exact pre|exact depth|exact post|exact old|exact apart|].
    eapply app_memory; [exact (proj1 (proj1 pre))|exact physical].
  Qed.

  Lemma after_output D T L R st st' d d' LB LBL FK m m' lo B ra sp tp fc fc' p g ext op :
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> 0 <= D ->
    cpost D sp tp L R LB LBL FK (footprint d LBL p g) lo m st' d' m' LBL fc' B R ->
    DState.d_blocks d' = DState.d_blocks d -> handle m d LBL p g -> readable L R m d LB LBL FK sp tp p g ext ->
    readable L R m' d' LB LBL FK sp tp p (GzipOutputState.result op g) ext.
  Proof.
    intros pre depth post blocks physical prior a ptr active.
    assert (same : readable L R m' d' LB LBL FK sp tp p g ext).
    { eapply unchanged; [exact pre|exact depth|exact post|exact blocks|exact physical|exact prior]. }
    destruct op; exact (same a ptr active).
  Qed.

  Lemma after_wr_out D T L R R' st st' d d' LB LBL FK m m' lo B ra sp tp fc fc' p g g' ext fuel ok gh gh' :
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> 0 <= D ->
    cpost D sp tp L R LB LBL FK (footprint d LBL p g) lo m st' d' m' LBL fc' B R' ->
    DState.d_blocks d' = DState.d_blocks d -> handle m d LBL p g -> readable L R m d LB LBL FK sp tp p g ext ->
    GzWrite_m.wr_out (ZHooksS.hooksS ZHooksD.G0) fuel g gh = Prog.MRet ((ok,g'),gh') ->
    readable L R' m' d' LB LBL FK sp tp p g' ext.
  Proof.
    intros pre depth post blocks physical prior run a ptr active.
    destruct (GzipOutputCursor.wr_out_cursor _ _ _ _ _ _ run) as (cursor & amount & self & ids).
    rewrite cursor in ptr. rewrite amount in active |- *.
    assert (same : readable L R' m' d' LB LBL FK sp tp p g ext).
    { eapply unchanged; eassumption. } destruct (same a ptr active) as [old apart]. split; [exact old|].
    unfold GzStateBlkA.gzfpA. now rewrite ids,self.
  Qed.

  Lemma after_report D T L R R' st st' d d' LB LBL LBL' FK m m' lo B ra sp tp fc fc' p g ext a :
    cpre D T L R m st d LB LBL FK ra sp tp fc lo B -> 0 <= D ->
    cpost D sp tp L R LB LBL FK (footprint d LBL p g) lo m st' d' m' LBL' fc' B R' ->
    handle m d LBL p g -> readable L R m d LB LBL FK sp tp p g ext -> gz_next_in g = GpAt a ->
    0 < gz_avail_in g -> GzipLiveInputAU.window L R' m' LB LBL' FK sp tp a (gz_avail_in g) ext.
  Proof.
    intros pre depth post physical prior a0 active. destruct (prior a a0 active) as [old apart].
    eapply GzipLiveInputAU.across; [exact pre|exact depth|exact post|exact old|exact apart|].
    eapply app_memory; [exact (proj1 (proj1 pre))|exact physical].
  Qed.
End Input.
