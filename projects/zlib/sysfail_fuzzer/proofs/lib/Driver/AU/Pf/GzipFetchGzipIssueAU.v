(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLoopSetupAU GzipFetchGzipDispatchAU
  GzipFetchGzipRepresentationAU GzipLookReturnedAU GzipAvailOuterAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Frame:=GzipFetchLoopSetupAU. Module O:=GzipAvailOuterAU. Module F:=GzipAvailFrameAU.
Module Dispatch:=GzipFetchGzipDispatchAU. Module H:=GzipFetchGzipRepresentationAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Definition link:=wz (AddrAUS.f_gz_fetch+424).
Theorem call {rc:runConstT} {A:Type} resv (area:Z->Prop) (inside:forall a,area a -> 0<=a<AddrAUS.img_hi)
   (resource:(word->option byte)->A->Prop) (local:LazyCallRegion.local_to image area resource) (ghost:A)
   D T L R m st d lb lib fk top tp fc lo B p g previous gp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
   a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  let q:=top-192 in let table:=bmapA (DState.d_blocks d) lib in
  0<D -> F.pre resv D T L R m st d lb lib fk link (wz q) tp fc lo B -> pin m tp -> rep m table p g -> GzReadM.gz_rhinv g -> gz_how g=GZIP ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top ->
  Frame.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> Frame.locals p q m -> resource m ghost ->
  evtF image R (fun ms=>exists mf b1 bo oo k,
    ms=MS (mkR link (wz q) gp tp t0 t1 t2 (wz p) c1 (wz p) b1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_decomp) fc None mf (seg_rom image) /\ F.pre resv D T L R mf st d lb lib fk link (wz q) tp fc lo B /\
    pin mf tp /\ rep mf table p g /\ gz_out g=Some (bo,oo) /\ table bo=Some k /\
    rw_cells image mf (p+160) [C8 (wz (ab3_addr k))] /\ rw_cells image mf (p+168) [C4 (wz (2*gz_size g))] /\
    Frame.locals p q mf /\ resource mf ghost /\ munch (Dispatch.writes p) m mf /\ wmono image m mf /\
    F.post D (wz q) tp L R lb lib fk (fun a=>p+160<=a<p+172) lo m st d mf lib fc B R)
    (MS (mkR previous (wz q) gp tp t0 t1 t2 (wz p) c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
       fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom image)).
Proof.
  intros q table depth pre0 pinned original rh gzip geo range regs slots held.
  pose proof pre0 as [(hp & _ & _ & _ & _ & sys_pre & errno & _ & floor & valid & _) (thread & _)].
  pose proof original as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & selfhit & addr & hsize) & _).
  assert (listed:In self lib) by (eapply bmapA_In;exact selfhit).
  assert (member:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as above;change (AddrAUS.img_hi<=ab3_addr self) in above.
  pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member))) as below;change (ab3_addr self+ab3_size self<=ATOP) in below.
  change (ATOP+4096<=lo) in floor. pose proof (proj1 geo) as bottom.
  destruct (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p g hp original rh) as (blk & footprint & _).
  destruct (H.fields m table p g original rh gzip) as (bo & oo & k & oldptr & oldcap & supplied & mapped & size & how & capacity & out & oldptrcell & oldcapcell).
  eapply evtF_mono.
  - eapply (Dispatch.call p (gz_size g) (wz (ab3_addr k)) top lo R m previous gp tp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
     a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc oldptr oldcap).
    all:first [eassumption|unfold Frame.registers,Frame.locals in regs,slots;tauto|lia].
  - intros ms (mf & b1 & -> & next & count & changes & mono & inv).
    assert (wider:munch [(lo,bv_unsigned (wz q));(p+160,p+160+12);TrampSysStmt.errno_ivl tp] m mf) by
      (eapply munch_weaken;[|exact changes];intros a away;cbn [Dispatch.writes outside] in *;intuition lia).
    assert (err:rw_cells image mf (C.gzc_errno_addrA tp) [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]).
    { eapply rw_cells_transport;[exact (proj1 errno)|exact changes|exact mono|].
      rewrite thread;assert (C.gzc_errno_addrA (wz C.gzc_RATPA)+4<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
      cbn [Dispatch.writes disjoint_from cells_size csize];intuition lia. }
    assert (effect:F.post D (wz q) tp L R lb lib fk (fun x=>p+160<=x<p+160+12) lo m st
      (F.state d (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))) mf lib fc B R).
    { destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys_pre) as (system & stack & _).
      eapply (F.restore resv D T L R m mf st d lb lib fk link (wz q) tp fc lo B lo (bv_unsigned (wz q)) (p+160) 12 self);
        first [exact pre0|assumption|lia|idtac].
      - eapply munch_weaken;[|exact wider]. intros point outside_;unfold F.writes in outside_;cbn [outside] in *;tauto.
      - eapply WriterCommitAU.stack_up;[exact stack|exact mono|lia].
      - eapply ASpPresSAU.sys_cells_munchSAU;[exact system|exact changes|].
        assert (TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
        cbn [Dispatch.writes disjoint_from];intuition lia. }
    destruct (F.next resv D T L R m mf st d lb lib fk link (wz q) tp fc lo B (p+160) 12 self
      (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) depth pre0 (proj1 pinned) listed ltac:(lia) ltac:(lia) effect)
      as (pre1 & _ & keep_pin).
    rewrite O.state_same in pre1,effect.
    replace (p+160+12) with (p+172) in effect by ring.
    assert (inactive:GzStateP.gz_has_def g=false).
    { pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & streams & _).
      destruct (streams gzip) as (z & ist & stream);unfold GzStateP.gz_has_def;rewrite stream;reflexivity. }
    pose proof (H.restore L R m mf (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p g (ab3_addr k) (2*gz_size g)
       hp original inactive changes mono next count) as represented.
    assert (slots':Frame.locals p q mf).
    { unfold Frame.locals in slots |- *;repeat match type of slots with _ /\ _ => let cell:=fresh "spill" in destruct slots as [cell slots] end.
      repeat match goal with |- _ /\ _=>split end.
      all:eapply rw_cells_transport;[eassumption|exact changes|exact mono|unfold q in *;cbn [Dispatch.writes disjoint_from cells_size csize];intuition lia]. }
    assert (held':resource mf ghost).
    { eapply local;[|exact held]. eapply LazyCallRegion.munch_agrees;[|exact changes|exact mono].
      intros a band;pose proof (inside a band).
      assert (AddrAUS.img_hi<2^64) by (apply Z.ltb_lt;reflexivity);cbn [Dispatch.writes outside];intuition lia. }
    exists mf,b1,bo,oo,k;split;[reflexivity|].
    exact (conj pre1 (conj (keep_pin pinned) (conj represented (conj supplied (conj mapped (conj next (conj count (conj slots' (conj held' (conj changes (conj mono effect))))))))))).
Qed.
