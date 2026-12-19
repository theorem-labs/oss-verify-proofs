(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzOpenSAU GzWriteSAU GzRepsCAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileModelAU GzipBulkFileReadyAU GzipBulkFileReportAU
  GzipBulkFileErrorReturnAU GzipBulkReadFrameAU GzipBulkFileLoadStopAU GzipAvailFrameAU GzipRuntimePinAU
  GzipReadRetryInputAU GzipGetcRefillModelAU GzipReadFileLiftAU.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzipBulkFileModelAU. Module Ready:=GzipBulkFileReadyAU. Module Stop:=GzipBulkFileLoadStopAU. Module F:=GzipAvailFrameAU.
Module Return:=GzipBulkFileErrorReturnAU. Module Report:=GzipBulkFileReportAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU). Local Notation impl:=AU.D6A.ImplA.implMDA.
Local Notation count xs:=(Z.of_nat (length xs)). Local Notation file d:=(DslZlibS.zt_sys (DState.d_t d)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileLoadFileAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBytes Require ReadPoint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipLoad Require Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Shadow GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Binders Ports Premises.

Section Service.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition result D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp f fc
    (v:(Z*list Z*gzst)*DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) sx Rx last :=
  let '(((code,got),h),dx):=v in let top:=bv_unsigned sp in let base:=io+offset in
  exists r sy er,GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (file d) 0=(r,got,sy,er) /\
    if Stop.reported r er got then code= -1 /\ exists at_call,
      Ready.loaded resv D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp f fc r got sy er at_call /\
      Return.outcome D L R (ms_mem at_call) (F.state d sy er) lb lib fk p (Ready.flagged g r er) lo B sp gp tp temp base total remain h dx sx Rx last /\
      LazyCallRegion.agrees img GzipReadRetryInputAU.scratch (ms_mem at_call) (ms_mem last)
    else code=0 /\ h=Ready.flagged g r er /\ dx=F.state d sy er /\ sx=st /\ Rx=R /\
      Ready.loaded resv D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp f fc r got sy er last.
Theorem native_load D T L R m st d lb lib fk lo B p g offset (old:list byte) total remain
    parent sp link gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 f fc :
  let top:=bv_unsigned sp in let base:=io+offset in let cap:=count old in
  33136<=D -> GzOpenS.GZERROR_TICKS<=T -> 0<=offset -> 0<cap -> offset+cap<=32768 -> gz_mode g=GZ_READ ->
  F.pre resv D T L R m st d lb lib fk parent sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells img m base [CB (length old) old] ->
  impl R (lift (M.model g cap) d) st (result D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp f fc)
    (MS (GzipBulkReadFrameAU.registers link (wz (top-240)) gp tp t0 t1 t2 p total remain a0 a1 (wz cap) a3 a4 a5 a6 a7 temp (wz base) t3 t4 t5 t6)
      f (wz (AddrAUS.f_gz_read+744)) fc None m (seg_rom img)).
Proof.
  intros top base cap deep ticks start width span mode pre pinned hand bytes.
  destruct (GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (file d) 0) as [[[r got] sy] er] eqn:trace.
  pose proof (Ready.call resv D T L R m st d lb lib fk lo B p g offset old total remain parent sp link gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7
    temp t3 t4 t5 t6 f fc r got sy er ltac:(lia) start width span mode pre pinned hand bytes trace) as reads.
  destruct (Stop.reported r er got) eqn:reports.
  - set (fg:=Ready.flagged g r er).
    set (report:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk fg (-1) (Some (StrError.strerror_m er))).
    set (value:=fun h:gzst=>(-1,got,h)).
    eapply GzipReadFileLiftAU.transport with (after:=fun hk=>ZIface.sbind (report hk) (fun h=>ZIface.sret (value h)))(sy:=sy)(err:=er).
    + exact (M.reported d g cap r got sy er trace reports).
    + apply (GzipGetcRefillModelAU.map_result resv R _ _ value (fun h=>ZIface.sret (value h)));[reflexivity|].
      unfold AU.D6A.ImplA.implMDA;eapply SysStepF.implF_from_evtF;eapply evtF_mono;[exact reads|].
      intros at_call loaded. pose proof loaded as (route & before & strong & represented & countcell & prefix & spare & used & err & inner & changed & mono).
      rewrite reports in route;specialize (inner reports). fold fg in represented. change (gz_mode fg=GZ_READ) in mode.
      assert (place:0<p<2^64).
      { pose proof (proj1 (proj1 hand)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
          & (self & hit & addr & size) & _).
        assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk))
          by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
        pose proof (GzCallInstSAU.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ (proj1 (proj1 pre)) listed) as floor.
        pose proof (GzCallInstSAU.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ (proj1 (proj1 pre)) listed) as (_ & _ & bound).
        change (AddrAUS.img_hi<=ab3_addr self) in floor. change (ab3_addr self+ab3_size self<=ATOP) in bound.
        assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity). pose proof (@ATOP_hi rc);unfold ATOP_MAX in *;lia. }
      pose proof (Report.run resv D T L R (ms_mem at_call) st (F.state d sy er) lb lib fk lo B p fg cap base total remain parent sp gp tp temp f fc er at_call
         deep ticks before strong represented mode place err eq_refl route ltac:(replace (bv_unsigned sp-240-128) with (bv_unsigned sp-368) by ring;exact inner)) as finished.
      unfold AU.D6A.ImplA.implMDA in finished. eapply SysStepF.implF_epost_evtF;[exact finished|].
      intros [[h dx] sx] Rx last outcome. apply evtF_done;exists r,sy,er. split;[exact trace|].
      rewrite reports. split;[reflexivity|]. exists at_call. exact (conj loaded outcome).
  - eapply GzipReadFileLiftAU.lift with (value:=(0,got,Ready.flagged g r er))(sy:=sy)(err:=er);[exact (M.ordinary d g cap r got sy er trace reports)|].
    eapply evtF_mono;[exact reads|]. intros last loaded. exists r,sy,er. split;[exact trace|].
    rewrite reports. do 5 (split;[reflexivity|]);exact loaded.
Qed.

Section Direct.
Context (D T : Z) (L : AU.AsanW.ABase.alayout) (R : footprint)
  (m : word -> option byte) (st : ModelA.PStateA) (d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj)
  (lb lib : list (AsanCtrl.aptr * Z * Z)) (fk : list AU.AsanW.ABase.ablock) (lo B p : Z) (g : gzst)
  (offset : Z) (old : list byte) (total remain : Z)
  (parent sp link gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 : word)
  (f : bvmap 5 word) (fc : bv 32).
Local Notation provider := (native_load D T L R m st d lb lib fk lo B p g offset old total remain
    parent sp link gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 f fc).
Local Notation cap := (count old).
Local Notation modifications := (GzipBulkFileLoadFileAU.writes (bv_unsigned sp) tp p (io+offset) cap).

Definition prepared : Prop.
Proof.
  let ty := type of provider in let body := eval hnf in ty in Binders.read_pre body.
Defined.
Definition finished (r : @Shadow.response GzipBytes.Spec.result) : Prop.
Proof.
  let ty := type of provider in let body := eval hnf in ty in GzipShadow.read_post body r.
Defined.
Definition initial : machine_state.
Proof.
  let ty := type of provider in let body := eval hnf in ty in GzipShadow.read_start body.
Defined.

Definition binding : GzipBytes.Spec.layout.
Proof.
  refine (ReadPoint.image img AU.AsanW.AProto.fstepS resv d R st initial m p g
    (fun a => GzipReadRetryInputAU.scratch a /\ outside modifications a) (fun _ => False)
    prepared finished _ _ _).
  - intros [[[[[[code got] h] dx] sx] Rx] ms] H.
    hnf in H. cbn [fst snd] in H. destruct H as (r & sy & er & _ & H).
    apply Preserve.preserve. intros a Range [Scratch Untouched] _.
    assert (Out : outside modifications (bv_unsigned (Mem.wa a))).
    { rewrite Mem.wa_unsigned by exact Range.
      exact Untouched. }
    destruct (Stop.reported r er got).
    + destruct H as [_ [at_call [Loaded [_ Retained]]]].
      rewrite (proj1 (Retained a Scratch)).
      destruct Loaded as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keep & _).
      exact (Keep _ Out).
    + destruct H as [_ [_ [_ [_ [_ Loaded]]]]].
      destruct Loaded as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Keep & _).
      exact (Keep _ Out).
  - unfold prepared, GzWriteSAU.gz_ahandleAU, GzStateAU.gz_handle_invA.
    Fields.extract GzStateAU.gzrepA.
  - intros [[[[[[code got] h] dx] sx] Rx] ms] H.
    hnf in H. cbn [fst snd] in H. destruct H as (r & sy & er & _ & H).
    destruct (Stop.reported r er got).
    + destruct H as [_ [at_call [_ [Outcome _]]]].
      destruct Outcome as (? & ? & ? & _ & _ & _ & _ & _ & Physical & _).
      Fields.returned GzLeafStateAU.gzrepA Physical.
    + destruct H as [_ [-> [_ [_ [_ Loaded]]]]].
      destruct Loaded as (_ & _ & _ & Held & _).
      pose proof (proj1 (proj1 Held)) as Physical.
      Fields.returned GzStateAU.gzrepA Physical.
Defined.

Theorem certified : GzipLoad.Spec.contract (GzipLoad.Spec.Direct cap) binding.
Proof.
  apply Ports.lift. intros [] Valid.
  pose proof provider as Run. hnf in Run. Premises.apply_premises Run Valid.
Qed.
Theorem call : ltac:(let ty := type of provider in exact ty).
Proof.
  hnf. ReadPoint.invoke certified.
Qed.
End Direct.
End Service.
