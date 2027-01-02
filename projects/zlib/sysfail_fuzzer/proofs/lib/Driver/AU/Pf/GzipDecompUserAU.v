(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU SAU_A44_write_buf.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Step Frame MState Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadRun GzReadRunPf GzStateBlkA
  GzipDecompLoopModel GzBoundS GzReadFuel GzReadFuelSPf StrError SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzDcL GzDcL4 GzDcV GzDcY GzDcK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU
  GzReadSAUW2 GzDpostMonoAU GzEntryKitAU LocPin0InstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompUserLoopAU GzipDecompEntryAU GzipDecompUserTailAU GzipGetcReadTraceAU.
Import ListNotations. Local Open Scope Z_scope.
Module Run:=GzipDecompUserTailAU.
Module Iter:=GzipDecompUserIterationAU. Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation pre:=GzipGetcCallerAU.pre. Local Notation post:=GzipGetcIdleAU.native_post.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation loc:=AciLocaleSAU.LOCP_SAU.
Local Notation pin:=(GzipRuntimePinAU.pin img loc).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation tgt:=GzReadM.GzToUser.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipDecompress Require Spec Cursor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBytes Require ReadPoint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzReadSAU.

Section Public.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (R:footprint) (d0:DS) (st0:ModelA.PStateA)
 (lb lib0:list block) (fk:list Base.ablock) (m0:word->option byte)
 (ra sp gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 t3 t4 t5 t6:word)
 (fr:bvmap 5 word) (fc0:bv 32) (lo B p dest cap:Z) (g0:gzst).
Local Notation model f g:=(fun hk=>GzReadFuel.rd_decomp StrError.strerror_m f hk g tgt cap).
Local Notation top:=(bv_unsigned sp). Local Notation depth:=(D-160). Local Notation q:=(top-160).
Local Notation initial:=(MS (mkR ra sp gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      t3 t4 t5 t6) fr (wz AddrAUS.f_gz_decomp) fc0 None m0 (seg_rom img)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation window:=(fun a=>GzStateBlkA.gzfpA (tab d0 lib0) p g0 a \/ GzReadP.in_buf dest cap a).
Definition result (r:Z*list Z*gzst) dx sx Rx ms : Prop :=
  exists b0 b1 b2 y1 y2 y3 y4 y5 y6 y7 b3 b4 b5 b6 fx fc final lib,
    ms=MS (mkR ra sp gp tp b0 b1 b2 v0 v1 (wz (fst (fst r))) y1 y2 y3 y4 y5 y6 y7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 b3 b4 b5 b6)
      fx (ret_pc ra) fc None final (seg_rom img) /\
    post D sp tp L R lb lib0 fk window lo m0 sx dx final lib fc B Rx /\
    GzCallAU.gz_bkeepA d0 dx lib0 window /\ GzCallAU.gz_lkeepA d0 dx lib0 lib /\
    GzipGetsNativeFetchAU.fresh_blocks d0 dx /\ DState.d_alloc_n d0<=DState.d_alloc_n dx /\
    DState.d_sched32 dx=DState.d_sched32 d0 /\ DState.d_cfg dx=DState.d_cfg d0 /\
    GzStateBlkA.gz_in_heapA (tab dx lib) (snd r) lib /\
    GzReadSAUW2.blk_mkeepA g0 (snd r) (tab d0 lib0) (tab dx lib) /\
    Run.returned final (tab dx lib) p dest cap (snd (fst r)) (snd r) /\ (fst (fst r)= -1 \/ fst (fst r)=0).

Theorem native_call f :
  Iter.Native.INFZ_STACK_A<=depth -> 208+GzStackDepthsSA.GZERROR_STACK_SA<=depth ->
  In [Base.AMALLOC_PC] (Base.al_U L) -> In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) -> Iter.Pending.Occupancy.sm_free L fk 0 ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> bv_unsigned a0=p ->
  pre resv D GzReadPW2.GZDECOMP_TICKS_W L R m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B -> pin m0 tp ->
  rep m0 (tab d0 lib0) p g0 -> GzStateBlkA.gz_in_heapA (tab d0 lib0) g0 (lb++lib0) ->
  GzReadM.gz_rinv g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_rdW g0 -> gz_how g0=GZIP ->
  GzReadSAUW2.rd_f2sA g0 d0 ->
  GzipDecompStaticOutputAU.inside dest cap -> 0<cap<=GzReadM.GZ_RD_LEN_MAX ->
  rw_cells img m0 (p+160) [C8 (wz dest)] -> rw_cells img m0 (p+168) [C4 (wz cap)] ->
  impl R (lift (model f g0) d0) st0 (fun '(r,dx) sx Rx ms=>result r dx sx Rx ms /\ GzReadSAUW2.rd_f2sA (snd r) dx) initial.
Proof.
  intros idepth rdepth singleton row free fuel arg entry pin0 phys owned [rh hv] msg rdw gzip
     (file & wf & errno) fixed request cursor remaining.

  pose proof (GzReadRunPf.size_pos_gzip g0 rh gzip) as positive.
  pose proof (GzReadFuelSPf.size_bound g0 rh) as maximum. unfold GzReadM.GZ_RD_BUF_MAX in maximum.
  assert (range:0<cap<2^21) by (change (0<cap<=32768) in request;lia).
  pose proof rh as (_ & _ & [(_zero & _)|(_ & bi & ii & bo & oo & input & _ & out & _)] & _);[lia|].
  assert (inner:0<depth) by (assert (0<Iter.Native.INFZ_STACK_A) by (vm_compute;congruence);lia).
  pose proof (GzipDecompDiagnosticCallAU.restrict_to_lib d0 lib0 g0 lb owned) as live.
  pose proof entry as [(heap & _ & _ & _ & spbound & _ & _ & _ & floor & _) (thread & _ & _ & _ & high & _ & _ & tick0 & tick4 & _)].
  change (DState.d_alloc_n d0+4<2^31) in tick4. change (ATOP+4096<=lo) in floor.
  destruct (GzipLookReturnedAU.fields L R m0 _ _ lb lib0 fk p g0 heap phys rh) as (_ & _ & ptop & _).
  pose proof phys as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & hit & addr & extent) & _).
  assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib0 fk))
     by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
  pose proof (GzCallInstSAU.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed) as above.
  change (AddrAUS.img_hi<=ab3_addr self) in above.
  assert (imgpos:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  change (ab3_addr self=p) in addr.
  assert (p_range:0<p<2^64) by (pose proof (@ATOP_hi rc);lia).
  pose proof (GzipDecompLoopModel.entry f g0 d0 cap rh msg rdw gzip wf file range fuel tick0 tick4) as ready.
  destruct (GzDcL4.decomp_post_run tgt cap g0 (GzipDecompLoopModel.plain d0) f rh msg rdw gzip wf file errno ltac:(lia))
    as (ar & tk & sy & er & log & replay & f2 & wf1 & er1).
  change ((model f g0) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d0)=Prog.MRet
      (ar,ZHooksS.mkGS tk (DState.d_sched32 d0) (DState.d_cfg d0) sy er log)) in replay.
  assert (conditional:impl R (lift (model f g0) d0) st0 (fun '(r,dx) sx Rx ms=>result r dx sx Rx ms) initial).
  { unfold impl. eapply ITreeAU2.implF_evtF.
    - eapply (GzipDecompEntryAU.enter resv D GzReadPW2.GZDECOMP_TICKS_W L R m0 st0 d0 lb lib0 fk ra sp gp tp t0 t1 t2
       v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 t3 t4 t5 t6 fr fc0 lo B p g0 dest cap);
       try assumption;unfold GzipDecompEntryAU.width;lia.
    - intros ms (arg_out0 & arg_out1 & arg_out2 & fill & m1 & -> & saved1 & phys1 & cur1 & left1 & geo & fp & push & mono & _ & inner_pre).
      pose proof (inner_pre (wz 0) GzReadPW2.GZDECOMP_TICKS_W eq_refl (Z.le_refl _)) as parent.
      assert (hand1:hand m1 d0 lib0 p g0).
      { split;[|exact live]. split;[exact phys1|]. split.
        - intros _. destruct rdw as (wb & wq & ui). split;[exact rh|]. split;[exact wq|]. split;[exact ui|]. split;[exact wb|].
          rewrite gzip;discriminate.
        - intros write. pose proof (proj1 rh) as read;change (gz_mode g0=GZ_READ) in read;unfold GZ_READ,GZ_WRITE in *;lia. }
      pose proof (GzEntryKitAU.gz_chg_of_munchA m0 m1 lo top 160 ltac:(pose proof (proj1 geo) as bottom;change (lo+160<=top) in bottom;lia) ltac:(lia) push mono) as pushed.
      assert (pin1:pin m1 tp).
      { rewrite thread in pin0 |- *. exact (GzipRuntimePinAU.across_stack GzCallInstSAU.gzc_RATPA loc
          ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m0 m1 lo top pin0 ltac:(lia) pushed). }
      assert (ceiling:top<=Base.al_top L) by (pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & top_limit & _)];lia).
      set (exitQ:=fun '(r,dx) sx Rx ms=>result r dx sx Rx ms).
      pose proof (GzipDecompUserLoopStateAU.start depth L lb fk lo B p dest cap (wz q) tp R m1 d0 lib0 g0 (wz 0) resv GzReadPW2.GZDECOMP_TICKS_W st0 fc0 parent) as first.
      assert (empty_out:rw_cells img m1 dest [CB 0 []]).
      { pose proof fixed as [beg end_].
        pose proof SAU_A44_write_buf.write_scio_range44 as (positive_io & width & _).
        split;[split;[cbn;tauto|apply bytes_at_nil;lia]|].
        unfold wr_at;split;[lia|]. split;[cbn;lia|intros j band;cbn in band;lia]. }
      assert (start:GzipDecompUserLoopAU.resources depth L lb fk top lo B p dest cap tp R m1 d0 lib0 g0 bo oo fill ra
        v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 R m1 st0 d0 lib0 fc0 g0 []).
      { split;[exact first|]. split;[exact phys1|]. split;[exact live|]. split;[exact hv|].
        split;[rewrite gzip;discriminate|]. split;[exact out|]. split;[exact positive|].
        split;[exact saved1|]. split;[exact fp|]. split;[exact empty_out|]. split.
        - change (rw_cells img m1 (p+160) [C8 (wz (dest+0))]);now rewrite Z.add_0_r.
        - change (rw_cells img m1 (p+168) [C4 (wz (cap-0))]);now rewrite Z.sub_0_r. }
      assert (end_loop:GzipDecompUserLoopAU.finish resv depth L lb fk top lo B p dest cap tp gp R m1 d0 lib0 g0 bo oo fill ra
          v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 exitQ).
      { intros Rx mx sx dx lib fc h acc v last arm b0 b1 b2 y0 y1 y2 y3 y4 y5 y6 y7 b3 b4 b5 b6 fx
          (trace & physical & h_live & have & how & output & size & save & cover & data & ptr & space)
          ((rhinv & msg1) & _ & rdw1) len signed.
        pose proof (GzipDecompUserLoopStateAU.effects depth L lb fk lo B p dest cap (wz q) tp R m1 d0 lib0 g0 Rx mx sx dx lib fc h trace) as accumulated.
        pose proof (GzipDecompUserLoopStateAU.mapped depth L lb fk lo B p dest cap (wz q) tp R m1 d0 lib0 g0 (wz 0) resv
          GzReadPW2.GZDECOMP_TICKS_W st0 fc0 parent Rx mx sx dx lib fc h trace live h_live) as maps.
        eapply (Run.run resv D GzReadPW2.GZDECOMP_TICKS_W L R m0 st0 d0 lb lib0 fk ra sp gp tp fc0 lo B p g0
          v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 fill m1 v cap dest acc h mx sx dx lib fc Rx last arm
          b0 b1 b2 y0 y1 y2 y3 y4 y5 y6 y7 b3 b4 b5 b6 fx exitQ);first [assumption|exact (conj rhinv have)|reflexivity|lia|idtac].
        intros final n1 n2 n3 after final_owned restored.
        pose proof trace as [(_ & block_keep & keep & _ & _ & monotone) (fresh & sched & config & _)].
        exists b0,b1,b2,n1,n2,n3,y4,y5,y6,y7,b3,b4,b5,b6,fx,fc,final,lib.
        split;[reflexivity|]. split;[exact after|]. split;[exact block_keep|]. split;[exact keep|].
        split;[exact fresh|]. split;[exact monotone|]. split;[exact sched|]. split;[exact config|].
        split;[exact final_owned|]. split.
        - intros id was now_. cbn [snd] in now_;rewrite GzDcK.blks_guser in now_;exact (maps id was now_).
        - split;[exact restored|]. cbn [fst];unfold Run.Tail.Exit.xresA;destruct (v=?1),(v=?0);auto. }
      eapply (GzipDecompUserLoopAU.run resv depth GzReadPW2.GZDECOMP_TICKS_W L lb fk top lo B p dest cap tp gp (wz 0) R m1 st0 d0 lib0 g0 fc0
         bo oo fill ra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 parent inner hand1 pin1 fixed geo ceiling p_range
         exitQ end_loop ltac:(lia) idepth rdepth singleton row free (DState.d_alloc_n d0+2) f g0 d0 cap 0 [] ready
         eq_refl R m1 st0 lib0 fc0 v3 ra t0 t1 t2 arg_out0 arg_out1 arg_out2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr start). }
  pose proof (GzipGetcReadTraceAU.observe R (lift (model f g0)) d0 st0 initial _ _
    (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (model f g0) d0 ar _ replay) conditional) as actual.
  unfold impl in actual |- *. eapply SysStepF.implF_epost_evtF;[exact actual|].
  intros [[r dx] sx] Rx ms [output (same & _ & _ & _ & sys & err)]. cbn [fst snd] in same,sys,err. subst r.
  apply evtF_done. split;[exact output|]. unfold GzReadSAUW2.rd_f2sA,GzReadSAUW2.rd_f2A.
  change (DslZlibS.zt_sys (DState.d_t dx)=sy) in sys. change (DslZlibS.zt_errno (DState.d_t dx)=er) in err.
  rewrite sys,err. exact (conj f2 (conj wf1 er1)).
Qed.

Section Target.
Variable f : nat.

Definition prepared : Prop.
Proof. ReadPoint.pre (native_call f). Defined.
Definition finished (r : @Shadow.response GzipBytes.Spec.result) : Prop.
Proof. ReadPoint.post (native_call f) r. Defined.

Definition binding : GzipBytes.Spec.layout.
Proof.
  refine (ReadPoint.image img AProto.fstepS resv d0 R st0 initial m0 p g0
    (GzCallInstSAU.gzc_aclientA AInstanceFSAU.AI_SA (GzCallAU.gz_blocksA lb lib0 fk) top)
    (fun a => window a \/ GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA
       GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA tp a)
    prepared finished _ _ _).
  - ReadPoint.expose result. ReadPoint.preserved GzipGetcIdleAU.native_post.
  - unfold prepared. Fields.extract GzLeafStateAU.gzrepA.
  - ReadPoint.expose result.
    unfold Run.returned in *. cbn beta iota zeta in *.
    Cursor.recover GzReadSAUW2.rep_hnWA GzReadSAU.repA GzStateAU.gzrepA.
Defined.

Theorem certified : GzipDecompress.Spec.contract (GzipDecompress.Spec.Caller cap) f binding.
Proof. ReadPoint.prove (native_call f). Qed.
Theorem call : ltac:(let ty := type of (native_call f) in exact ty).
Proof. ReadPoint.invoke certified. Qed.
End Target.
End Public.
