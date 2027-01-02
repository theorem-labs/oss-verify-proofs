(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompLoopAU GzipDecompEntryAU GzipDecompOutTailAU GzipGetcReadTraceAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipDecompLoopAU. Module Chain:=Loop.Chain. Module Run:=GzipDecompOutTailAU.
Module C:=Loop.C. Module Iter:=Loop.Iter. Module Base:=Loop.Base. Module W:=GzReadSAUW2.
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
Local Notation tgt:=GzReadM.GzToOut.
Local Notation model f g:=(fun hk=>GzReadFuel.rd_decomp StrError.strerror_m f hk g tgt (2*gz_size g)).
Definition numeric g0 (result:Z*list Z*gzst) :=
  Forall (fun c=>0<=c<256) (snd (fst result)) /\ gz_pos (snd result)=gz_pos g0 /\ gz_skip (snd result)=gz_skip g0.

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
 (fr:bvmap 5 word) (fc0:bv 32) (lo B p:Z) (g0:gzst).
Local Notation top:=(bv_unsigned sp). Local Notation depth:=(D-160). Local Notation q:=(top-160).
Local Notation initial:=(MS (mkR ra sp gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
      t3 t4 t5 t6) fr (wz AddrAUS.f_gz_decomp) fc0 None m0 (seg_rom img)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation window:=(fun a=>GzStateBlkA.gzfpA (tab d0 lib0) p g0 a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a).
Definition result (r:Z*list Z*gzst) dx sx Rx ms : Prop :=
  exists b0 b1 b2 y1 y2 y3 y4 y5 y6 y7 b3 b4 b5 b6 fx fc final lib,
    ms=MS (mkR ra sp gp tp b0 b1 b2 v0 v1 (wz (fst (fst r))) y1 y2 y3 y4 y5 y6 y7 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 b3 b4 b5 b6)
      fx (ret_pc ra) fc None final (seg_rom img) /\
    post D sp tp L R lb lib0 fk window lo m0 sx dx final lib fc B Rx /\
    GzCallAU.gz_bkeepA d0 dx lib0 window /\ GzCallAU.gz_lkeepA d0 dx lib0 lib /\
    Chain.Blocks.fresh_blocks d0 dx /\ DState.d_alloc_n d0<=DState.d_alloc_n dx /\
    DState.d_sched32 dx=DState.d_sched32 d0 /\ DState.d_cfg dx=DState.d_cfg d0 /\
    GzStateBlkA.gz_in_heapA (tab dx lib) (snd r) lib /\
    W.blk_mkeepA g0 (snd r) (tab d0 lib0) (tab dx lib) /\
    hand final dx lib p (snd r) /\ GzReadRun.gz_msgok (snd r) /\
    (fst (fst r)= -1 \/ fst (fst r)=0) /\ gz_pos (snd r)=gz_pos g0 /\ gz_skip (snd r)=gz_skip g0 /\ gz_mode (snd r)=GZ_READ.

Theorem native_call f bo oo obj :
  Iter.Native.INFZ_STACK_A<=depth -> 208+GzStackDepthsSA.GZERROR_STACK_SA<=depth ->
  In [Base.AMALLOC_PC] (Base.al_U L) -> In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) -> Iter.Pending.Occupancy.sm_free L fk 0 ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> bv_unsigned a0=p ->
  pre resv D GzReadPW2.GZDECOMP_TICKS_W L R m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B -> pin m0 tp ->
  rep m0 (tab d0 lib0) p g0 -> GzStateBlkA.gz_in_heapA (tab d0 lib0) g0 (lb++lib0) ->
  GzReadM.gz_rinv g0 -> GzReadRun.gz_msgok g0 -> GzReadRun.gz_rdW g0 -> gz_how g0=GZIP ->
  GzBoundS.gz_lowU g0 -> GzBoundS.gz_sum g0<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g0 d0 ->
  gz_out g0=Some (bo,oo) -> tab d0 lib0 bo=Some obj ->
  rw_cells img m0 (p+160) [C8 (wz (ab3_addr obj))] -> rw_cells img m0 (p+168) [C4 (wz (2*gz_size g0))] ->
  impl R (lift (model f g0) d0) st0 (fun '(r,dx) sx Rx ms=>result r dx sx Rx ms /\ W.rd_f2sA (snd r) dx) initial.
Proof.
  intros idepth rdepth singleton row free fuel arg entry pin0 phys owned [rh hv] msg rdw gzip low sum
     (file & wf & errno) out mapped cursor remaining.
  set (cap:=2*gz_size g0). set (dest:=ab3_addr obj).
  pose proof (GzReadRunPf.size_pos_gzip g0 rh gzip) as positive.
  pose proof (GzReadFuelSPf.size_bound g0 rh) as maximum. unfold GzReadM.GZ_RD_BUF_MAX in maximum.
  assert (range:0<cap<2^21) by (unfold cap;lia).
  assert (inner:0<depth) by (assert (0<Iter.Native.INFZ_STACK_A) by (vm_compute;congruence);lia).
  pose proof (Loop.Err.restrict_to_lib d0 lib0 g0 lb owned) as live.
  pose proof entry as [(heap & _ & _ & _ & spbound & _ & _ & _ & floor & _) (thread & _ & _ & _ & high & _ & _ & tick0 & tick4 & _)].
  change (DState.d_alloc_n d0+4<2^31) in tick4. change (ATOP+4096<=lo) in floor.
  destruct (GzipLookReturnedAU.fields L R m0 _ _ lb lib0 fk p g0 heap phys rh) as (_ & _ & ptop & _).
  pose proof phys as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & hit & addr & extent) & _).
  assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib0 fk))
     by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
  pose proof (C.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed) as above.
  change (AddrAUS.img_hi<=ab3_addr self) in above.
  assert (imgpos:0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity).
  change (ab3_addr self=p) in addr.
  assert (p_range:0<p<2^64) by (pose proof (@ATOP_hi rc);lia).
  pose proof (GzipDecompLoopModel.entry f g0 d0 cap rh msg rdw gzip wf file range fuel tick0 tick4) as ready.
  destruct (GzDcL4.decomp_post_run tgt cap g0 (GzipDecompLoopModel.plain d0) f rh msg rdw gzip wf file errno ltac:(lia))
    as (ar & tk & sy & er & log & replay & f2 & wf1 & er1).
  pose proof (GzDcL4.decomp_out_xf g0 (GzipDecompLoopModel.plain d0) f ar _ rh msg rdw gzip wf replay)
     as (byte_ar & (pos_ar & skip_ar) & _).
  change ((model f g0) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d0)=Prog.MRet
      (ar,ZHooksS.mkGS tk (DState.d_sched32 d0) (DState.d_cfg d0) sy er log)) in replay.
  assert (conditional:impl R (lift (model f g0) d0) st0 (fun '(r,dx) sx Rx ms=>numeric g0 r -> result r dx sx Rx ms) initial).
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
      { rewrite thread in pin0 |- *. exact (GzipRuntimePinAU.across_stack C.gzc_RATPA loc
          ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m0 m1 lo top pin0 ltac:(lia) pushed). }
      assert (ceiling:top<=Base.al_top L) by (pose proof entry as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & top_limit & _)];lia).
      set (exitQ:=fun '(r,dx) sx Rx ms=>numeric g0 r -> result r dx sx Rx ms).
      pose proof (Chain.start depth L lb fk lo B p (wz q) tp R m1 d0 lib0 g0 (wz 0) resv GzReadPW2.GZDECOMP_TICKS_W st0 fc0 parent) as first.
      assert (empty_out:rw_cells img m1 dest [CB 0 []]).
      { assert (listed_out:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib0 fk))
          by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact mapped).
        destruct (C.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed_out) as (lower & extent0 & upper).
        change (0<=ab3_addr obj) in lower. change (0<=ab3_size obj) in extent0. change (ab3_addr obj+ab3_size obj<=ATOP) in upper.
        pose proof (@ATOP_hi rc);unfold dest.
        split;[split;[cbn;tauto|apply bytes_at_nil;lia]|].
        unfold wr_at;split;[lia|]. split;[cbn;lia|intros j band;cbn in band;lia]. }
      assert (start:Loop.resources depth L lb fk top lo B p dest cap tp R m1 d0 lib0 g0 bo oo fill ra
        v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 R m1 st0 d0 lib0 fc0 g0 []).
      { split;[exact first|]. split;[exact phys1|]. split;[exact live|]. split;[exact hv|].
        split;[rewrite gzip;discriminate|]. split;[exact out|]. split;[reflexivity|].
        split;[exact saved1|]. split;[exact fp|]. split;[exact empty_out|]. split.
        - change (rw_cells img m1 (p+160) [C8 (wz (dest+0))]);now rewrite Z.add_0_r.
        - change (rw_cells img m1 (p+168) [C4 (wz (cap-0))]);now rewrite Z.sub_0_r. }
      assert (end_loop:Loop.finish resv depth L lb fk top lo B p dest cap tp gp R m1 d0 lib0 g0 bo oo fill ra
          v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 exitQ).
      { intros Rx mx sx dx lib fc h acc v last arm b0 b1 b2 y0 y1 y2 y3 y4 y5 y6 y7 b3 b4 b5 b6 fx
          (trace & physical & h_live & have & how & output & size & save & cover & data & ptr & space)
          ((rhinv & msg1) & _ & rdw1) len signed.
        pose proof (Chain.effects depth L lb fk lo B p (wz q) tp R m1 d0 lib0 g0 Rx mx sx dx lib fc h trace) as accumulated.
        pose proof (Chain.mapped depth L lb fk lo B p (wz q) tp R m1 d0 lib0 g0 (wz 0) resv
          GzReadPW2.GZDECOMP_TICKS_W st0 fc0 parent Rx mx sx dx lib fc h trace live h_live) as maps.
        assert (maps_out:tab dx lib bo=Some obj) by
          (rewrite (maps bo (Loop.Again.output_block _ _ _ out) (Loop.Again.output_block _ _ _ output));exact mapped).
        eapply (Run.run resv D GzReadPW2.GZDECOMP_TICKS_W L R m0 st0 d0 lb lib0 fk ra sp gp tp fc0 lo B p g0
          v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 fill m1 v cap dest acc h mx sx dx lib fc Rx bo oo obj last arm
          b0 b1 b2 y0 y1 y2 y3 y4 y5 y6 y7 b3 b4 b5 b6 fx exitQ);first [assumption|exact (conj rhinv have)|reflexivity|lia|idtac].
        intros final n1 n2 n3 after final_owned rebuild (num & eqpos & eqskip).
        pose proof trace as [(_ & block_keep & keep & _ & _ & monotone) (fresh & sched & config & _)].
        cbn [fst snd] in num,eqpos,eqskip.
        assert (positions:gz_pos h=gz_pos g0 /\ gz_skip h=gz_skip g0).
        { unfold GzDcY.gout in eqpos,eqskip;rewrite output in eqpos,eqskip.
          destruct (v=?1);exact (conj eqpos eqskip). }
        destruct positions as [same_pos same_skip]. destruct low as [skip_nonneg floorpos].
        change (0<=gz_pos g0+gz_have g0) in floorpos.
        change (gz_pos g0+gz_skip g0+gz_have g0<=2^62+2^21) in sum.
        assert (nonnegative:0<=gz_pos h+Z.of_nat (length acc)) by lia.
        assert (fits:gz_pos h+gz_skip h+Z.of_nat (length acc)<=GZ_OFF_MAX) by (unfold GZ_OFF_MAX;lia).
        destruct (rebuild num nonnegative fits) as (repr & rh1 & wq & ui & copy & message & wb).
        exists b0,b1,b2,n1,n2,n3,y4,y5,y6,y7,b3,b4,b5,b6,fx,fc,final,lib.
        split;[reflexivity|]. split;[exact after|]. split;[exact block_keep|]. split;[exact keep|].
        split;[exact fresh|]. split;[exact monotone|]. split;[exact sched|]. split;[exact config|].
        split;[exact final_owned|]. split.
        - intros id was now_. cbn [snd] in now_;rewrite GzDcK.blks_gout in now_;exact (maps id was now_).
        - split;[|split;[exact message|];split;[cbn [fst];unfold Run.Tail.Exit.xresA;destruct (v=?1),(v=?0);auto|exact (conj eqpos (conj eqskip (proj1 rh1)))]].
          split;[|exact final_owned]. split;[exact repr|]. split.
          + intros _;exact (conj rh1 (conj wq (conj ui (conj wb copy)))).
          + intros wr;pose proof (proj1 rh1) as rd. change (gz_mode (GzDcY.gout v acc h)=GZ_READ) in rd.
            change (gz_mode (GzDcY.gout v acc h)=GZ_WRITE) in wr. unfold GZ_READ,GZ_WRITE in rd,wr;lia. }
      eapply (Loop.run resv depth GzReadPW2.GZDECOMP_TICKS_W L lb fk top lo B p dest cap tp gp (wz 0) R m1 st0 d0 lib0 g0 fc0
         bo oo obj fill ra v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 parent inner hand1 pin1 out mapped eq_refl geo ceiling p_range
         ltac:(lia) exitQ end_loop ltac:(lia) idepth rdepth singleton row free (DState.d_alloc_n d0+2) f g0 d0 cap 0 [] ready
         eq_refl R m1 st0 lib0 fc0 v3 ra t0 t1 t2 arg_out0 arg_out1 arg_out2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr start). }
  pose proof (GzipGetcReadTraceAU.observe R (lift (model f g0)) d0 st0 initial _ _
    (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (model f g0) d0 ar _ replay) conditional) as actual.
  unfold impl in actual |- *. eapply SysStepF.implF_epost_evtF;[exact actual|].
  intros [[r dx] sx] Rx ms [output (same & _ & _ & _ & sys & err)]. cbn [fst snd] in same,sys,err. subst r.
  apply evtF_done. split;[exact (output (conj byte_ar (conj pos_ar skip_ar)))|]. unfold W.rd_f2sA,W.rd_f2A.
  change (DslZlibS.zt_sys (DState.d_t dx)=sy) in sys. change (DslZlibS.zt_errno (DState.d_t dx)=er) in err.
  rewrite sys,err. exact (conj f2 (conj wf1 er1)).
Qed.

Section Target.
Variable f : nat.
Variable bo : N.
Variable oo : list Z.
Variable obj : block.

Definition prepared : Prop.
Proof. ReadPoint.pre (native_call f bo oo obj). Defined.
Definition finished (r : @Shadow.response GzipBytes.Spec.result) : Prop.
Proof. ReadPoint.post (native_call f bo oo obj) r. Defined.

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
    unfold GzWriteSAU.gz_ahandleAU, GzStateAU.gz_handle_invA in *.
    Fields.recover GzStateAU.gzrepA.
Defined.

Theorem certified : GzipDecompress.Spec.contract (GzipDecompress.Spec.Buffered) f binding.
Proof. ReadPoint.prove (native_call f bo oo obj). Qed.
Theorem call : ltac:(let ty := type of (native_call f bo oo obj) in exact ty).
Proof. ReadPoint.invoke certified. Qed.
End Target.
End Public.
