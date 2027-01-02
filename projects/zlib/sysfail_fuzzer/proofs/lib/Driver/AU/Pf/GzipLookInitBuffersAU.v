(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateCarDef InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInitStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzLookWalkPfAU
  LookBufferFlowAU GzipLookInitLiftAU GzipLookInitPreparedAU GzipLookInitReturnedAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Flow:=LookBufferFlowAU.
Module Walk:=GzLookWalkPfAU. Module Lift:=GzipLookInitLiftAU. Module Zc:=UncompressInitStmtA.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation heap:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Definition frame_size:Z:=112.
Definition link:=wz (AddrAUS.f_gz_look+676).

Lemma push {rc:runConstT} resv D L R m st d lb lib fk ra sp tp fc lo B :
  let q:=bv_unsigned sp-frame_size in frame_size<D ->
  F.pre resv D 2 L R m st d lb lib fk ra sp tp fc lo B ->
  F.pre resv (D-frame_size) 1 L R m st d lb lib fk link (wz q) tp fc lo B.
Proof.
  intros q depth pre0. pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
      (fun l=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D 2 (D-frame_size) 1 L R m m st d lb lib fk ra link sp tp fc q lo B).
  - exact pre0.
  - lia.
  - unfold q;lia.
  - unfold q,frame_size;lia.
  - unfold q;lia.
  - unfold q;replace (bv_unsigned sp-(bv_unsigned sp-frame_size)) with frame_size by ring;reflexivity.
  - lia.
  - reflexivity.
  - split;[apply wmono_refl|reflexivity].
  - exact valid.
  - exact (proj1 (stk_split image m lo q (bv_unsigned sp) stack ltac:(unfold q,frame_size in *;lia))).
Qed.

Theorem call {rc:runConstT} resv D L R m st d lb lib fk ra sp gp tp fr fc lo B pid p n g i o kept saved m2 at_init :
  let top:=bv_unsigned sp in let q:=top-frame_size in
  frame_size+Zc.IIZ_LO_A<=D -> F.pre resv D 2 L R m st d lb lib fk ra sp tp fc lo B ->
  SysState.sys_wf (DslZlibS.zt_sys (d_t d)) -> In (pid,p,n) lib -> 248<=n ->
  Walk.glk_st_preAU p m R top lo saved -> Flow.destination true p g i o sp gp tp kept fr fc m2 at_init m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
    (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (fun hk=>Lift.model ZHooksS.zgS (ZHooksS.gh_z hk)) d) st
    (fun r st2 R2 last=>let '(os,zr):=fst r in let done:=snd r in
      exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr2 fc2 mx nb fresh,
        last=Walk.glk_msAU (AddrAUS.f_gz_look+676) p (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5))
          link gp tp t0 t1 t2 (wz (ZIface.zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr2 fc2 mx top /\
        F.post (D-frame_size) (wz q) tp L R lb lib fk (fun x=>p+148<=x<p+248) lo m st2 done mx (fresh++lib) fc2 B R2 /\
        d_blocks done=nb++d_blocks d /\ lbl_relA nb fresh /\
        (forall b, In b (map fst nb) -> d_alloc_n d<=Z.of_N b<d_alloc_n done) /\
        (forall b v,ZHooksD.blk_lookup b (d_blocks d)=Some v -> ZHooksD.blk_lookup b (d_blocks done)=Some v) /\
        d_alloc_n d<=d_alloc_n done<=d_alloc_n d+1 /\ d_sched32 done=d_sched32 d /\ d_cfg done=d_cfg d /\
        wr_at image mx (p+136) 112 /\ -2^31<=ZIface.zr_rc zr<2^31 /\
        match os with
        | Some ist => fp_le R R2 /\ ZIface.zr_rc zr=ZIface.Z_OK /\ Permutation (map fst nb) (LibRepA.inf_blksA ist) /\
           GzRepsCAU.gz_infrepCA mx (bmapA (d_blocks done) (fresh++lib)) (p+136) (ZIface.zr_strm zr) ist /\
           InflateState.is_head ist=0 /\ InflateCarDef.CAR ist
        | None => ZIface.zr_rc zr<>ZIface.Z_OK /\ nb=[] /\ fresh=[] end) at_init.
Proof.
  intros top q depth pre0 wf live extent (block & _ & _ & fp)
    (t0 & t1 & t2 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & -> & _ & _ & _ & _ & avail & input & za & zf & opq).
  assert (init_depth:0<Zc.IIZ_LO_A) by (apply Z.ltb_lt;reflexivity).
  pose proof (push resv D L R m st d lb lib fk ra sp tp fc lo B ltac:(lia) pre0) as child.
  pose proof pre0 as [(hp & _) _].
  assert (member:In (GzCallAU.to_ablockS (pid,p,n)) (GzCallAU.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as above;change (AddrAUS.img_hi<=p) in above.
  pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member))) as below;change (p+n<=ATOP) in below.
  assert (band:amem_rng (p+136) 112) by (destruct block as (_ & _ & range);unfold amem_rng in range |- *;lia).
  destruct (GzipLookInitPreparedAU.call resv (D-frame_size) 1 L R m st d lb lib fk link (wz q) gp tp fc lo B p pid n (fun _=>None)
      t0 t1 t2 (wz p) (wz (p+136)) a4 a5 a6 a7 (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) (wz SHB) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) t3 t4 t5 t6 fr
      ltac:(lia) ltac:(lia) child wf live extent block fp input avail za zf opq) as (j2 & native).
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono);[exact native|].
  intros [[os zr] done] st2 R2 last (raw & -> & result).
  pose proof (GzipLookInitReturnedAU.project resv (D-frame_size) 1 L R d st lb lib fk (fun _=>None) lo B (p+136) link (wz q) gp tp (wz p) (wz (p+136))
      (wz (p+40)) (wz (p+48)) (wz (p+56)) (wz (p+44)) (wz SHB) kept (wz (shadow_of p+5)) (wz (shadow_of p+6)) (wz (shadow_of p+7)) (wz (shadow_of p+5)) fc m j2 os zr raw st2 R2 last
      ltac:(lia) child ltac:(lia) ltac:(lia) band result) as returned.
  destruct returned as (v0 & v1 & v2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & v3 & v4 & v5 & v6 & fr2 & fc2 & mx & nb & fresh & machine & post & final).
  do 19 eexists;split.
  - rewrite machine. replace (ret_pc link) with link by (apply bv_eq;reflexivity);reflexivity.
  - split;[replace (p+148) with (p+136+12) by ring;replace (p+248) with (p+136+112) by ring;exact post|exact final].
Qed.
