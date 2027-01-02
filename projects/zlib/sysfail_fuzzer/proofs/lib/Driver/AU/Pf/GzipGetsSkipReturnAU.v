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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipFetchCallerFrameAU
  GzRdOpsNrLeafPfAU GzipGetsMemchrWindowAU.
Module Saved := GzipFetchCallerFrameAU.
Local Notation pin := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsSkipTraceAU.
Module Trace := GzipGetsSkipTraceAU.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Base := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics State.
Module Fetch := GzipGetsNativeFetchAU.
Local Open Scope Z_scope.

Definition returned {rc:runConstT} resv D sp tp L R lb lib fk ra lo B p (n:Z) g d m cells old
    (at_return:Z->gzst->machine_state->Prop) (r:(Z*gzst)*_) sx Rx ms :=
  let '((code,h),dx):=r in let mf:=ms_mem ms in let fcx:=ms_fcsr ms in
  exists libx,
    post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mf libx fcx B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ hand mf dx libx p h /\
    GzReadM.gz_rhinv h /\ GzReadSAUW2.rd_f2sA h dx /\
    rw_cells image mf (bv_unsigned sp-144) cells /\ rw_cells image mf io [CB 32769 old] /\
    (forall T,d_alloc_n dx+T<2^31 -> pre resv D T L Rx mf sx dx lb libx fk ra sp tp fcx lo B /\ pin mf tp) /\
    at_return code h ms.

Lemma finish {rc:runConstT} resv D T child L R m st d lb lib fk ra sp tp fc lo B p g n slots old code h dx sx Rx ms libx (at_return:Z->gzst->machine_state->Prop) :
  0<child<=D-144 -> child mod 8=0 -> Z.of_nat (cells_size slots)=144 -> 0<=n<=32768 ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  rw_cells image m (bv_unsigned sp-144) slots -> rw_cells image m io [CB 32769 old] ->
  post child (Z_to_bv 64 (bv_unsigned sp-144)) tp L R lb lib fk (fun a=>fp d lib p g a \/ False)
       lo m sx dx (ms_mem ms) libx (ms_fcsr ms) B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> hand (ms_mem ms) dx libx p h ->
  GzReadM.gz_rhinv h -> GzReadSAUW2.rd_f2sA h dx -> d_sched32 dx=d_sched32 d -> d_cfg dx=d_cfg d ->
  d_alloc_n d<=d_alloc_n dx -> at_return code h ms ->
  returned resv D sp tp L R lb lib fk ra lo B p n g d m slots old at_return ((code,h),dx) sx Rx ms.
Proof.
  intros fits align size width before pinned handle cells array last keep updated rh files schedule config alloc site.
  destruct (Fetch.frame resv D T child L R Rx m st d lb lib fk ra sp tp fc lo B p g sx dx
      (ms_mem ms) libx (ms_fcsr ms) n slots fits align size width before pinned cells handle last schedule config alloc)
    as (stack & outer & agrees & next).
  assert (prefix:GzReadSAU.buf_bytesA io [] m) by exact (stage_siteSA_io_proof.rw_cells_CB_prefixA m io 0 32769 old array).
  assert (small:Z.of_nat (length (@nil Z))<=32768) by (change (0<=32768);lia).
  pose proof (Fetch.read_buffer_local m (ms_mem ms) ([],old) (agrees ms outer) (conj small (conj prefix array))) as framed.
  exists libx;exact (conj outer (conj keep (conj updated (conj rh (conj files (conj stack
    (conj (proj2 (proj2 framed)) (conj next site)))))))).
Qed.

Theorem append {rc:runConstT} resv D T0 T L lb fk lo B p n ra sp tp R0 m0 s0 d0 lib0 g0 fc0
    R m st d lib g fc Rx mx sx dx libx h fcx :
  4360<=D -> 0<=n<=32768 ->
  pre resv D T0 L R0 m0 s0 d0 lb lib0 fk ra sp tp fc0 lo B ->
  F.tracked D L lb fk lo B p n sp tp R0 m0 d0 lib0 g0 R m st d lib g ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_lkeepA d dx lib libx -> hand mx dx libx p h -> Trace.result d g dx h ->
  F.tracked D L lb fk lo B p n sp tp R0 m0 d0 lib0 g0 Rx mx sx dx libx h.
Proof.
  intros depth width original tracked before handle last listed updated (fresh & kept & self & members & low & pos & size & count).
  eapply (F.add D L lb fk lo B p n ra sp tp resv T0 R0 m0 s0 d0 lib0 g0 fc0 original ltac:(lia)
      R m st d lib g Rx mx sx dx libx h fcx (fp d lib p g));try eassumption.
  - pose proof last as [(_ & _ & _ & _ & _ & tables & _) _].
    exact (F.kept D T R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h before handle tables (proj2 updated) self fresh kept).
  - lia.
  - intros;now left.
Qed.

Lemma saved_after {rc:runConstT} resv D T L R Rx m (d:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lb lib fk ra sp tp lo B p g sx dx mx libx fcx h slots :
  let top:=bv_unsigned sp in
  post D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fcx B Rx ->
  pre resv D T L Rx mx sx dx lb libx fk ra sp tp fcx lo B -> hand mx dx libx p h -> gz_blkA mx p ->
  Saved.saved Saved.gzgets p m R top lo slots -> rw_cells image mx (top-144) slots ->
  Saved.saved Saved.gzgets p mx Rx top lo slots.
Proof.
  intros top [(growth & valid & whole & _) _] parent updated block
    (_ & (_ & _ & _ & geo & [img stack]) & apart & _) cells.
  pose proof geo as (enough & _). change (lo+144<=top) in enough.
  pose proof parent as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) _]. change (ATOP+4096<=lo) in floor.
  fold top in whole. pose proof (proj1 (stk_split image mx lo (top-144) top whole ltac:(lia))) as short.
  assert (area:GzRdOpsNrLeafPfAU.nrl_fpA Rx 144 top).
  { split;eapply Zone.rng_fpk;[exact growth|exact img|apply Zone.zapart_img;unfold Base.AIMG_HI;lia|
      exact growth|exact stack|apply Zone.zapart_atop;lia]. }
  exact (conj block (conj (conj cells (conj short (conj valid (conj geo area)))) (conj apart
    (CharNativeRepresentationAU.footprint L Rx (ModelA.psa_m sx) mx dx lb libx fk p h updated (proj1 (proj1 parent)))))).
Qed.
