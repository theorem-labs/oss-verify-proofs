(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzOpenSAU GzRepsCAU GzWriteSAU GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipGetcCallerAU GzipGetcRetryAU GzipRuntimePinAU GzipGetcIdleAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation charge := GzOpenS.GZERROR_TICKS.
Local Notation frame := GzipGetsNativeFetchAU.frame_size.
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation returned := (@GzOpenSAU.gz_error_postDA _ heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
  C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA gd gi depth).

Theorem run_from {rc:runConstT} resv saved_size (size_nonnegative:0<=saved_size) (size_aligned:saved_size mod 16=0) D T L R m st d lb lib fk ra link sp gp tp fc lo B p g
    t0 t1 t2 x0 x1 a3 a4 a5 a6 a7 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6 fr Q :
  let q:=wz (bv_unsigned sp-saved_size) in
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> depth<=D-saved_size -> charge<=T ->
  bv_unsigned link mod 2=0 -> mem_inv image m -> stk image m lo (bv_unsigned sp-saved_size) -> pin m tp ->
  handle m d lib p g -> 0<p<2^64 -> gz_mode g=GZ_READ ->
  (forall d' st' R' ms,
    returned link q gp tp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 fr fc L R lb lib fk lo B p g (table d lib) m d
      (gz_error_m g 0 None None,d') st' R' ms ->
    DState.d_sched32 d'=DState.d_sched32 d -> DState.d_cfg d'=DState.d_cfg d ->
    DState.d_alloc_n d'=DState.d_alloc_n d -> DslZlibS.zt_sys (DState.d_t d')=DslZlibS.zt_sys (DState.d_t d) ->
    DslZlibS.zt_errno (DState.d_t d')=DslZlibS.zt_errno (DState.d_t d) -> Q (gz_error_m g 0 None None,d') st' R' ms) ->
  impl R (GzOpenSAU.gz_error_zA resv g 0 None d) st Q
    (MS (mkR link q gp tp t0 t1 t2 x0 x1 (wz p) (wz 0) (wz 0) a3 a4 a5 a6 a7
      x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 t6) fr (wz AddrAUS.f_gz_error) fc None m (seg_rom image)).
Proof.
  intros q before fits time aligned valid stack pinned hand ptr mode next.
  eapply (GzipGetcRetryAU.clear_at resv);try eassumption.
  assert (positive:0<depth) by (apply Z.ltb_lt;reflexivity).
  pose proof (proj1 before) as (_ & _ & _ & _ & cap & sys & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D T depth charge L R m m st d lb lib fk ra link sp tp fc (bv_unsigned sp-saved_size) lo B).
  - exact before.
  - apply Z.ltb_lt;reflexivity.
  - lia.
  - lia.
  - lia.
  - replace (bv_unsigned sp-(bv_unsigned sp-saved_size)) with saved_size by ring;exact size_aligned.
  - exact time.
  - exact aligned.
  - split;[apply wmono_refl|reflexivity].
  - exact valid.
  - exact stack.
Qed.

Definition run {rc:runConstT} resv := run_from resv frame ltac:(unfold frame,GzipGetsNativeFetchAU.frame_size;lia) eq_refl.

Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation full := GzipGetcIdleAU.native_post.
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation errx d lib p g := (GzOpenSAU.gz_error_xA (table d lib) p g).
Local Notation cleared g := (gz_error_m g 0 None None).
Local Notation F := GzipGetsNativeFetchAU.frame_size.

Theorem restore D T L R m st d lb lib fk ra sp tp fc lo B p g sx dx Rx mx libx fx saved
    (start result:machine_state) prior old :
  gz_mode g=GZ_READ -> depth<=D-F -> rw_cells image m (bv_unsigned sp-F) saved ->
  Z.of_nat (cells_size saved)=F -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> handle m d lib p g ->
  full depth (wz (bv_unsigned sp-F)) tp L R lb lib fk (errx d lib p g) lo m sx dx mx libx fx B Rx ->
  GzOpenSAU.repA gd gi mx (table dx libx) p (cleared g) ->
  GzStateBlkA.gz_in_heapA (table dx libx) (cleared g) libx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d -> DState.d_alloc_n dx=DState.d_alloc_n d ->
  ms_mem start=m -> ms_mem result=mx -> GzipGetsNativeFetchAU.read_buffer m (prior,old) ->
  rw_cells image mx (bv_unsigned sp-F) saved /\
  full D sp tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fx B Rx /\
  pre resv D T L Rx mx sx dx lb libx fk ra sp tp fx lo B /\ pin mx tp /\
  handle mx dx libx p (cleared g) /\ GzipGetsNativeFetchAU.read_buffer mx (prior,old).
Proof.
  intros mode fits frame width before pin0 hand error represented blocks schedule config count <- <- buffer.
  assert (physical:full depth (wz (bv_unsigned sp-F)) tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.no_buf a)
           lo (ms_mem start) sx dx (ms_mem result) libx fx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact error|].
    intros a hit;left;exact (PublicWriteFrameAU.w0_errx_fpA _ p g a (proj1 (proj2 hand)) hit). }
  destruct (GzipGetsNativeFetchAU.frame resv D T depth L R Rx (ms_mem start) st d lb lib fk ra sp tp fc lo B p g
    sx dx (ms_mem result) libx fx 0 saved ltac:(split;[apply Z.ltb_lt;reflexivity|exact fits]) eq_refl width ltac:(lia)
    before pin0 frame hand physical schedule config ltac:(lia)) as (kept & after & region & restore).
  pose proof (GzipGetsNativeFetchAU.preserve_buffer start prior old _ region buffer result after) as destination.
  pose proof before as [_ (_ & _ & _ & _ & _ & _ & _ & _ & budget & _)].
  destruct (restore T ltac:(lia)) as [next pinned].
  refine (conj kept (conj after (conj next (conj pinned (conj _ destination))))).
  split;[|exact blocks]. split;[exact represented|]. split.
  - intros _. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
    exact (conj (GzGetcAgainP.ag_rhinv0 g rh) (conj wq (conj ui (conj wb copy)))).
  - intros write. change (gz_mode g=GZ_WRITE) in write. unfold GZ_READ,GZ_WRITE in *;lia.
Qed.
End Frame.
