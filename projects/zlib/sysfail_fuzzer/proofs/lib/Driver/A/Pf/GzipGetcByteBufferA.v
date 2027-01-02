(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzDpostMonoA GzRepsCA GzReadSA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharPrivateFrameA GzipGetcCallerA GzipGetcIdleA
  GzipGetcScratchWindowA GzipGetcCallFrameA GzipGetcScratchA GzipPrintfNestedA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA. Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface. Module Private:=CharPrivateFrameA.
Local Notation AI:=AInstanceFSA.AI_SA. Local Notation img:=psegsAS.
Local Notation fake fb:=(B.mkABlock (B.ABFake 0) fb 64).
Local Notation blocks:=GzCallA.gz_blocksA.
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pre:=GzipGetcCallerA.pre. Local Notation post:=GzipGetcIdleA.native_post.
Local Notation dest fb:=(fb+32).
Definition marked m fb:=rw_cells img m (shadow_of fb) (map (fun z=>C1 (Z_to_bv 8 z)) [241;241;241;241;1;243;243;243]).
Definition byte m R (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lib tp top D p g fb :=
  GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p g (dest fb) 1 m (table d lib) tp /\
  (forall a,dest fb<=a<dest fb+1 -> a<top-D \/ top<=a) /\
  rng R (dest fb) 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.Callee6a.asan_win m (dest fb) 1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.CalleeF6a.win_shad_rng R (dest fb) 1.

Section Byte.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem ready D T L R m st d lb lib fk ra sp tp fc lo Bnd p g fb :
  pre resv D T L R m st d lb lib (fake fb::fk) ra sp tp fc lo Bnd ->
  hand m d lib p g -> 0<fb -> fb mod 64=0 -> B.ablk fb (fb+64) -> marked m fb ->
  ATOP<=bv_unsigned sp-D -> ATOP<=Bnd -> byte m R d lib tp (bv_unsigned sp) D p g fb.
Proof.
  intros entered held live aligned geo marks floor limit. pose proof (proj1 (proj2 entered)) as thread.
  pose proof (proj1 (proj1 entered)) as heap0.
  assert (heap:H.AHEAP AI L R (ModelA.psa_m st) (fake fb::blocks lb lib fk) m).
  { unfold blocks;eapply H.AI_perm;[apply Permutation_sym,Permutation_middle|exact heap0]. }
  destruct (GzipGetcScratchA.buffer_live L R m (ModelA.psa_m st) lb lib fk fb d p g (bv_unsigned sp) D Bnd
    live aligned geo heap marks held floor limit) as (buffer & _ & _ & _ & apart & _).
  destruct (GzipGetcScratchWindowA.interceptor L R _ _ m fb heap (or_introl eq_refl)) as (range & win & shadow).
  split;[now rewrite thread|]. split;[intros a within;exact (proj1 (apart a within))|exact (conj range (conj win shadow))].
Qed.

Theorem preserved D T L R Rx m mx st sx d dx lb lib libx fk ra sp tp fc fcx lo Bnd p g fb :
  0<D -> pre resv D T L R m st d lb lib (fake fb::fk) ra sp tp fc lo Bnd -> hand m d lib p g ->
  post D sp tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf (dest fb) 1 a) lo m sx dx mx libx fcx Bnd Rx ->
  0<fb -> fb mod 64=0 -> B.ablk fb (fb+64) -> marked m fb -> marked mx fb.
Proof.
  intros deep entry held changed live aligned geo marked0.
  pose proof (GzipGetcCallFrameA.keep resv D T L R Rx m mx st d lb lib (fake fb::fk) ra sp tp fc lo Bnd p g (dest fb)
    sx dx libx fcx entry deep held changed) as kept.
  destruct (GzipPrintfNestedA.bounds fb (ATOP+4096) geo live (Z.le_refl _)) as (_ & _ & _ & separated).
  eapply DrvAgree.rw_cells_magree;[exact kept|exact marked0|].
  intros a inside. cbn [cells_size csize map Nat.add] in inside. split;[|lia].
  right;exists (8*(a-SHB)). unfold shadow_of in *;rewrite !Z.shiftr_div_pow2 in * by lia.
  split;[right;exists 0,fb,64;split;[now left|]|];Z.div_mod_to_equations;lia.
Qed.
End Byte.
