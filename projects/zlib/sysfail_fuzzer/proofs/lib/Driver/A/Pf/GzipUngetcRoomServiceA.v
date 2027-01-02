(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Cells Walk Mem ZBridge Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzOpenSA
  GzRepsCA GzWriteSA GzStackDepthsSA D_DISPATCH_proofSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AciLocaleSA AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipGetcCallerA GzipGetcIdleA
  GzipUngetcDiagnosticA GzipUngetcReturnA GzipUngetcRoomFrameA PublicWriteFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcCutsA GzUngetcWalkA GzRdOpsNrLeafPfA.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module C := GzCallInstSA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation mapping d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation X d lib p g := (GzOpenSA.gz_error_xA (mapping d lib) p g).
Local Notation D := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation T := GzOpenS.GZERROR_TICKS.
Local Notation childlink := (wz GZUA_RET_ERRROOM).
Local Notation thread := (wz C.gzc_RATPA).
Section Diagnostic.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (GzipGetcCallerA.pre resv).
Local Notation post := GzipGetcIdleA.native_post.

Theorem returned L R d s m lb lib fk lo B p g top low
    (ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:word)
    (gp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    fr fc (Q:_ -> _ -> _ -> _ -> Prop) :
  0<p<2^64 -> nrl_geoA 192 top lo -> nrl_fpA R 192 top ->
  gz_mode g=GZ_READ -> handle m d lib p g ->
  pre (192+D) T L R m s d lb lib fk ra (wz top) thread fc lo B ->
  pre D T L R m s d lb lib fk childlink (wz (top + -192)) thread fc lo B ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m thread ->
  rw_cells psegsAS m (top + -192) (gzua_frame0 low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
  (forall gx dx sx Rx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr' fc' mm lib',
    post (192+D) (wz top) thread L R lb lib fk (X d lib p g) lo m sx dx mm lib' fc' B Rx ->
    GzCallA.gz_bkeepA d dx lib (X d lib p g) -> GzCallA.gz_lkeepA d dx lib lib' ->
    GzOpenSA.repA gd gi mm (mapping dx lib') p gx -> GzStateBlkA.gz_in_heapA (mapping dx lib') gx lib' ->
    evtF psegsAS Rx (Q (gx,dx) sx Rx)
      (MS (mkR ra (wz top) gp thread u0 u1 u2 x0 x1 (wz (-1)) y1 y2 y3 y4 y5 y6 y7
        x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 u3 u4 u5 u6) fr' (ret_pc ra) fc' None mm (seg_rom psegsAS))) ->
  ImplA.implMDA R (GzOpenSA.gz_error_zA resv g (-3) (Some GzRdOpsM.msg_ungetc_room) d) s Q
    (MS (mkR childlink (wz (top + -192)) gp thread t0 t1 t2 s0 (wz p) (wz p) (wz (-3))
      (wz AddrAS.d_gzread____str__2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f_gz_error) fc None m (seg_rom psegsAS)).
Proof.
  intros ptr geo foot mode hand outer inner pin saved finish.
  pose proof geo as (_ & _ & ceiling & high & _).
  assert (width:0<=top<2^64) by (unfold HIGHMEM_LO in high;lia).
  assert (topword:bv_unsigned (wz top)=top) by (apply unsigned_lit;lia).
  apply D_DISPATCH_proofSA.implMDA_evtF_postSA. eapply ImplAKit.implMDA_mono.
  { eapply GzipUngetcDiagnosticA.diagnose;
      first [exact pin|exact inner|apply unsigned_lit;lia|lia|reflexivity|exact (proj1 (proj1 hand))|exact (proj2 hand)
        |exact (GzReadM.gz_rhinv_path g (proj1 ((proj1 (proj2 (proj1 hand))) mode)))|idtac].
    intros a hit. destruct (PublicWriteFrameA.w0_errx_blkA gd gi _ p g lib m a (proj1 (proj1 hand)) (proj2 hand) hit) as (k & member & inside).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ (GzCallA.to_ablockS k) (proj1 (proj1 inner))
      ltac:(apply in_or_app;left;apply in_map,in_or_app;right;exact member)) as above.
    exact (Z.le_trans _ _ _ above (proj1 inside)). }
  intros [gx dx] sx Rx ms (fr' & fc' & _ & u0 & u1 & u2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 &
    mm & lib' & -> & last & blocks & keys & represented & owned & _).
  change (post D (wz (top + -192)) thread L R lb lib fk (X d lib p g) lo m sx dx mm lib' fc' B Rx) in last.
  pose proof last as ((fpk & valid & stack & _) & _).
  assert (childword:bv_unsigned (wz (top + -192))=top + -192) by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
  rewrite childword in stack.
  assert (frame: rw_cells psegsAS mm (top + -192) (gzua_frame0 low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) /\
      post (192+D) (wz top) thread L R lb lib fk (X d lib p g) lo m sx dx mm lib' fc' B Rx).
  { pose proof (GzipUngetcRoomFrameA.pop resv (192+D) T L R Rx m mm s sx d dx lb lib lib' fk ra (wz top)
      fc fc' lo B p g (gzua_frame0 low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11)) as pop.
    rewrite topword in pop. apply pop;first [unfold D;lia|reflexivity|exact outer|exact hand|exact saved|exact last]. }
  assert (new_fp:nrl_fpA Rx 192 top).
  { destruct foot as [img area]. split; eapply AFpZone.rng_fpk;try eassumption.
    - apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia.
    - apply AFpZone.zapart_hm;exact high. }
  replace (ret_pc childlink) with childlink by (apply bv_eq;vm_compute;reflexivity).
  eapply GzipUngetcReturnA.error_return;first [exact width|exact valid|exact stack|exact geo|exact new_fp|exact (proj1 frame)|idtac].
  intros _. eapply finish;eassumption || exact (proj2 frame).
Qed.
End Diagnostic.
