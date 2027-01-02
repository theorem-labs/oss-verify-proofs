(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Cells Walk Mem ZBridge Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzOpenSAU
  GzRepsCAU GzWriteSAU D_DISPATCH_proofSAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AciLocaleSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipGetcCallerAU GzipGetcIdleAU
  GzipFreadErrorLiteralAU GzipUngetcRoomReturnAU GzipUngetcRoomFrameAU PublicWriteFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipUngetcRoomReturnAU GzRdOpsNrLeafPfAU.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module C := GzCallInstSAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation mapping d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation X d lib p g := (GzOpenSAU.gz_error_xA (mapping d lib) p g).
Local Notation D := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation T := GzOpenS.GZERROR_TICKS.
Local Notation childlink := (wz GzipUngetcRoomReturnAU.room_return).
Local Notation thread := (wz C.gzc_RATPA).
Section Diagnostic.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (GzipGetcCallerAU.pre resv).
Local Notation post := GzipGetcIdleAU.native_post.

Theorem returned L R d s m lb lib fk lo B p g top low
    (ra x0 x1 x2 x3 x4 x5:word)
    (gp t0 t1 t2 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    fr fc (Q:_ -> _ -> _ -> _ -> Prop) :
  0<p<2^64 -> nrl_geoA 64 top lo -> nrl_fpA R 64 top ->
  gz_mode g=GZ_READ -> handle m d lib p g ->
  pre (64+D) T L R m s d lb lib fk ra (wz top) thread fc lo B ->
  pre D T L R m s d lb lib fk childlink (wz (top + -64)) thread fc lo B ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread ->
  rw_cells psegsAUS m (top + -64) (GzipUngetcRoomReturnAU.saves low ra x0 x1 x2 x3 x4 x5) ->
  (forall gx dx sx Rx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr' fc' mm lib',
    post (64+D) (wz top) thread L R lb lib fk (X d lib p g) lo m sx dx mm lib' fc' B Rx ->
    GzCallAU.gz_bkeepA d dx lib (X d lib p g) -> GzCallAU.gz_lkeepA d dx lib lib' ->
    GzOpenSAU.repA gd gi mm (mapping dx lib') p gx -> GzStateBlkA.gz_in_heapA (mapping dx lib') gx lib' ->
    evtF psegsAUS Rx (Q (gx,dx) sx Rx)
      (MS (mkR ra (wz top) gp thread u0 u1 u2 x0 x1 (wz (-1)) y1 y2 y3 y4 y5 y6 y7
        x2 x3 x4 x5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr' (ret_pc ra) fc' None mm (seg_rom psegsAUS))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (GzOpenSAU.gz_error_zA resv g (-3) (Some GzRdOpsM.msg_ungetc_room) d) s Q
    (MS (mkR childlink (wz (top + -64)) gp thread t0 t1 t2 (wz p) s1 (wz p) (wz (-3))
      (wz AddrAUS.d_gzread____str__2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
Proof.
  intros ptr geo foot mode hand outer inner pin saved finish.
  pose proof geo as (_ & _ & ceiling & high & _).
  assert (width:0<=top<2^64) by (unfold HIGHMEM_LO in high;lia).
  assert (topword:bv_unsigned (wz top)=top) by (apply unsigned_lit;lia).
  apply D_DISPATCH_proofSAU.implMDA_evtF_postSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply GzipFreadErrorLiteralAU.diagnose_literal with (addr:=AddrAUS.d_gzread____str__2);
      first [exact pin|exact inner|apply unsigned_lit;lia|lia|reflexivity|solve [unfold gz_s32;lia]|discriminate|solve [apply Z.leb_le;reflexivity]|solve [unfold RoLitSAU.gz_ro_lits;repeat first [left;reflexivity|right]]|exact (proj1 (proj1 hand))|exact (proj2 hand)
        |exact (GzReadM.gz_rhinv_path g (proj1 ((proj1 (proj2 (proj1 hand))) mode)))|idtac].
    intros a hit. destruct (PublicWriteFrameAU.w0_errx_blkA gd gi _ p g lib m a (proj1 (proj1 hand)) (proj2 hand) hit) as (k & member & inside).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ (GzCallAU.to_ablockS k) (proj1 (proj1 inner))
      ltac:(apply in_or_app;left;apply in_map,in_or_app;right;exact member)) as above.
    exact (Z.le_trans _ _ _ above (proj1 inside)). }
  intros [gx dx] sx Rx ms (fr' & fc' & _ & u0 & u1 & u2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 &
    mm & lib' & -> & last & blocks & keys & represented & owned & _).
  change (post D (wz (top + -64)) thread L R lb lib fk (X d lib p g) lo m sx dx mm lib' fc' B Rx) in last.
  pose proof last as ((fpk & valid & stack & _) & _).
  assert (childword:bv_unsigned (wz (top + -64))=top + -64) by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
  rewrite childword in stack.
  assert (frame: rw_cells psegsAUS mm (top + -64) (GzipUngetcRoomReturnAU.saves low ra x0 x1 x2 x3 x4 x5) /\
      post (64+D) (wz top) thread L R lb lib fk (X d lib p g) lo m sx dx mm lib' fc' B Rx).
  { pose proof (GzipUngetcRoomFrameAU.pop resv (64+D) T L R Rx m mm s sx d dx lb lib lib' fk ra (wz top)
      fc fc' lo B p g (GzipUngetcRoomReturnAU.saves low ra x0 x1 x2 x3 x4 x5)) as pop.
    rewrite topword in pop. apply pop;first [unfold D;lia|reflexivity|exact outer|exact hand|exact saved|exact last]. }
  assert (new_fp:nrl_fpA Rx 64 top).
  { destruct foot as [img area]. split; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk;try eassumption.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_img;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI;lia.
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_hm;exact high. }
  replace (ret_pc childlink) with childlink by (apply bv_eq;vm_compute;reflexivity).
  eapply GzipUngetcRoomReturnAU.error_return;first [exact width|exact valid|exact stack|exact geo|exact new_fp|exact (proj1 frame)|idtac].
  intros _. eapply finish;eassumption || exact (proj2 frame).
Qed.
End Diagnostic.
