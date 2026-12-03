(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem Cells RunConst Walk Tac MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateBlkA LibBlkMapA GzReadM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDcL0 GzDcY GzDcK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompReturnAU GzipDecompExitAU GzDecompWalkPfAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Module Exit := GzipDecompExitAU.
Module Walk := GzDecompWalkPfAU.
Module Frame := GzRdOpsNrLeafPfAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation img := psegsAUS.
Local Notation wz := (Z_to_bv 64).

Definition handle target v acc g :=
  match target with GzReadM.GzToOut => GzDcY.gout v acc g | GzReadM.GzToUser => GzDcY.guser v acc g end.

Section Tail.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc img AddrAUS.img_lo AddrAUS.img_hi
   (H.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
   C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun L=>H.aresv_ok L resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc img (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Theorem run target D T L R m0 s0 d0 lb lib0 fk ra sp gp tp f0 lo B p g0
    r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 junk m1 region
    v cap dest acc g m s d lib f inner Rx pa ma ia oa nx zs jk hw ef rs fn ni pd1 pd2 zr1 zr2
    last link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr Q :
  let top:=bv_unsigned sp in let width:=160 in let q:=top-width in
  let win:=fun a=>GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d0) lib0) p g0 a \/ region a in
  let n:=Z.of_nat (length acc) in let cells:=fun h=>GzStateP.gz_cells h pa ma ia oa nx zs jk hw ef rs fn ni (dest+n) (cap-n) pd1 pd2 zr1 zr2 in
  pre D T L R m0 s0 d0 lb lib0 fk ra sp tp f0 lo B ->
  width<D -> munch [(q,top)] m0 m1 -> wmono img m0 m1 -> Frame.nrl_geoA width top lo ->
  post (D-width) (wz q) tp L R lb lib0 fk inner lo m1 s d m lib f B Rx ->
  (forall a,inner a->win a \/ q<=a<top) -> (forall a,q<=a<top-> ~inner (shadow_of a)) ->
  rw_cells img m q (Walk.gdc_spillAU junk p++Walk.gdc_savedAU r11 r10 r9 r8 r7 r6 r5 r4 r3 r2 r1 r0 ra) ->
  rw_cells img m p (cells g) -> GzStateP.gz_has_def g=false -> GzStateP.gz_rd g=true ->
  0<=n<=cap -> cap<2^31 -> -2^31<=v<2^31 -> 0<dest -> dest+n<2^64 ->
  (exists k, In k (lb++lib) /\ LibBlkMapA.ab3_addr k<=p /\ p+248<=LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k) ->
  gz_blkA m p -> Frame.nrl_fpA Rx width top -> gz_fpA Rx p ->
  (forall mx u1 u2 u3,
     post D sp tp L R lb lib0 fk win lo m0 s d mx lib f B Rx ->
     (forall x:word, ~(p<=bv_unsigned x<p+76)->mx x=m x) -> wmono img m mx ->
     rw_cells img mx p (C4 (wz n)::CB 4 pd1::C8 (wz dest)::skipn 3 (cells (Exit.xgA v g))) ->
     Q ((Exit.xresA v,acc,handle target v acc g),d) s Rx
       (MS (mkR ra sp gp tp t0 t1 t2 r0 r1 (wz (Exit.xresA v)) u1 u2 u3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 t3 t4 t5 t6)
         fr (ret_pc ra) f None mx (seg_rom img))) ->
  impl Rx (lift (fun _=>GzDcL0.dtail target (v,acc,g)) d) s Q
    (Walk.gdc_at_msAU (AddrAUS.f_gz_decomp + 668) p cap (wz v) last link gp tp t0 t1 t2
      a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr f m top).
Proof.
  intros top width q win n cells entry depth push mono geo accumulated inside shadows saved body nodef reading produced limit
     code positive wrap member block cover hfp result.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD
    Rx _ ZHooksD.G0 _ (Exit.xresA v,acc,handle target v acc g) d s).
  - destruct target;[rewrite GzDcK.dtail_out|rewrite GzDcK.dtail_user];reflexivity.
  - apply (GzipDecompReturnAU.finish resv D T L R m0 s0 d0 lb lib0 fk ra sp gp tp f0 lo B p g0
     r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 junk m1 region entry depth push mono geo
     v cap dest acc g m s d lib f inner Rx pa ma ia oa nx zs jk hw ef rs fn ni pd1 pd2 zr1 zr2
     last link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr _ accumulated);
    assumption.
Qed.
End Tail.
