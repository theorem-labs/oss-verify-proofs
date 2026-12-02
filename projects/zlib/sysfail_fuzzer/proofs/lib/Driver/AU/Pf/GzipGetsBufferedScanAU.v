(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU SAUSpFrame GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA GzRhinvCAU LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A43_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsOneInputsAU GzipGetsBufferedEntryAU
  GzipGetsBufferedSearchAU GzipGetsMemchrWindowAU GzipGetsMemchrAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
Import ListNotations.
Local Open Scope Z_scope.
Module E := GzipGetsBufferedEntryAU.
Module S := GzipGetsBufferedSearchAU.
Module W := GzipGetsMemchrWindowAU.
Module I := GzipGetsOneInputsAU.
Module G := GzipBufferedGets.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation link := (wz (AddrAUS.f_gzgets+476)).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Section Scan.
Context {rc:runConstT}.
Theorem run F FB R d s m c sv idx e g p len la lib er cursor
    ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=ac_s1 F in let sp:=wz top in let lo:=ac_lo F in
  let regs:=GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let cap:=Z.min (gz_have g) (len-1) in let mark:=GzipGetsMemchrAU.result cursor (G.chunk g (len-1)) in
  actx_okA F -> ac_sp F=top+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib er -> handle m d lib p g -> W.window R m p g len cursor ->
  (exists l md,dframeA F FB l md sv m) -> dfkA FB m -> dinv d -> SA_A43_proof.hslot43 d c idx e p ->
  h_p e=Some (DslZlibS.ZO_gz g) -> G.accepted g -> 0<gz_have g -> 1<len<=32768 ->
  evtF psegsAUS R (fun ms=>exists junk u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 mx,
    ms=S.entry top p cursor cap (len-1) mark (wz SHB) s7 link gp tp u0 u1 u2
      x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 fr fc mx /\
    rw_cells psegsAUS mx (top-144) (E.slots junk p len 3++regs) /\ handle mx d lib p g /\
    rw_cells psegsAUS mx (p+8) [C8 (wz cursor)] /\ munch [(top-2352,top)] m mx /\
    wmono psegsAUS m mx /\ mem_inv psegsAUS mx /\ stk psegsAUS mx lo (top-144))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) (wz io) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAUS.f_gzgets) fc None m (seg_rom psegsAUS)).
Proof.
  intros top sp lo regs cap mark ok upper fb slen fp opened hand window frame fake inv slot payload accepted have width.
  assert (state:MemInvAc lr hp AI (arm_ctxA F FB) R d s m c)
    by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff;now exists la,lib,er).
  destruct (I.inputs F FB R d s m c sv idx e g p 2352 ltac:(unfold ARM_STACK_A,SAU_DS_FRAME;lia)
    ok upper fb slen fp state frame fake inv slot payload accepted) as
    (b & ptr & above & block & hfp & base & deepgeo & deeparea & deepapart & valid & stack & modecell & errcell & havecell &
    againcell & skipcell & e32 & h32 & guard & dest & shadow & sfp & topw).
  fold top sp lo in deepgeo,deeparea,deepapart,stack,topw.
  assert (geo:GzRdOpsNrLeafPfAU.nrl_geoA 144 (bv_unsigned sp) lo).
  { unfold GzRdOpsNrLeafPfAU.nrl_geoA in *;intuition lia. }
  assert (area:GzRdOpsNrLeafPfAU.nrl_fpA R 144 (bv_unsigned sp)).
  { destruct deeparea as (image & zone). split;[exact image|eapply rng_sub;[exact zone|lia|lia]]. }
  assert (apart:p+248<=bv_unsigned sp-144) by lia.
  pose proof (E.enter ra sp gp tp t0 t1 t2 s0 s1 (wz p) len a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m R p lo (gz_err g) (gz_have g)
    ptr above block hfp base geo area apart valid stack modecell errcell havecell againcell skipcell e32 h32 guard ltac:(lia)) as enter.
  rewrite topw in enter,geo,area,apart,deepapart,stack. fold regs in enter.
  pose proof window as (_ & _ & cursorcell & _).
  eapply evtF_cut;[exact enter|]. intros ms (m1 & junk & -> & saved1 & writes1 & valid1 & free1 & wm1).
  assert (block1:gz_blkA m1 p).
  { eapply gz_blkA_munch;[exact (Z.lt_le_incl _ _ (proj1 (proj1 slot)))| |exact block|exact writes1].
    intros x band. pose proof geo as (_ & _ & _ & high & _). cbn [outside];split;[lia|exact I]. }
  assert (inputs:rw_cells psegsAUS m1 p [C4 (wz (gz_have g))] /\ rw_cells psegsAUS m1 (p+8) [C8 (wz cursor)]).
  { split;eapply rw_cells_transport;[exact havecell|exact writes1|exact wm1| |exact cursorcell|exact writes1|exact wm1|];
      cbn [disjoint_from cells_size csize];intuition lia. }
  destruct inputs as (have1 & cursor1). eapply evtF_cut.
  - exact (S.search R m1 top lo p len cursor (gz_have g) junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ra gp tp
      t0 t1 t2 s7 s8 s10 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc block1 hfp geo area apart valid1 free1
      have1 cursor1 saved1 width ltac:(lia)).
  - intros ms (m2 & -> & saved2 & writes2 & valid2 & free2 & wm2).
    pose proof (W.run F FB R d s m c la lib er g p len cursor m2 (E.slots junk p len 3++regs)
      gp tp t0 t1 t2 (wz SHB) s7 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
      ok upper fp opened hand window (proj1 accepted) have width apart (munch_trans _ _ _ _ writes1 writes2)
      (wmono_trans _ _ _ _ wm1 wm2) valid2 free2 saved2) as scan.
    eapply evtF_mono;[exact scan|]. intros ms (u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 &
      mx & -> & saved3 & hand3 & heap3 & bytes3 & all & mono & good & free3).
    exists junk,u0,u1,u2,x1,x2,x3,x4,x5,x6,x7,u3,u4,u5,u6,mx. split;[reflexivity|].
    split;[exact saved3|]. split;[exact hand3|]. split.
    + eapply rw_cells_transport;[exact cursorcell|exact all|exact mono|].
      cbn [disjoint_from cells_size csize];intuition lia.
    + exact (conj all (conj mono (conj good free3))).
Qed.
End Scan.
