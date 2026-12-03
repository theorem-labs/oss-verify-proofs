(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Cells Tac PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel StrError GzErrorS ZHooksS GzBoundS
 DslZlibS GzStateBlkA GzipReadTurnProgress GzipReadTicks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadComposeP GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadHeadAU GzipGetcInvokeAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallAU. Module W:=GzReadSAUW2. Module Cases:=GzReadLoopInvP.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation img:=psegsAUS. Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation table d lib:=(bmapA (d_blocks d) lib).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Definition model fuel f n acc g (hk:ZHooksS.gzhooks ZHooksS.zgS):=GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g.
Section Read.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (f:nat) (L:ABase.alayout) (orig:footprint)
  (entry:word->option byte) (d0:DS) (lb lib0:list block) (fk:list ABase.ablock) (lo B p base n:Z) (g0:gzst)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation fp:=(GzStateBlkA.gzfpA (table d0 lib0) p g0).
Local Notation window:=(fun a=>fp a \/ GzReadP.in_buf base n a).
Definition budget (d:DS):=d_alloc_n d0+GzReadPW2.GZREAD_TICKS_W-d_alloc_n d.
Definition contents R m st d lib fc g acc :=
  let got:=len acc in let left:=n-got in
  F.pre resv D (budget d) L R m st d lb lib fk ra sp tp fc lo B /\ pin m tp /\ hand m d lib p g /\
  W.rd_f2sA g d /\ GzipGetcInvokeAU.conditions g /\ gz_mode g=GZ_READ /\ gz_skip g=0 /\
  GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP /\
  GzReadSAU.buf_bytesA base acc m /\ (exists suffix,rw_cells img m (base+got) [CB (Z.to_nat left) suffix]) /\
  F.post D sp tp L orig lb lib0 fk window lo entry st d m lib fc B R /\
  C.gz_lkeepA d0 d lib0 lib /\ C.gz_bkeepA d0 d lib0 fp /\ W.blk_mkeepA g0 g (table d0 lib0) (table d lib) /\
  d_alloc_n d0<=d_alloc_n d<=d_alloc_n d0+GzReadP.GZREAD_TICKS_S /\
  gz_pos g+gz_skip g<=GzBoundS.GZ_BND+got /\ gz_self g=gz_self g0 /\
  (forall id,In id (gz_blks g) -> In id (gz_blks g0) \/ d_alloc_n d0<=Z.of_N id) /\
  (forall id e,ZHooksD.blk_lookup id (d_blocks d)=Some e ->
     ZHooksD.blk_lookup id (d_blocks d0)=Some e \/ d_alloc_n d0<=Z.of_N id).
Definition ready R m st d lib fc g acc ms :=
  let got:=len acc in let left:=n-got in
  GzipBulkReadHeadAU.at_head R m lo p (base+got) got left ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms /\
  contents R m st d lib fc g acc.
Definition finish (bytes:list Z) h :=
  if negb (n-len bytes=?0) && negb (gz_eof h=?0) then gz_set_past 1 h else h.
Definition exit (v:list Z*gzst*DS) (st:ModelA.PStateA) (R:footprint) (last:machine_state) :=
  let '(bytes,h,d):=v in let g:=finish bytes h in
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m lib,
    last=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (len bytes)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None m (seg_rom img) /\
    F.post D sp tp L orig lb lib0 fk window lo entry st d m lib fc B R /\
    C.gz_lkeepA d0 d lib0 lib /\ hand m d lib p g /\ C.gz_bkeepA d0 d lib0 fp /\
    GzReadSAU.buf_bytesA base bytes m /\ W.blk_mkeepA g0 g (table d0 lib0) (table d lib) /\
    (exists junk,rw_cells img m base [CB (Z.to_nat n) junk]) /\ len bytes<=n.
Context (Q:(list Z*gzst*DS)->ModelA.PStateA->footprint->machine_state->Prop).
Definition ticks fuel acc g (d:DS):=GzipReadTicks.bounded (d_alloc_n d0+GzReadP.GZREAD_TICKS_S)
  (model fuel f (n-len acc) acc g) (ZHooksS.gs0 d).
Definition holds (fuel:nat):Prop:=forall R m st d lib fc g acc ms,
  0<n-len acc<=32768 -> GzipReadTurnProgress.state fuel (n-len acc) g d ->
  ready R m st d lib fc g acc ms -> ticks fuel acc g d ->
  impl R (lift (model fuel f (n-len acc) acc g) d) st Q ms.
Definition turn (case_:Z->gzst->Prop):Prop:=forall fuel, holds fuel -> forall R m st d lib fc g acc ms,
  0<n-len acc<=32768 -> GzipReadTurnProgress.state (S fuel) (n-len acc) g d ->
  ready R m st d lib fc g acc ms -> ticks (S fuel) acc g d -> case_ (n-len acc) g ->
  impl R (lift (model (S fuel) f (n-len acc) acc g) d) st Q ms.
Theorem run :
  turn Cases.C_HAVE -> turn Cases.C_EOF -> turn Cases.C_FETCH -> turn Cases.C_COPYD -> turn Cases.C_GZIPD ->
  forall fuel,holds fuel.
Proof.
  intros buffered eof refill file decomp fuel. induction fuel as [|fuel ih];intros R m st d lib fc g acc ms width bound frame cost.
  - pose proof (GzipReadTurnProgress.positive _ _ _ _ bound ltac:(lia));lia.
  - destruct (GzReadComposeP.rc_cover (n-len acc) g) as [branch|[branch|[branch|[branch|branch]]]];
      first [apply (buffered fuel ih R m st d lib fc g acc ms width bound frame cost branch)|
             apply (eof fuel ih R m st d lib fc g acc ms width bound frame cost branch)|
             apply (refill fuel ih R m st d lib fc g acc ms width bound frame cost branch)|
             apply (file fuel ih R m st d lib fc g acc ms width bound frame cost branch)|
             apply (decomp fuel ih R m st d lib fc g acc ms width bound frame cost branch)].
Qed.
End Read.
