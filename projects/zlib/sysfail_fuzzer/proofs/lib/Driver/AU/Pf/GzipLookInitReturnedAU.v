(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Frame MState Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA GzCallAU GzCallInstSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInitStmtA ZcHkStmtAE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzipInitResultA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitLiftAU GzipAvailFrameAU GzipLookInitFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Zc:=UncompressInitStmtA. Module Lift:=GzipLookInitLiftAU.
Module F:=GzipAvailFrameAU. Module InitFrame:=GzipLookInitFrameAU.
Local Notation wz:=(Z_to_bv 64). Local Notation image:=psegsAUS. Local Notation AI:=AInstanceFSAU.AI_SA.

Theorem project {rc:runConstT} resv D T L R d st lb lib fk HA lo B pv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  fc m j2 os zr raw st2 R2 last :
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  AddrAUS.img_hi<=pv -> pv+112<=ATOP -> amem_rng pv 112 ->
  Zc.iiz_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R d st lb lib fk HA lo pv j2 m
    (wz (DslZlibS.zt_errno (d_t d))) ((os,zr),raw) st2 R2 last ->
  let done:=Lift.returned d raw in
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc2 mx nb fresh,
    last=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (ZIface.zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (ret_pc ra) fc2 None mx (seg_rom image) /\
    F.post D sp tp L R lb lib fk (fun x=>pv+12<=x<pv+112) lo m st2 done mx (fresh++lib) fc2 B R2 /\
    d_blocks done=nb++d_blocks d /\ lbl_relA nb fresh /\
    (forall id, In id (map fst nb) -> d_alloc_n d<=Z.of_N id<d_alloc_n done) /\
    (forall id v,ZHooksD.blk_lookup id (d_blocks d)=Some v -> ZHooksD.blk_lookup id (d_blocks done)=Some v) /\
    d_alloc_n d<=d_alloc_n done<=d_alloc_n d+1 /\ d_sched32 done=d_sched32 d /\ d_cfg done=d_cfg d /\
    wr_at image mx pv 112 /\ -2^31<=ZIface.zr_rc zr<2^31 /\
    match os with
    | Some ist => fp_le R R2 /\ ZIface.zr_rc zr=ZIface.Z_OK /\ Permutation (map fst nb) (LibRepA.inf_blksA ist) /\
       GzRepsCAU.gz_infrepCA mx (bmapA (d_blocks done) (fresh++lib)) pv (ZIface.zr_strm zr) ist /\ InflateState.is_head ist=0 /\ InflateCarDef.CAR ist
    | None => ZIface.zr_rc zr<>ZIface.Z_OK /\ nb=[] /\ fresh=[] end.
Proof.
  intros depth [(heap & rel & _ & aux & below & sys & _ & _ & page & _ & runtime & global & sz & sw & _)
    (thread & _ & _ & _ & ceiling & _ & _ & _ & _ & _ & ids & _)] low high band
    (trace & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc2 & mx & nb & fresh & machine & fmt &
    built & ticks & bounds & distinct & paired & heap2 & _ & aef & inv2 & rt2 & errno & stk2 & _ & keep & writable & code & stream) done.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (sys0 & _ & floor).
  assert (frame:C.gzc_apresA AI (GzCallAU.gz_blocksA lb lib fk) (bv_unsigned sp) (InitFrame.writes pv) m mx).
  { intros x range client outside;eapply keep;[exact range|exact client|]. intros hit;apply outside.
    unfold Zc.iizX,Zc.zcXA,A_i2wStmt.ZSTRM_SIZE_A in hit;unfold InitFrame.writes;lia. }
  assert (raw_data:d_t raw=d_t d) by (rewrite built at 1;reflexivity).
  assert (blocks:d_blocks done=nb++d_blocks d) by (unfold done,Lift.returned;destruct (Lift.denied d);change (d_blocks raw=nb++d_blocks d);rewrite built at 1;reflexivity).
  assert (count:d_alloc_n done=d_alloc_n raw) by (unfold done,Lift.returned;destruct (Lift.denied d);reflexivity).
  assert (schedule:d_sched32 done=d_sched32 d) by (unfold done,Lift.returned;destruct (Lift.denied d);change (d_sched32 raw=d_sched32 d);rewrite built at 1;reflexivity).
  assert (config:d_cfg done=d_cfg d) by (unfold done,Lift.returned;destruct (Lift.denied d);change (d_cfg raw=d_cfg d);rewrite built at 1;reflexivity).
  assert (system:DslZlibS.zt_sys (d_t done)=DslZlibS.zt_sys (d_t d)) by (unfold done,Lift.returned;destruct (Lift.denied d);change (DslZlibS.zt_sys (d_t raw)=DslZlibS.zt_sys (d_t d));now rewrite raw_data).
  rewrite <-count in ticks,bounds. destruct (GzipInitResultA.allocation d done nb blocks (proj1 ticks) bounds distinct ids) as [identities kept].
  do 19 eexists;split;[exact machine|]. split.
  - split;[|exact (conj fmt (conj (proj2 identities) identities))].
    split;[exact trace|]. split;[exact inv2|]. split;[exact stk2|].
    split;[eapply InitFrame.auxv;eassumption|]. split;[exact heap2|]. split;[rewrite blocks;apply lbl_relA_app;assumption|].
    split.
    { intros a range client outside. apply keep;[exact range|exact client|].
      intros [within|[tick|err]];apply outside.
      - left;exact within.
      - right;right;right;left;lia.
      - right;right;left;rewrite thread;exact err. }
    split;[rewrite system;eapply InitFrame.system;eassumption|]. split.
    { rewrite thread. unfold done,Lift.returned,Lift.denied. unfold Lift.denied in *. destruct (DslState.aef_bit (d_sched32 d) (DslState.sched_ext (d_cfg d)) (d_alloc_n d));
        [exact errno|rewrite raw_data;exact errno]. }
    split;[unfold done,Lift.returned;destruct (Lift.denied d);exact aef|].
    split;[intros k earlier;left;apply in_or_app;right;exact earlier|].
    split;[first [exact rt2|eapply InitFrame.runtime;eassumption]|]. split;[eapply InitFrame.globals;eassumption|].
    eapply InitFrame.stack;try eassumption;change (ATOP+4096<=lo) in page;lia.
  - split;[exact blocks|]. split;[exact paired|]. split;[exact bounds|]. split;[exact kept|]. split;[exact ticks|].
    split;[exact schedule|]. split;[exact config|]. split;[exact writable|]. split;[exact code|].
    destruct os as [ist|];[|exact stream]. destruct stream as (grown & ok & order & rep & head & car).
    split;[exact grown|]. split;[exact ok|]. split;[exact order|]. split;[rewrite blocks;exists HA;exact rep|exact (conj head car)].
Qed.
