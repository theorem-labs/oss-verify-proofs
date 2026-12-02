(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipCopyFetchDispatchAU GzipCopyFetchSetupAU
  GzipCopyLoadTurnsAU GzipCopyLoadCellsAU GzipCopyObjectAU GzipRuntimePinAU GzipAvailStartAU GzipAvailOuterAU
  GzipLookReturnedAU GzAvailIdlePfAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module Z:=GzipCopyFetchDispatchAU. Module Setup:=GzipCopyFetchSetupAU. Module F:=GzipAvailFrameAU.
Module C:=GzCallInstSAU. Module O:=GzipAvailOuterAU. Module Ob:=GzipCopyObjectAU.
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation wz:=(Z_to_bv 64). Local Notation count bs:=(Z.of_nat (length bs)).
Section Issue.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m st d lb lib fk ra sp gp tp fc lo B p g previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 f :
  let top:=bv_unsigned sp in let q:=top-192 in let table:=bmapA (DState.d_blocks d) lib in let cap:=2*gz_size g in
  4624<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> 0<gz_size g ->
  GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 192 top ->
  Setup.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> Setup.locals p q m ->
  evtF psegsAUS R (fun last=>exists mx self obj bo oo old,
    last=MS (mkR Z.link (wz q) gp tp t0 t1 t2 (wz p) c1 (wz p) (wz (ab3_addr obj)) (wz cap) (wz p) a4 a5 a6 a7
       c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) f (wz AddrAUS.f_gz_load) fc None mx (seg_rom psegsAUS) /\
    F.pre resv (D-192) T L R mx st d lb lib fk Z.link (wz q) tp fc lo B /\ pin mx tp /\
    GzipCopyLoadTurnsAU.area (D-192) R lib lo p (gz_fd g) 0 obj old (wz q) /\
    gz_blkA mx p /\ rw_cells psegsAUS mx p [C4 (wz 0)] /\ rw_cells psegsAUS mx (p+28) [C4 (wz (gz_fd g))] /\
    rw_cells psegsAUS mx (p+76) [C4 (wz (gz_again g))] /\ rw_cells psegsAUS mx (p+88) [C4 (wz (gz_eof g))] /\
    rw_cells psegsAUS mx (p+8) [C8 (wz (ab3_addr obj))] /\ rw_cells psegsAUS mx (ab3_addr obj) [CB (length old) old] /\
    shz psegsAUS mx (ab3_addr obj) cap /\ count old=cap /\ gz_out g=Some (bo,oo) /\ table bo=Some obj /\
    Ob.alloc lib self obj p cap /\ (forall x,ab3_addr obj<=x<ab3_addr obj+cap->gzfpA table p g x) /\
    munch [(p+8,p+16)] m mx /\ wmono psegsAUS m mx)
    (MS (mkR previous (wz q) gp tp t0 t1 t2 (wz p) c1 a0 a1 a2 a3 a4 a5 a6 a7
       c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6) f (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom psegsAUS)).
Proof.
  intros top q table cap depth pre held hand mode copy empty size geo fp regs slots.
  pose proof pre as [(hp & _ & _ & _ & _ & sys0 & er0 & _ & floor & valid & _) (thread & align & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & space). change (lo<=top-D) in space.
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  destruct (Ob.inputs L R st d lb lib fk m p g mode ltac:(lia) hand hp) as
    (self & obj & bo & oo & old & nx & allocation & opened & mapped & olen & _ & hhigh & ohigh & window & away & bounds &
      [shadow app] & bytes & oldptr & outptr & _).
  fold cap table in allocation,olen,mapped,ohigh,window,shadow,app,bytes.
  pose proof allocation as (sl & hs & extent & member & fits & hstart & bstart & apart).
  pose proof (proj1 (proj1 bytes)) as fitbytes. change (length old=Z.to_nat cap /\ True) in fitbytes.
  assert (width:count old=cap) by (unfold cap;lia). replace (Z.to_nat cap) with (length old) in bytes by lia.
  pose proof (proj1 (proj1 hand)) as rep. destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  destruct (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p g hp rep rh)
    as (blk & footprint & _ & how & _ & again). rewrite copy in how.
  destruct (GzAvailIdlePfAU.gzrepA_avail_cellsA _ _ m _ p g rep mode) as (_ & eof & _).
  destruct rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _ & _ & _ & _ & range & _).
  assert (have:rw_cells psegsAUS m p [C4 (wz 0)]).
  { rewrite <-empty. replace p with (p+Z.of_nat 0) at 1 by ring. eapply Ob.field;[exact cells|reflexivity]. }
  assert (fd:rw_cells psegsAUS m (p+28) [C4 (wz (gz_fd g))]) by (exact (Ob.field m p _ 28%nat _ cells eq_refl)).
  assert (sizecell:rw_cells psegsAUS m (p+40) [C4 (wz (gz_size g))]) by (exact (Ob.field m p _ 40%nat _ cells eq_refl)).
  assert (fd32:gz_s32 (gz_fd g)) by (unfold gz_ranges in range;tauto).
  destruct (GzReadM.gz_rhinv_want g rh) as (_ & maxsize).
  eapply evtF_mono.
  { eapply (Z.call p (gz_size g) (wz (ab3_addr obj)) top lo R m previous gp tp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
       a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 f fc nx).
    all:first [exact blk|exact footprint|eassumption|unfold Setup.registers,Setup.locals in regs,slots;tauto|lia]. }
  intros last (mx & -> & next & store & wm & inv).
  assert (errno:rw_cells psegsAUS mx (C.gzc_errno_addrA tp) [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))]).
  { eapply rw_cells_transport;[exact (proj1 er0)|exact store|exact wm|].
    assert (C.gzc_errno_addrA (wz C.gzc_RATPA)+4<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
    rewrite thread;cbn [disjoint_from cells_size csize];intuition lia. }
  pose proof (GzipCopyLoadCellsAU.keep resv D T L R m mx st d lb lib fk ra sp tp fc lo B q p (p+8) 8 self
    (ab3_addr obj) old (DslZlibS.zt_errno (DState.d_t d))) as moved. cbv zeta in moved;rewrite width in moved.
  destruct (moved ltac:(lia) pre (proj1 held) ltac:(unfold q;lia) sl hs extent hstart hhigh ltac:(lia) ltac:(lia) ltac:(lia)
    bstart ohigh apart blk bytes shadow app ltac:(eapply munch_weaken;[|exact store];intros point off;cbn [outside] in *;intuition lia)
    wm inv errno) as (pre1 & pinned & keep & block1 & bytes1 & sh1 & fields). rewrite O.state_same in pre1.
  pose proof (O.push resv D T (D-192) L R st d lb lib fk lo B ra sp tp fc mx q Z.link pre1 ltac:(lia)
    ltac:(unfold q,top;lia) ltac:(unfold q,top;lia) ltac:(change ((top-q) mod 16=0);unfold q;replace (top-(top-192)) with 192 by ring;reflexivity)
    ltac:(vm_compute;reflexivity)) as child.
  destruct (GzipAvailStartAU.facts resv D T L R mx st d lb lib fk ra sp tp fc lo B pre1) as (frame & _).
  destruct (frame 128 q ltac:(lia) ltac:(unfold q,top;lia) ltac:(unfold q,top;lia)
     ltac:(unfold q,top;rewrite Zminus_mod,align;reflexivity)) as (cg & cf).
  assert (q64:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q,top;pose proof geo as (_ & _ & ceiling & _);lia).
  assert (extent_obj:ab3_addr obj+ab3_size obj<=ATOP).
  { pose proof (C.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ hp
      ltac:(apply in_or_app;left;apply in_map,in_or_app;right;exact member)) as end_.
    exact (proj2 (proj2 end_)). }
  exists mx,self,obj,bo,oo,old;split;[reflexivity|]. split;[exact child|]. split;[exact (keep held)|]. split.
  - constructor;rewrite ?q64,?width;first [assumption|change TrampSysStmt2SAU.READ_DEPTH_A with 4144;unfold cap,gz_s32 in *;lia|exists self;auto].
  - split;[exact block1|]. do 4 (split;[eapply fields;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|eassumption]|]).
    exact (conj next (conj bytes1 (conj sh1 (conj width (conj opened (conj mapped (conj allocation (conj window (conj store wm))))))))).
Qed.
End Issue.
