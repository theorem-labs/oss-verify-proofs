(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileEntryAU GzipBulkFileLoadFileAU BufferSourceAU
  GzipBulkReadFrameAU GzipBulkFileTurnsAU GzipBulkFileLoadStopAU GzipAvailFrameAU GzipAvailStartAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Z:=GzipBulkFileEntryAU. Module F:=GzipAvailFrameAU. Module BFrame:=GzipBulkReadFrameAU.
Module C:=GzCallInstSAU. Module File:=GzipBulkFileLoadFileAU. Module Stop:=GzipBulkFileLoadStopAU.
Module Loop:=GzipBulkFileTurnsAU. Local Notation wz:=(Z_to_bv 64). Local Notation count xs:=(Z.of_nat (length xs)).
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Definition progress p dst total remain top gp tp temp f fc m ms :=
  exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms=MS (BFrame.registers Z.link (wz (top-240)) gp tp t0 t1 t2 p total remain (wz 0) a1 a2 a3 a4 a5 a6 a7 temp (wz dst) t3 t4 t5 t6)
      f (wz (AddrAUS.f_gz_read+544)) fc None m (seg_rom psegsAUS).

Section Path.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem call D T L R m st d lb lib fk lo B p fd ag ef self offset (old:list byte) total remain
    parent sp link gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 f fc r got sy er :
  let top:=bv_unsigned sp in let inner:=top-240 in let H:=top-108 in let base:=AddrAUS.d_sc_io+offset in let cap:=count old in
  4512<=D -> 0<=offset -> 0<cap -> offset+cap<=32768 -> In self lib -> ab3_addr self=p -> 248<=ab3_size self ->
  AddrAUS.img_hi<=p -> p+248<=ATOP -> -2^31<=fd<2^31 -> gz_fpA R p ->
  F.pre resv D T L R m st d lb lib fk parent sp tp fc lo B -> pin m tp ->
  gz_blkA m p -> rw_cells psegsAUS m (p+28) [C4 (wz fd)] -> rw_cells psegsAUS m (p+76) [C4 (wz ag)] ->
  rw_cells psegsAUS m (p+88) [C4 (wz ef)] -> rw_cells psegsAUS m base [CB (length old) old] ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) fd cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,got,sy,er) ->
  evtF psegsAUS R (fun last=>exists mx spare,
    (if Stop.reported r er got then Stop.diagnostic p H base cap inner gp tp f fc mx er last
     else progress p base total remain top gp tp temp f fc mx last) /\
    F.pre resv D T L R mx st (F.state d sy er) lb lib fk parent sp tp fc lo B /\ pin mx tp /\ gz_blkA mx p /\
    rw_cells psegsAUS mx H [C4 (wz (count got))] /\
    rw_cells psegsAUS mx (p+76) [C4 (wz (if Stop.retry r er then 1 else 0))] /\
    rw_cells psegsAUS mx (p+88) [C4 (wz (if r=?0 then 1 else ef))] /\
    rw_cells psegsAUS mx base [CB (length got) (map (Z_to_bv 8) got)] /\
    rw_cells psegsAUS mx (base+count got) [CB (Z.to_nat (cap-count got)) spare] /\
    shz psegsAUS mx base cap /\ count got<=cap /\ -1<=r /\ 0<=er<2^31 /\
    (Stop.reported r er got=true -> rw_cells psegsAUS mx (inner-128) (GzLoadWalkPfAU.gld_spillAU p H++
      GzLoadWalkPfAU.gld_savedAU (wz base) temp (wz (p+16)) (wz 4294967295) (wz SHB) (wz (p+8)) (wz (p+72))
      (wz (p+120)) (wz remain) (wz (shadow_of p)) (wz total) (wz p) Z.link)) /\
    munch (File.writes top tp p base cap) m mx /\ wmono psegsAUS m mx)
    (MS (BFrame.registers link (wz inner) gp tp t0 t1 t2 p total remain a0 a1 (wz cap) a3 a4 a5 a6 a7 temp (wz base) t3 t4 t5 t6)
      f (wz (AddrAUS.f_gz_read+744)) fc None m (seg_rom psegsAUS)).
Proof.
  intros top inner H base cap deep start positive span owned address size lower upper fd32 cover pre pinned blk file retry eof data plan.
  pose proof pre as [(_ & _ & _ & _ & bound & sys0 & _ & _ & floor & _ & _ & glob & _ & _ & (_ & _ & img & shadow) & _)
    (_ & align & _ & _ & limit & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0) as (_ & _ & space).
  change (ATOP+4096<=lo) in floor. change (lo<=top-D) in space. pose proof (@ATOP_lo rc).
  destruct (GzipAvailStartAU.facts resv D T L R m st d lb lib fk parent sp tp fc lo B pre) as (places & _ & _ & _ & _ & local).
  destruct (places 240 top ltac:(lia) ltac:(unfold top;lia) (Z.le_refl _) align) as (geo & fp).
  destruct (places 128 inner ltac:(lia) ltac:(unfold inner,top;lia) ltac:(unfold inner,top;lia)
    ltac:(unfold inner,top;rewrite Zminus_mod,align;reflexivity)) as (inside & range).
  destruct (local H ltac:(unfold H;lia) ltac:(unfold H;lia)) as (countfp & countshadow).
  destruct (BufferSourceAU.image_geometry_at false R m offset cap start positive ltac:(change (offset+cap<=32769);lia) img shadow glob)
    as (clean & (addressable & _) & _).
  assert (image:AddrAUS.d_sc_io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (area:Loop.area D R lo p fd 0 offset old sp) .
  { constructor;try assumption;try fold cap base top inner H;try lia;try (right;lia);try (change (4512<=D);lia).
    left;unfold base. assert (0<AddrAUS.d_sc_io /\ AddrAUS.d_sc_io+32768<=SHB) by (split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity);lia. }
  eapply evtF_cut;[eapply Z.call;[exact geo|exact fp]|]. intros child ->.
  unfold Z.count_address. replace (top-240+132) with H by (unfold H;ring).
  eapply evtF_cut;[eapply File.run;first [exact area|eassumption]|].
  intros last (mx & spare & route & context). destruct (Stop.reported r er got) eqn:stopped.
  - apply evtF_done. exists mx,spare. exact (conj route context).
  - destruct route as (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & -> & _).
    eapply evtF_mono;[eapply Z.progress;[exact geo|exact fp]|].
    intros last ->. exists mx,spare. split;[do 14 eexists;reflexivity|exact context].
Qed.
End Path.
