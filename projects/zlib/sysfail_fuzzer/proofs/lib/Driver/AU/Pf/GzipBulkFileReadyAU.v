(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU GzRepsCAU GzLeafStateAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeRepresentationAU GzLoadWalkPfAU GzipBulkFilePathAU GzipBulkFileEntryAU
  GzipBulkFileLoadFileAU GzipBulkFileLoadStopAU GzipBulkFileHandleAU GzipRuntimePinAU GzipAvailFrameAU GzipBulkReadFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64). Local Notation count xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAUS.
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi). Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation strong:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Definition flagged g r er:=GzipBulkFileHandleAU.flags g (if GzipBulkFileLoadStopAU.retry r er then 1 else 0) (if r=?0 then 1 else gz_eof g).

Lemma keep_handle m d lib p g mf sy er r :
  handle m d lib p g -> gz_mode g=GZ_READ ->
  rep mf (table d lib) p (flagged g r er) -> handle mf (GzipAvailFrameAU.state d sy er) lib p (flagged g r er).
Proof.
  intros (old & owned) mode physical. destruct ((proj1 (proj2 old)) mode) as (rh & wq & ui & wb & copy).
  assert (inv:GzReadM.gz_rhinv (flagged g r er)).
  { unfold GzReadM.gz_rhinv in rh |- *. unfold flagged,GzipBulkFileHandleAU.flags.
    destruct rh as (how & buf & have & within & avail & cursor & skip & ag & eof & past & inf & live & want & cap & rest).
    destruct (GzipBulkFileLoadStopAU.retry r er),(r=?0);repeat first [assumption|solve [left;reflexivity]|solve [right;reflexivity]|split]. }
  split;[|exact owned]. split;[exact physical|]. split.
  - intros reading;exact (conj inv (conj wq (conj ui (conj wb copy)))).
  - intros write;change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate.
Qed.
Definition frame p total remain temp base top :=
  GzLoadWalkPfAU.gld_spillAU p (top-108)++GzLoadWalkPfAU.gld_savedAU (wz base) temp (wz (p+16)) (wz 4294967295)
    (wz SHB) (wz (p+8)) (wz (p+72)) (wz (p+120)) (wz remain) (wz (shadow_of p)) (wz total) (wz p) GzipBulkFileEntryAU.link.
Section Ready.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition loaded D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp f fc r got sy er ms :=
  let top:=bv_unsigned sp in let base:=AddrAUS.d_sc_io+offset in let mf:=ms_mem ms in
  (if GzipBulkFileLoadStopAU.reported r er got then GzipBulkFileLoadStopAU.diagnostic p (top-108) base cap (top-240) gp tp f fc mf er ms
    else GzipBulkFilePathAU.progress p base total remain top gp tp temp f fc mf ms) /\
  GzipAvailFrameAU.pre resv D T L R mf st (GzipAvailFrameAU.state d sy er) lb lib fk parent sp tp fc lo B /\ strong mf tp /\
  handle mf (GzipAvailFrameAU.state d sy er) lib p (flagged g r er) /\
  rw_cells img mf (top-108) [C4 (wz (count got))] /\ rw_cells img mf base [CB (length got) (map (Z_to_bv 8) got)] /\
  (exists spare,rw_cells img mf (base+count got) [CB (Z.to_nat (cap-count got)) spare]) /\ count got<=cap /\ 0<=er<2^31 /\
  (GzipBulkFileLoadStopAU.reported r er got=true -> rw_cells img mf (top-368) (frame p total remain temp base top)) /\
  munch (GzipBulkFileLoadFileAU.writes top tp p base cap) m mf /\ wmono img m mf.
Theorem call D T L R m st d lb lib fk lo B p g offset (old:list byte) total remain
    parent sp link gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 f fc r got sy er :
  let top:=bv_unsigned sp in let base:=AddrAUS.d_sc_io+offset in let cap:=count old in
  4512<=D -> 0<=offset -> 0<cap -> offset+cap<=32768 -> gz_mode g=GZ_READ ->
  GzipAvailFrameAU.pre resv D T L R m st d lb lib fk parent sp tp fc lo B -> strong m tp -> handle m d lib p g ->
  rw_cells img m base [CB (length old) old] ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,got,sy,er) ->
  evtF img R (loaded D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp f fc r got sy er)
    (MS (GzipBulkReadFrameAU.registers link (wz (top-240)) gp tp t0 t1 t2 p total remain a0 a1 (wz cap) a3 a4 a5 a6 a7 temp (wz base) t3 t4 t5 t6)
      f (wz (AddrAUS.f_gz_read+744)) fc None m (seg_rom img)).
Proof.
  intros top base cap deep start positive fits reading pre pin hand oldbytes plan.
  pose proof (proj1 (proj1 hand)) as original. pose proof original as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
     (self & hit & addr & size) & cells & _ & _ & _ & _ & ranges & _ & _ & _ & _ & blk).
  pose proof (proj1 (proj1 pre)) as heap. pose proof (CharNativeRepresentationAU.footprint L R (ModelA.psa_m st) m d lb lib fk p g hand heap) as cover.
  assert (owned:In self lib) by (eapply bmapA_In;exact hit).
  assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (GzCallInstSAU.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed) as lower.
  pose proof (GzCallInstSAU.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed) as (_ & _ & upper).
  change (AddrAUS.img_hi<=ab3_addr self) in lower. change (ab3_addr self+ab3_size self<=ATOP) in upper.
  assert (fd:rw_cells img m (p+28) [C4 (wz (gz_fd g))]) by (exact (GzqRepCellsP.rw_cells_slice img m p _ 5 1 cells)).
  assert (retry:rw_cells img m (p+76) [C4 (wz (gz_again g))]) by (exact (GzqRepCellsP.rw_cells_slice img m p _ 14 1 cells)).
  pose proof (GzqRepCellsP.rw_cells_slice img m p _ 16 1 cells) as endcell.
  change (rw_cells img m (p+88) [C4 (wz (GzStateP.pick (gz_mode g=?GZ_READ) (gz_eof g) ef))]) in endcell.
  rewrite reading,Z.eqb_refl in endcell. destruct ranges as (_ & _ & _ & fd32 & _ & _ & _ & _ & _ & _ & _ & eof32 & _).
  eapply evtF_mono;[eapply (GzipBulkFilePathAU.call resv D T L R m st d lb lib fk lo B p (gz_fd g) (gz_again g) (gz_eof g) self offset old total remain
    parent sp link gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 f fc r got sy er);first [eassumption|lia]|].
  intros last (mf & spare & route & after & pinf & blkf & countf & agf & eoff & prefix & suffix & shadow & used & _ & errange & inner & changes & mono).
  assert (actual:ms_mem last=mf).
  { destruct (GzipBulkFileLoadStopAU.reported r er got);destruct route as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ->);reflexivity. }
  unfold loaded;cbv zeta;rewrite actual. split;[exact route|]. split;[exact after|]. split;[exact pinf|]. split.
  - eapply keep_handle;[exact hand|exact reading|]. unfold flagged. eapply (GzipBulkFileHandleAU.represented resv D T L R m mf st d lb lib fk parent sp tp fc lo B p g offset cap
      (if GzipBulkFileLoadStopAU.retry r er then 1 else 0) (if r=?0 then 1 else gz_eof g));first [eassumption|lia|idtac].
    + unfold gz_s32;destruct (GzipBulkFileLoadStopAU.retry r er);lia.
    + destruct (r=?0);[unfold gz_s32;lia|exact eof32].
  - split;[exact countf|]. split;[exact prefix|]. split;[exists spare;exact suffix|]. split;[exact used|]. split;[exact errange|].
    split;[replace (bv_unsigned sp-368) with (bv_unsigned sp-240-128) by ring;exact inner|exact (conj changes mono)].
Qed.
End Ready.
