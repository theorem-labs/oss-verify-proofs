(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP TrampSysStmt Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzReadSAU GzRepsCAU GzWriteSAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipBulkReadFrameAU GzipBulkFileFrameAU
  GzipReadBufferPostAU GzipBulkFileLoadRunAU GzipBulkFileLoadFileAU GzipBulkFileReadyAU GzipRuntimePinAU GzipAvailCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module File:=GzipBulkFileLoadFileAU. Module Reg:=GzipBulkReadFrameAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io.
Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation window d lib p g n:=(fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Lemma frame top p tp m mf offset cap junk old count saved :
  let q:=top-240 in let dst:=io+offset in
  0<=offset -> 0<=cap -> offset+cap<=32768 -> p+248<=q -> io+32768<=q ->
  TrampSysStmt.SYS_END AddrAUS.d_fabsent<=q -> errno_addr tp+4<=q ->
  rw_cells img m q (Reg.fixed p++CB 4 junk::C4 old::saved) ->
  munch (File.writes top tp p dst cap) m mf -> wmono img m mf -> rw_cells img mf (top-108) [C4 count] ->
  rw_cells img mf q (Reg.fixed p++CB 4 junk::C4 count::saved).
Proof.
  intros q dst offset0 cap0 fits fields static sys errno before writes mono amount.
  set (front:=Reg.fixed p++[CB 4 junk]).
  change (rw_cells img m q (front++[C4 old]++saved)) in before.
  change (rw_cells img mf q (front++[C4 count]++saved)).
  pose proof (GzUngetcFrameA.gzua_cells_drop img m q front ([C4 old]++saved) before) as tail.
  change (rw_cells img m (q+132) ([C4 old]++saved)) in tail.
  apply (GzipAvailCellsAU.join _ q _ (top-108));[| |unfold q,front,Reg.fixed;cbn;lia].
  - eapply rw_cells_transport;[eapply GzUngetcFrameA.gzua_cells_take;exact before|exact writes|exact mono|].
    change (disjoint_from (File.writes top tp p dst cap) q 132);unfold File.writes,GzipBulkFileLoadRunAU.writes,F.writes,TrampSysStmt.errno_ivl;cbn [disjoint_from].
    unfold q,dst in *;intuition lia.
  - apply (GzipAvailCellsAU.join _ (top-108) _ (q+132+4));[exact amount| |unfold q;cbn;lia].
    eapply rw_cells_transport;[exact (GzUngetcFrameA.gzua_cells_drop img m (q+132) [C4 old] saved tail)|exact writes|exact mono|].
    unfold File.writes,GzipBulkFileLoadRunAU.writes,F.writes,TrampSysStmt.errno_ivl;cbn [disjoint_from].
    unfold q,dst in *;intuition lia.
Qed.

Theorem loaded {rc:runConstT} resv D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp fr fc r bytes sy er ms n acc :
  let top:=bv_unsigned sp in let mf:=ms_mem ms in
  4512<=D -> 0<=offset -> offset=len acc -> cap=n-offset -> n<=32768 -> 0<=cap ->
  F.pre resv D T L R m st d lb lib fk parent sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  GzReadSAU.buf_bytesA io acc m ->
  GzipBulkFileReadyAU.loaded resv D T L R m st d lb lib fk lo B p g offset cap total remain parent sp gp tp temp fr fc r bytes sy er ms ->
  F.post D sp tp L R lb lib fk (window d lib p g n) lo m st (F.state d sy er) mf lib fc B R /\
  GzReadSAU.buf_bytesA io (acc++bytes) mf /\
  (exists suffix,rw_cells img mf (io+len (acc++bytes)) [CB (Z.to_nat (n-len (acc++bytes))) suffix]).
Proof.
  intros top mf deep start offset_eq length_eq width remaining pre pinned hand0 prefix
     (_ & after & pinned1 & held1 & count & data & (spare & tail) & bound & _ & _ & writes & mono).
  fold mf in after,pinned1,held1,count,data,tail,writes,mono. pose proof pre as [(hp & _ & _ & _ & _ & sys & _ & _ & floor0 & valid & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor);change (lo<=top-D) in floor.
  change (ATOP+4096<=lo) in floor0. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  pose proof (proj1 (proj1 hand0)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    (self & hit & addr & size) & _).
  assert (member:In self lib) by (eapply bmapA_In;exact hit).
  assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (C.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ hp listed) as above;change (AddrAUS.img_hi<=ab3_addr self) in above.
  pose proof (C.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ hp listed) as (_ & _ & below);change (ab3_addr self+ab3_size self<=ATOP) in below.
  assert (fixed:io+32768<=TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent<=io)
    by (first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]).
  assert (places:io+32768<=AddrAUS.img_hi /\ (io+32768<=errno_addr (wz C.gzc_RATPA) \/ errno_addr (wz C.gzc_RATPA)+4<=io))
    by (split;[apply Z.leb_le;reflexivity|first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity]]).
  assert (combined:munch ((io,io+n)::F.writes (top-4512) top tp (p+76) 16) m mf).
  { eapply munch_weaken;[|exact writes]. intros a away;unfold File.writes,GzipBulkFileLoadRunAU.writes,F.writes in *;cbn [outside] in *;intuition lia. }
  destruct (GzipReadBufferPostAU.split_writes _ _ _ _ combined mono) as (copied & rest & mono0 & mono1).
  set (mp:=GzipReadBufferPostAU.copied n m mf) in *.
  pose proof after as [(_ & _ & _ & _ & _ & sys1 & errno1 & _ & _ & valid1 & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys1) as (system & stack & _).
  assert (midvalid:mem_inv img mp) by (apply stage_siteSA_io_proof.split_mem_invA;assumption).
  destruct (GzipBulkFileFrameAU.buffer resv D T L R m mp st d lb lib fk parent sp tp fc lo B n
     ltac:(lia) ltac:(lia) pre (proj1 pinned) copied mono0 midvalid) as (midpre & _).
  pose proof (F.restore resv D T L R mp mf st d lb lib fk parent sp tp fc lo B (top-4512) top (p+76) 16 self sy er
    midpre member ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) rest mono1 valid1 stack system (proj1 errno1)) as physical.
  assert (wide:F.post D sp tp L R lb lib fk (window d lib p g n) lo mp st (F.state d sy er) mf lib fc B R).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact physical|intros a within;change (p+76<=a<p+76+16) in within;left;left;lia]. }
  split.
  - destruct wide as [(pk & mi & stk0 & aux & heap & mapped & same & remainder) ext].
    split;[|exact ext]. do 6 (split;[assumption|]). split;[|exact remainder].
    intros a range client outside. destruct (same a range client outside) as [unchanged _].
    split;[rewrite unchanged;apply stage_siteSA_io_proof.splitmA_out;rewrite wa_unsigned by lia;intro inbuf;apply outside;left;now right|apply mono].
  - rewrite length_app,Nat2Z.inj_add,<-offset_eq. split.
    + unfold GzReadSAU.buf_bytesA. rewrite map_app,length_app. apply stage_siteSA_io_proof.rw_cells_CB_appA.
      * eapply rw_cells_transport;[exact prefix|exact writes|exact mono|].
        unfold File.writes,GzipBulkFileLoadRunAU.writes,F.writes,TrampSysStmt.errno_ivl;rewrite thread;cbn [disjoint_from cells_size csize];
          rewrite Nat.add_0_r,<-offset_eq;unfold ATOP_MIN in *;intuition lia.
      * now rewrite <-offset_eq.
    + exists spare;replace (io+(offset+len bytes)) with (io+offset+len bytes) by ring.
      replace (n-(offset+len bytes)) with (cap-len bytes) by lia;exact tail.
Qed.
