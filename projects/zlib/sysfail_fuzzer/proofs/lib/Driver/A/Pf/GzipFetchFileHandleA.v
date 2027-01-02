(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame Arr ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadSmallCopyModel GzReadM GzReadRunPf GzBoundS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchCopyModelP GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdXRepU GzLoadXhPfU GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA GzWriteSA GzStateA
  GzStateRebuildA GzStateKeepA GzRepsCA GzRepsCKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileCallerA GzipFetchFileObjectA GzipFetchFileFiledA
  GzipUngetcHandleA GzipReadFileHandleA GzipReadFileStartFrameA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module Call := GzipFetchFileCallerA.
Module Filed := GzipFetchFileFiledA.
Module Model := GzipReadSmallCopyModel.
Local Notation thread := (Z_to_bv 64 C.gzc_RATPA).
Local Notation wz := (Z_to_bv 64).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation octets bs := (map (Z_to_bv 8) bs).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).

Lemma as_fetched_with_eof incoming g bo oo bytes r :
  gz_eof g=incoming -> Filed.filed g bo oo bytes (if r<?0 then 1 else 0) (if r=?0 then 1 else incoming)=
    GzipReadSmallCopyModel.fetched g bo oo r bytes.
Proof.
  unfold Filed.filed,GzipReadSmallCopyModel.fetched. intros eof. destruct (r<?0) eqn:neg.
  - assert ((r=?0)=false) by (apply Z.eqb_neq;apply Z.ltb_lt in neg;lia). rewrite H. destruct g;cbn in eof;subst incoming;reflexivity.
  - destruct (r=?0);destruct g;cbn in eof;subst incoming;reflexivity.
Qed.

Definition as_fetched := as_fetched_with_eof 0.

Local Lemma ranges g bo oo bytes ag ef :
  gz_ranges g -> gz_out g=Some (bo,oo) -> gz_have g=0 -> GzipReadFileHandleA.room g (count bytes) ->
  count bytes<2^32 -> gz_s32 ag -> gz_s32 ef -> Forall (fun b=>0<=b<256) bytes -> gz_ranges (Filed.filed g bo oo bytes ag ef).
Proof.
  intros ranges opened empty room count_ok again eof valid.
  pose proof ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    (path & msg & input & out) & (lowpos & highpos)).
  rewrite opened in out.
  assert (filled:Forall (fun b=>0<=b<256) (GzReadM.write_at oo 0 bytes)) by (apply GzReadRunPf.write_at_Forall;assumption).
  assert (unsigned:gz_u32 (count bytes)) by (unfold gz_u32;lia).
  assert (pos:gz_posbound (Filed.filed g bo oo bytes ag ef)).
  { change ((0<=gz_skip g /\ 0<=gz_pos g+count bytes) /\ gz_pos g+gz_skip g+count bytes<=GZ_OFF_MAX).
    unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in room;rewrite empty in lowpos,room;lia. }
  clear -ranges unsigned again eof path msg input filled pos.
  unfold gz_ranges,gz_bytes_ok in ranges |- *. cbn -[gz_u32 gz_s32 gz_s64 gz_posbound GzReadM.write_at] in *;tauto.
Qed.

Definition flags_ok ag ev := (ag=0 /\ ev=0) \/ (ag=1 /\ ev=0) \/ (ag=0 /\ ev=1).

 
Definition end_flags g ag ev := ((ag=0 \/ ag=1) /\ ev=gz_eof g) \/ (ag=0 /\ ev=1).

Local Lemma read_inv g bo oo bytes ag ev :
  end_flags g ag ev -> gz_have g=0 -> gz_out g=Some (bo,oo) -> count bytes<=2*gz_size g ->
  GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (Filed.filed g bo oo bytes ag ev).
Proof.
  intros flags empty opened used rh. unfold Filed.filed.
  apply GzFetchCopyModelP.cm_rhinv_copy_out;[|exact opened|reflexivity|exact used].
  assert (endtag:exists i,gz_set_eof ev (gz_set_again ag (gz_set_next 0 g))=
    GzLdXRepU.xend i (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)).
  { destruct flags as [[[-> | ->] ->] | [-> ->]];
      [exists 0%nat | exists 1%nat | exists 2%nat];destruct g;reflexivity. }
  destruct endtag as [i ->]. exact (GzLoadXhPfU.rhinv_xend_xfer g i rh empty).
Qed.

Local Lemma ordinary_flags r : flags_ok (if r<?0 then 1 else 0) (if r=?0 then 1 else 0).
Proof. unfold flags_ok;destruct (Z.ltb_spec r 0),(Z.eqb_spec r 0);intuition lia. Qed.

Theorem represented_end_flags {rc:runConstT} L R st d lb lib fk m final SP p g bo oo obj bytes ag ev spare :
  let out:=ab3_addr obj in let cap:=2*gz_size g in
  end_flags g ag ev -> gz_mode g=GZ_READ -> gz_have g=0 -> 0<cap -> ATOP<=SP-4624 ->
  GzipReadFileHandleA.room g (count bytes) -> Forall (fun b=>0<=b<256) bytes ->
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  gz_out g=Some (bo,oo) -> lm d lib bo=Some obj -> gz_blkA final p -> count bytes<=cap ->
  rw_cells psegsAS final p [c4 (count bytes)] -> rw_cells psegsAS final (p+8) [c8 out] ->
  rw_cells psegsAS final (p+76) [c4 ag] -> rw_cells psegsAS final (p+88) [c4 ev] ->
  rw_cells psegsAS final out [CB (length bytes) (octets bytes)] ->
  rw_cells psegsAS final (out+count bytes) [CB (Z.to_nat (cap-count bytes)) spare] -> GzStateA.blk_shA final out cap ->
  munch (Call.writes SP thread p out cap) m final -> wmono psegsAS m final -> handle final d lib p (Filed.filed g bo oo bytes ag ev).
Proof.
  intros out cap flags mode empty capacity floor room valid heap hand opened known blk used c0 c8 c76 c88 filled tail shade changes wm.
  destruct (GzipFetchFileObjectA.inputs L R st d lb lib fk m p g mode capacity hand heap)
    as (self & o & b & data & original & nx0 & alloc & out0 & map0 & osize & limit & selfhigh & outhigh & footprint & separate & bounds & _).
  rewrite opened in out0;injection out0 as <- <-. rewrite known in map0;injection map0 as <-.
  fold cap in limit,osize,alloc,outhigh,separate. fold out in outhigh,separate. pose proof alloc as (_ & _ & _ & _ & extent & lower & outlower & apart_out).
  fold out in apart_out,outlower. set (h:=Filed.filed g bo oo bytes ag ev). fold h.
  destruct hand as [[rep [reading _]] blocks].
  pose proof rep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    selfblock & cells & l1 & l2 & l3 & l4 & prior_ranges & before & bufs & modes & apart & _).
  assert (active:gz_bufs g=true) by (unfold gz_bufs;rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(unfold cap in capacity;lia));reflexivity).
  pose proof before as (_ & _ & _ & _ & buffers & _).
  pose proof (proj2 (buffers active)) as oldout;rewrite opened in oldout. destruct oldout as [(k & found & addr & _) _].
  rewrite known in found;injection found as <-;change (out=oa) in addr;subst oa.
  assert (fixed:high<=AddrAS.img_hi /\ errno_addr thread+4<=AddrAS.img_hi /\ 0<AddrAS.img_hi /\ AddrAS.img_hi<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  pose proof (@ATOP_lo rc) as atop0. pose proof (@ATOP_hi rc) as atop1.
  assert (agree:forall a,p<=a<p+248 -> ~(p<=a<p+4 \/ p+8<=a<p+16 \/ p+76<=a<p+80 \/ p+88<=a<p+92) ->
    final (wa a)=m (wa a)).
  { intros a at_self off. apply changes. rewrite wa_unsigned by (unfold ATOP_MAX in *;lia).
    clear -at_self off apart_out floor selfhigh fixed lower. unfold Call.writes,Call.fields,P.errno_ivl;cbn [app outside fst snd];intuition lia. }
  assert (shadow:forall a,0<=a<=ATOP -> final (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a bound. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,HIGHMEM_LO,SHB,ATOP_MAX in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply changes;rewrite wa_unsigned by (unfold HIGHMEM_LO,SHB in band;lia).
    pose proof (proj2 shade) as output_mem;pose proof (proj2 (proj2 blk)) as handle_mem.
    clear -band fixed floor handle_mem output_mem atop0. unfold Call.writes,Call.fields,P.errno_ivl;cbn [app outside fst snd];
      unfold amem_rng,HIGHMEM_LO,ATOP_MIN in *;intuition lia. }
  assert (rest:GzStateA.gzrestA gd gi final (lm d lib) p (gz_set_out None g) pa ma ia out).
  { eapply GzStateRebuildA.gzrestA_munch_fp.
    - apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
    - apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
    - destruct before as (path & content & path_sh & msg & buf & stream).
      split;[exact path|]. split;[exact content|]. split;[exact path_sh|]. split;[exact msg|].
      split;[intro allocated;exact (conj (proj1 (buf allocated)) I)|exact stream].
    - intros id k member mapped;apply (apart id k);[apply GzipUngetcHandleA.other_blocks;exact member|exact mapped].
    - exact wm.
    - split;[|split].
      + intros a [at_self|(id & k & member & mapped & at_block)] off.
        * apply agree;[exact at_self|unfold gz_state_w in off;intuition lia].
        * pose proof (GzipUngetcHandleA.other_blocks _ _ member) as included.
          pose proof (bounds _ _ included mapped) as limits. pose proof (apart _ _ included mapped) as away.
          pose proof (separate _ _ _ member mapped at_block) as away_out.
          apply changes. rewrite wa_unsigned by (unfold ATOP_MAX in *;lia).
          clear -at_block limits floor fixed away away_out. unfold Call.writes,Call.fields,P.errno_ivl;cbn [app outside fst snd];intuition lia.
      + intros a [at_self|(id & k & member & mapped & at_block)];apply shadow;[lia|].
        pose proof (bounds _ _ (GzipUngetcHandleA.other_blocks _ _ member) mapped);lia.
      + intros id k member mapped;apply shadow;pose proof (bounds _ _ (GzipUngetcHandleA.other_blocks _ _ member) mapped);lia. }
  assert (same_blocks:gz_blks h=gz_blks g).
  { unfold h,Filed.filed;erewrite GzFetchCopyModelP.cm_blks;[reflexivity|exact opened]. }
  assert (finalout:GzStateA.buf_okA final (lm d lib) (gz_out h) out (fst (gz_out_live h)) (snd (gz_out_live h))).
  { apply (Filed.output final (lm d lib) g bo oo bytes ag ev obj spare).
    - exact mode.
    - exact known.
    - rewrite osize;exact extent.
    - rewrite osize;exact used.
    - exact filled.
    - rewrite osize;exact tail.
    - rewrite osize;exact shade. }
  assert (finalranges:gz_ranges h).
  { pose proof prior_ranges as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & eof_range & _).
    eapply ranges;first [eassumption|lia|clear -flags eof_range;unfold end_flags,gz_s32 in *;intuition lia]. }
  split;[split;[|split]|].
  - exists pa,ma,ia,out,out,st0,jk,hw,ef,rs,fn,ni,no,ao,pad1,pad2,zr1,zr2.
    split;[exact selfblock|]. split;[eapply Filed.fields;first [eassumption|exact cells]|].
    split;[exact l1|]. split;[exact l2|]. split;[exact l3|]. split;[exact l4|]. split;[exact finalranges|].
    split.
    + destruct rest as (path & content & path_sh & msg & buf & stream). split;[exact path|]. split;[exact content|].
      split;[exact path_sh|]. split;[exact msg|]. split;[intros _;exact (conj (proj1 (buf active)) finalout)|exact stream].
    + split;[intro inactive;change (gz_bufs g=false) in inactive;congruence|]. split;[now left|]. split;[unfold gz_apartA,gz_ownedA in *;now rewrite same_blocks|exact blk].
  - intros _. destruct (reading mode) as (rh & wq & ui & wb & ai).
    split;[apply read_inv;assumption|exact (conj wq (conj ui (conj wb ai)))].
  - intro writing;change (gz_mode g=GZ_WRITE) in writing;rewrite mode in writing;discriminate.
  - unfold gz_in_heapA in *;now rewrite same_blocks.
Qed.

Theorem represented_fields {rc:runConstT} L R st d lb lib fk m final SP p g bo oo obj bytes ag ev spare :
  let out:=ab3_addr obj in let cap:=2*gz_size g in
  flags_ok ag ev -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=0 -> 0<cap -> ATOP<=SP-4624 ->
  GzipReadFileHandleA.room g (count bytes) -> Forall (fun b=>0<=b<256) bytes ->
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  gz_out g=Some (bo,oo) -> lm d lib bo=Some obj -> gz_blkA final p -> count bytes<=cap ->
  rw_cells psegsAS final p [c4 (count bytes)] -> rw_cells psegsAS final (p+8) [c8 out] ->
  rw_cells psegsAS final (p+76) [c4 ag] -> rw_cells psegsAS final (p+88) [c4 ev] ->
  rw_cells psegsAS final out [CB (length bytes) (octets bytes)] ->
  rw_cells psegsAS final (out+count bytes) [CB (Z.to_nat (cap-count bytes)) spare] -> GzStateA.blk_shA final out cap ->
  munch (Call.writes SP thread p out cap) m final -> wmono psegsAS m final -> handle final d lib p (Filed.filed g bo oo bytes ag ev).
Proof.
  intros out cap flags mode empty eof.
  assert (transition:end_flags g ag ev) by (unfold end_flags,flags_ok in *;rewrite eof;intuition congruence).
  exact (represented_end_flags L R st d lb lib fk m final SP p g bo oo obj bytes ag ev spare transition mode empty).
Qed.

Theorem represented {rc:runConstT} L R st d lb lib fk m final SP p g bo oo obj bytes r spare :
  let out:=ab3_addr obj in let cap:=2*gz_size g in
  gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=0 -> 0<cap -> ATOP<=SP-4624 ->
  GzipReadFileHandleA.room g (count bytes) -> Forall (fun b=>0<=b<256) bytes ->
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  gz_out g=Some (bo,oo) -> lm d lib bo=Some obj -> gz_blkA final p -> count bytes<=cap ->
  rw_cells psegsAS final p [c4 (count bytes)] -> rw_cells psegsAS final (p+8) [c8 out] ->
  rw_cells psegsAS final (p+76) [c4 (if r<?0 then 1 else 0)] -> rw_cells psegsAS final (p+88) [c4 (if r=?0 then 1 else 0)] ->
  rw_cells psegsAS final out [CB (length bytes) (octets bytes)] ->
  rw_cells psegsAS final (out+count bytes) [CB (Z.to_nat (cap-count bytes)) spare] -> GzStateA.blk_shA final out cap ->
  munch (Call.writes SP thread p out cap) m final -> wmono psegsAS m final -> handle final d lib p (Model.fetched g bo oo r bytes).
Proof.
  intros out cap mode empty eof capacity floor room valid heap hand opened known blk used c0 c8 c76 c88 filled tail shade changes wm.
  rewrite <- as_fetched by exact eof.
  eapply represented_fields;first [apply ordinary_flags|eassumption].
Qed.

Theorem represented_with_eof {rc:runConstT} incoming L R st d lb lib fk m final SP p g bo oo obj bytes r spare :
  let out:=ab3_addr obj in let cap:=2*gz_size g in
  gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=incoming -> 0<cap -> ATOP<=SP-4624 ->
  GzipReadFileHandleA.room g (count bytes) -> Forall (fun b=>0<=b<256) bytes ->
  AMalloc_iface.AHEAP AInstanceFSA.AI_SA L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  gz_out g=Some (bo,oo) -> lm d lib bo=Some obj -> gz_blkA final p -> count bytes<=cap ->
  rw_cells psegsAS final p [c4 (count bytes)] -> rw_cells psegsAS final (p+8) [c8 out] ->
  rw_cells psegsAS final (p+76) [c4 (if r<?0 then 1 else 0)] -> rw_cells psegsAS final (p+88) [c4 (if r=?0 then 1 else incoming)] ->
  rw_cells psegsAS final out [CB (length bytes) (octets bytes)] ->
  rw_cells psegsAS final (out+count bytes) [CB (Z.to_nat (cap-count bytes)) spare] -> GzStateA.blk_shA final out cap ->
  munch (Call.writes SP thread p out cap) m final -> wmono psegsAS m final -> handle final d lib p (Model.fetched g bo oo r bytes).
Proof.
  intros out cap mode empty eof capacity floor room valid heap hand opened known blk used c0 c8 c76 c88 filled tail shade changes wm.
  rewrite <-(as_fetched_with_eof incoming g bo oo bytes r eof).
  eapply represented_end_flags;first [eassumption|idtac].
  unfold end_flags. destruct (Z.eqb_spec r 0) as [->|nonzero];[right;split;reflexivity|].
  left;split;[destruct (r<?0);auto|symmetry;exact eof].
Qed.

 
Theorem from_read {rc:runConstT} resv D T L R st d lb lib fk m final p g bo oo obj bytes r ag ev next errno spare
    ra sp tp fc lo B len :
  let out:=ab3_addr obj in let cap:=2*gz_size g in let SP:=bv_unsigned sp in
  flags_ok ag ev -> 4624<=D -> 0<len<cap -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=0 ->
  GzipReadFileHandleA.room g (len+131072) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,next,errno) ->
  GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gz_out g=Some (bo,oo) -> lm d lib bo=Some obj -> gz_blkA final p -> count bytes<=cap ->
  rw_cells psegsAS final p [c4 (count bytes)] -> rw_cells psegsAS final (p+8) [c8 out] ->
  rw_cells psegsAS final (p+76) [c4 ag] -> rw_cells psegsAS final (p+88) [c4 ev] ->
  rw_cells psegsAS final out [CB (length bytes) (octets bytes)] ->
  rw_cells psegsAS final (out+count bytes) [CB (Z.to_nat (cap-count bytes)) spare] -> GzStateA.blk_shA final out cap ->
  munch (Call.writes SP tp p out cap) m final -> wmono psegsAS m final ->
  handle final (GzipReadFileFrameA.state d next errno) lib p (Filed.filed g bo oo bytes ag ev).
Proof.
  intros out cap SP flags deep width mode empty eof space trace pre hand opened mapped block used c0 c8 c76 c88 filled tail sh changes wm.
  pose proof pre as [(heap & _ & _ & _ & _ & sys & _ & _ & high & _) (thread_ok & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (system & _ & floor);fold SP in floor.
  pose proof (SysCellsP.sys_cells_wf _ _ _ _ system) as wf.
  pose proof (GzLdBytesU.load_pure_bytes_wf (S (Z.to_nat cap)) _ 0 (gz_fd g) cap wf) as valid.
  rewrite <- Filed.load_bytes,trace in valid.
  pose proof (GzReadM.gz_rhinv_want _ (proj1 ((proj1 (proj2 (proj1 hand))) mode))) as bounds.
  assert (room:GzipReadFileHandleA.room g (count bytes))
    by (clear -space width bounds used;unfold GzipReadFileHandleA.room,cap in *;lia).
  change (ATOP+4096<=lo) in high. rewrite thread_ok in changes.
  eapply (represented_fields L R st d lb lib fk m final SP p g bo oo obj bytes ag ev spare);first [eassumption|lia].
Qed.

Theorem from_return {rc:runConstT} resv D T L R st d lb lib fk m final p g bo oo obj bytes r next errno spare
    ra sp tp fc lo B len :
  let out:=ab3_addr obj in let cap:=2*gz_size g in let SP:=bv_unsigned sp in
  4624<=D -> 0<len<cap -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=0 ->
  GzipReadFileHandleA.room g (len+131072) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,next,errno) ->
  GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  gz_out g=Some (bo,oo) -> lm d lib bo=Some obj -> gz_blkA final p -> count bytes<=cap ->
  rw_cells psegsAS final p [c4 (count bytes)] -> rw_cells psegsAS final (p+8) [c8 out] ->
  rw_cells psegsAS final (p+76) [c4 (if r<?0 then 1 else 0)] -> rw_cells psegsAS final (p+88) [c4 (if r=?0 then 1 else 0)] ->
  rw_cells psegsAS final out [CB (length bytes) (octets bytes)] ->
  rw_cells psegsAS final (out+count bytes) [CB (Z.to_nat (cap-count bytes)) spare] -> GzStateA.blk_shA final out cap ->
  munch (Call.writes SP tp p out cap) m final -> wmono psegsAS m final ->
  handle final (GzipReadFileFrameA.state d next errno) lib p (Model.fetched g bo oo r bytes).
Proof.
  intros out cap SP deep width mode empty eof space trace pre hand opened mapped block used c0 c8 c76 c88 filled tail sh changes wm.
  rewrite <- as_fetched by exact eof.
  eapply (from_read resv D T L R st d lb lib fk m final p g bo oo obj bytes r _ _ next errno spare ra sp tp fc lo B len);
    first [apply ordinary_flags|eassumption].
Qed.
