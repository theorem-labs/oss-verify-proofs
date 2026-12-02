(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk Frame ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadFileEofModel GzReadRun GzReadM GzGrowS_proof
  GzBoundS GzReadFacts DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP GzUngetcInvP GzLoadKitP GzReadCopyDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA GzReadSAW2 GzStateA
  GzStateRebuildA GzStateKeepA GzRepsCA GzRepsCKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadReadWS.
Module C := GzCallInstSA.
Module Sys := TrampSysStmt.
Module S := GzReadSAW2.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rep := (GzStateA.gzrepA gd gi).
Local Notation advance := GzipReadFileModel.advance.
Local Notation changed := GzipReadFileFrameA.state.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Definition writes floor top n p := [(floor,top);(Sys.PLAN_TAB AddrAS.d_fabsent,Sys.SYS_END AddrAS.d_fabsent);
    (io,io+n);Sys.errno_ivl thread;(p+16,p+24)].

Definition eof_writes floor top n p := [(io,io+n);(floor,top);(Sys.PLAN_TAB AddrAS.d_fabsent,Sys.SYS_END AddrAS.d_fabsent);
    Sys.errno_ivl thread;(p+16,p+24);(p+88,p+96)].
Local Definition outcome (eof:bool) g got := if eof then GzipReadFileEofModel.returned g got else advance g got.

Local Lemma static : Sys.SYS_END AddrAS.d_fabsent<=AddrAS.img_hi /\ io+32768<=AddrAS.img_hi /\
  errno_addr thread+4<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB.
Proof. repeat split;num. Qed.

Definition room g n := GzBoundS.gz_sum g+n<=GZ_OFF_MAX.

Lemma initial_room g n : GzBoundS.gz_bndU g -> n<=32768 -> room g n.
Proof. unfold room,GzBoundS.gz_bndU,GzBoundS.GZ_BND,GZ_OFF_MAX;intuition lia. Qed.

Lemma offsets_room g n : gz_ranges g -> room g n -> 0<=n ->
  SysState.s64 (gz_pos g+n)=gz_pos g+n /\ gz_ranges (advance g n).
Proof.
  intros ranges space positive.
  pose proof (GzUngetcRepP.ranges_facts g ranges) as (hv & pos & skip & [sk low] & _).
  unfold room,GzBoundS.gz_sum,GZ_OFF_MAX in space. unfold gz_s64 in pos,skip. unfold gz_u32 in hv.
  assert (same:SysState.s64 (gz_pos g+n)=gz_pos g+n) by (apply GzUngetcInvP.s64_id;lia).
  split;[exact same|]. unfold advance;rewrite same. apply GzUngetcRepP.ranges_xfer;try assumption;
    unfold gz_u32,gz_s64,GZ_OFF_MAX;intuition lia.
Qed.

Lemma offsets g n : gz_ranges g -> GzBoundS.gz_bndU g -> 0<=n<=32768 ->
  SysState.s64 (gz_pos g+n)=gz_pos g+n /\ gz_ranges (advance g n).
Proof. intros ranges bound [positive width];exact (offsets_room g n ranges (initial_room g n bound width) positive). Qed.

Local Lemma fields m mf p floor top g n got pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let cs:=fun h=>gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  rw_cells psegsAS m p (cs g) -> AddrAS.img_hi<=p -> p+248<=floor -> n<=32768 ->
  munch (writes floor top n p) m mf -> wmono psegsAS m mf -> rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] ->
  SysState.s64 (gz_pos g+got)=gz_pos g+got -> rw_cells psegsAS mf p (cs (advance g got)).
Proof.
  intros cs before above below width change mono pos same. pose proof static as (sys & buf & err & image).
  set (first:=firstn 3 (cs g)). set (last:=skipn 4 (cs g)).
  change (rw_cells psegsAS m p (first++[C8 (wz (gz_pos g))]++last)) in before.
  change (rw_cells psegsAS mf p (first++[C8 (wz (SysState.s64 (gz_pos g+got)))]++last)). rewrite same.
  pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ before) as prefix.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ before) as after_prefix.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ after_prefix) as suffix.
  change (rw_cells psegsAS m (p+16+8) last) in suffix.
  apply GzUngetcFrameA.gzua_cells_join.
  - eapply rw_cells_transport;[exact prefix|exact change|exact mono|].
    change (disjoint_from (writes floor top n p) p 16). unfold writes,Sys.errno_ivl;cbn [disjoint_from];intuition lia.
  - change (rw_cells psegsAS mf (p+16) ([C8 (wz (gz_pos g+got))]++last)).
    apply GzUngetcFrameA.gzua_cells_join;[exact pos|]. eapply rw_cells_transport;[exact suffix|exact change|exact mono|].
    change (disjoint_from (writes floor top n p) (p+16+8) 224). unfold writes,Sys.errno_ivl;cbn [disjoint_from];intuition lia.
Qed.

Local Lemma eof_fields m mf p floor top g n got pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let cs:=fun h=>gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  rw_cells psegsAS m p (cs g) -> gz_mode g=GZ_READ -> AddrAS.img_hi<=p -> p+248<=floor -> n<=32768 ->
  munch (eof_writes floor top n p) m mf -> wmono psegsAS m mf -> rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] ->
  rw_cells psegsAS mf (p+88) [C4 (wz 1)] -> rw_cells psegsAS mf (p+92) [C4 (wz 1)] ->
  SysState.s64 (gz_pos g+got)=gz_pos g+got -> rw_cells psegsAS mf p (cs (GzipReadFileEofModel.returned g got)).
Proof.
  intros cs before mode above below width change mono pos eof past same.
  pose proof static as (sys & buf & err & image).
  set (prefix:=firstn 3 (cs g)). set (middle:=firstn 12 (skipn 4 (cs g))). set (last:=skipn 18 (cs g)).
  change (rw_cells psegsAS m p (prefix++[C8 (wz (gz_pos g))]++middle++[C4 (wz (pick (gz_rd g) (gz_eof g) ef));C4 (wz (gz_past g))]++last)) in before.
  change (rw_cells psegsAS mf p (prefix++[C8 (wz (SysState.s64 (gz_pos g+got)))]++middle++
    [C4 (wz (pick (gz_rd g) 1 ef));C4 (wz 1)]++last)).
  assert (reading:gz_rd g=true) by (unfold gz_rd;rewrite mode;apply Z.eqb_refl). rewrite reading,same.
  pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ before) as h1.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ before) as t1.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ t1) as t2.
  pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ t2) as h2.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ t2) as t3.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ t3) as h3.
  assert (keep:forall a len z, (a+len<=p+16 \/ p+24<=a) -> (a+len<=p+88 \/ p+96<=a) -> p<=a -> a+len<=p+248 ->
    Z.of_nat (cells_size z)=len -> rw_cells psegsAS m a z -> rw_cells psegsAS mf a z).
  { intros a len z pos_ok flags_ok first end_ size original. eapply rw_cells_transport;[exact original|exact change|exact mono|].
    rewrite size;unfold eof_writes,writes,Sys.errno_ivl;cbn [app disjoint_from];intuition lia. }
  apply GzUngetcFrameA.gzua_cells_join;[apply (keep p 16);first [lia|reflexivity|exact h1]|].
  apply GzUngetcFrameA.gzua_cells_join;[exact pos|].
  apply GzUngetcFrameA.gzua_cells_join;[eapply (keep (p+16+8) 64);first [lia|reflexivity|exact h2]|].
  replace (p+Z.of_nat (cells_size prefix)+Z.of_nat (cells_size [C8 (wz (gz_pos g+got))])+Z.of_nat (cells_size middle))
       with (p+88) by (change (p+88=p+16+8+64);lia).
  apply GzUngetcFrameA.gzua_cells_join.
  - change (rw_cells psegsAS mf (p+88) ([C4 (wz 1)]++[C4 (wz 1)])).
    apply GzUngetcFrameA.gzua_cells_join;[exact eof|]. replace (p+88+Z.of_nat (cells_size [C4 (wz 1)])) with (p+92) by (cbn;lia);exact past.
  - change (rw_cells psegsAS m (p+16+8+64+8) last) in h3.
    change (rw_cells psegsAS mf (p+88+8) last). replace (p+88+8) with (p+16+8+64+8) by lia.
    apply (keep _ 152);first [lia|reflexivity|exact h3].
Qed.

Section Handle.
Context {rc:runConstT}.
Local Lemma rebuild eof m mf map p g got n floor top :
  rep m map p g -> AddrAS.img_hi<=p -> p+248<=ATOP -> ATOP<=floor ->
  (forall id k,In id (gz_ownedA g) -> map id=Some k ->
    AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  0<=got<=n -> n<=32768 -> room g got -> munch (eof_writes floor top n p) m mf -> wmono psegsAS m mf ->
  (forall pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    let cs:=fun h=>gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
    SysState.s64 (gz_pos g+got)=gz_pos g+got -> rw_cells psegsAS m p (cs g) -> rw_cells psegsAS mf p (cs (outcome eof g got))) ->
  rep mf map p (outcome eof g got).
Proof.
  intros before lower upper stack owned size width bound change mono stored.
  pose proof before as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & ranges & rest & bufs & modes & apart & block).
  destruct (offsets_room g got ranges bound ltac:(lia)) as [position offset_ranges].
  assert (ranges':gz_ranges (outcome eof g got)).
  { destruct eof;[|exact offset_ranges]. apply GzUngetcRepP.ranges_past;[|unfold gz_s32;lia].
    change (gz_ranges (gz_set_eof 1 (advance g got))). unfold gz_ranges in offset_ranges.
    destruct offset_ranges as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?).
    unfold gz_ranges;repeat first [assumption|solve [unfold gz_s32;cbn;lia]|split]. }
  pose proof static as (sys & buf & err & image). pose proof (@RunDraw.atop_range rc) as atop.
  pose proof block as (_ & _ & client).
  assert (region:forall a,p<=a<p+248 \/ gz_blks_fpA map (gz_ownedA g) a -> AddrAS.img_hi<=a<ATOP).
  { intros a [here|(id & k & live & found & here)];[lia|specialize (owned id k live found);lia]. }
  assert (shadow:forall a,0<=a<=ATOP -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a in_heap. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply change. rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    unfold eof_writes,writes,Sys.errno_ivl;cbn [app outside]. pose proof (@ATOP_lo rc).
    unfold amem_rng,SHB,HIGHMEM_LO,ATOP_MIN in *;intuition lia. }
  eapply GzStateRebuildA.gzrepA_rebuild with (g:=g)(m:=m)(pa:=pa)(ma:=ma)(ia:=ia)(oa:=oa)(nx:=nx)
    (st:=st)(jk:=jk)(hw:=hw)(ef:=ef)(rs:=rs)(fn:=fn)(ni:=ni)(no:=no)(ao:=ao)
    (pad1:=pad1)(pad2:=pad2)(zr1:=zr1)(zr2:=zr2);try solve [eassumption|destruct eof;eassumption].
  - apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
  - apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
  - destruct eof;repeat split;try reflexivity;now left.
  - split;[|split].
    + intros a hit away;pose proof (region a hit) as range. apply change;rewrite wa_unsigned by lia.
      unfold eof_writes,writes,Sys.errno_ivl,gz_state_w in *;cbn [app outside];intuition lia.
    + intros a hit;apply shadow;pose proof (region a hit);lia.
    + intros id k live found;apply shadow;specialize (owned _ _ live found);lia.
  - apply stored;assumption.
Qed.

Local Theorem represented_window m mf map p g n got floor top :
  rep m map p g -> AddrAS.img_hi<=p -> p+248<=ATOP -> ATOP<=floor ->
  (forall id k,In id (gz_ownedA g) -> map id=Some k ->
    AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  0<=got<=n -> n<=32768 -> room g got -> munch (writes floor top n p) m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] -> rep mf map p (advance g got).
Proof.
  intros before lower upper stack owned fit width bound change mono pos.
  change (rep mf map p (outcome false g got)).
  eapply (rebuild false m mf map p g got n floor top);try solve [eassumption|lia].
  - eapply munch_weaken;[|exact change]. intros x outside';unfold eof_writes,writes,Sys.errno_ivl in *;cbn [app outside] in *;tauto.
  - intros until zr2. intros cs same original. eapply fields with (n:=n)(floor:=floor)(top:=top);first [eassumption|lia].
Qed.

Definition represented m mf map p g n floor top before lower upper stack owned (size:0<=n<=32768) bound :=
  represented_window m mf map p g n n floor top before lower upper stack owned (conj (proj1 size) (Z.le_refl n))
    (proj2 size) (initial_room g n bound (proj2 size)).

Local Lemma canonical eof L R st d lb lib fk m mf p g got sy err (bytes:list Z) :
  H.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m ->
  rep m (lm d lib) p g -> gz_in_heapA (lm d lib) g (lb++lib) ->
  GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> (gz_how g=COPY -> gz_avail_in g=0) ->
  (AddrAS.img_hi<=p -> p+248<=ATOP ->
    (forall id k,In id (gz_ownedA g) -> lm d lib id=Some k -> AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
    rep mf (lm d lib) p (outcome eof g got)) ->
  let d':=changed d sy err in let h:=outcome eof g got in
  S.rd_hpostW2A gd gi snd p (bytes,h) mf (lm d' lib) /\ gz_in_heapA (lm d' lib) h lib /\
  S.blk_mkeepA g h (lm d lib) (lm d' lib) /\ GzCallA.gz_lkeepA d d' lib lib /\
  GzCallA.gz_bkeepA d d' lib (gzfpA (lm d lib) p g).
Proof.
  intros heap before owned rh wq ui copy machine dx h.
  assert (location:forall id k,In id (gz_blks g) -> lm d lib id=Some k ->
    AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k live found. pose proof (GzStateA.gz_in_heapA_blk _ _ _ _ _ owned live found) as listed.
    assert (block:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk)) by
      (unfold GzCallA.gz_blocksA;apply in_or_app;left;now apply in_map).
    exact (H.AI_block_bounds AI _ _ _ _ _ _ heap block). }
  pose proof before as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (obj & mapped & address & size) & _).
  pose proof (location (gz_self g) obj (or_introl eq_refl) mapped) as bounds.
  split.
  - split;[split|].
    + eapply machine;try lia. intros id k live found;exact (location id k (or_intror live) found).
    + assert (transfer:forall gg, GzReadM.gz_rhinv gg -> GzReadM.gz_rhinv (advance gg got)).
      { intros gg valid. apply GzGrowS_proof.rhinv_xfer;[exact valid| | |].
        all: destruct valid as (_ & _ & _ & count & next & _ & _ & skip & _);assumption. }
      unfold h,outcome;destruct eof;[apply GzReadReadWS.rdl_rhinv_past1,transfer,GzReadReadWS.rdl_rhinv_eof1|apply transfer];exact rh.
    + unfold h,outcome;destruct eof;exact (conj wq (conj ui copy)).
  - split.
    + assert (unchanged:gz_blks h=gz_blks g) by (unfold h,outcome;destruct eof;reflexivity).
      unfold gz_in_heapA;rewrite unchanged. destruct owned as (distinct & listed & ids).
      split;[exact distinct|]. split;[|exact ids]. intros id live.
      destruct (listed id live) as (k & hit & _);exists k;split;[exact hit|eapply bmapA_In;exact hit].
    + split;[intros b old new;reflexivity|]. split;[intros id e k _ _ hit;eapply bmapA_In;exact hit|].
      intros id e hit;left;exact hit.
Qed.

Theorem result_window L R st d lb lib fk m mf p g n got floor top sy err (bytes:list Z) :
  H.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m ->
  rep m (lm d lib) p g -> gz_in_heapA (lm d lib) g (lb++lib) ->
  GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> (gz_how g=COPY -> gz_avail_in g=0) ->
  room g got -> 0<=got<=n -> n<=32768 -> ATOP<=floor -> munch (writes floor top n p) m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] ->
  let d':=changed d sy err in let h:=advance g got in
  S.rd_hpostW2A gd gi snd p (bytes,h) mf (lm d' lib) /\ gz_in_heapA (lm d' lib) h lib /\
  S.blk_mkeepA g h (lm d lib) (lm d' lib) /\ GzCallA.gz_lkeepA d d' lib lib /\
  GzCallA.gz_bkeepA d d' lib (gzfpA (lm d lib) p g).
Proof.
  intros heap before owned rh wq ui copy bnd fit width stack writes' mono pos.
  eapply (canonical false L R st d lb lib fk m mf p g got sy err bytes);try eassumption.
  intros lower upper extents. eapply represented_window with (n:=n)(floor:=floor)(top:=top);eassumption.
Qed.

Theorem eof_window L R st d lb lib fk m mf p g n got floor top sy err (bytes:list Z) :
  H.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m ->
  rep m (lm d lib) p g -> gz_in_heapA (lm d lib) g (lb++lib) ->
  GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> (gz_how g=COPY -> gz_avail_in g=0) ->
  room g got -> 0<=got<=n -> n<=32768 -> ATOP<=floor -> munch (eof_writes floor top n p) m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] ->
  rw_cells psegsAS mf (p+88) [C4 (wz 1)] -> rw_cells psegsAS mf (p+92) [C4 (wz 1)] ->
  let d':=changed d sy err in let h:=GzipReadFileEofModel.returned g got in
  S.rd_hpostW2A gd gi snd p (bytes,h) mf (lm d' lib) /\ gz_in_heapA (lm d' lib) h lib /\
  S.blk_mkeepA g h (lm d lib) (lm d' lib) /\ GzCallA.gz_lkeepA d d' lib lib /\
  GzCallA.gz_bkeepA d d' lib (gzfpA (lm d lib) p g).
Proof.
  intros heap before owned rh wq ui copy bnd short width stack writes' mono pos eof past.
  eapply (canonical true L R st d lb lib fk m mf p g got sy err bytes);try eassumption.
  intros lower upper extents. eapply (rebuild true m mf _ p g got n floor top);try solve [eassumption|lia].
  intros until zr2. intros cs same original. eapply eof_fields with (floor:=floor)(top:=top)(n:=n);
    first [eassumption|exact (proj1 rh)|lia].
Qed.

Definition result L R st d lb lib fk m mf p g n floor top sy err (bytes:list Z)
    heap before owned rh wq ui copy bound (size:0<=n<=32768) :=
  result_window L R st d lb lib fk m mf p g n n floor top sy err bytes heap before owned rh wq ui copy
    (initial_room g n bound (proj2 size)) (conj (proj1 size) (Z.le_refl n)) (proj2 size).

Definition eof_result L R st d lb lib fk m mf p g n got floor top sy err (bytes:list Z)
    heap before owned rh wq ui copy bound (short:0<=got<n) (width:n<=32768) :=
  eof_window L R st d lb lib fk m mf p g n got floor top sy err bytes heap before owned rh wq ui copy
    (initial_room g got bound ltac:(lia)) (conj (proj1 short) (Z.lt_le_incl _ _ (proj2 short))) width.

Local Lemma errno_after fuel fd n acc sy e r bytes sy' er :
  GzLoadKitP.load_run fuel fd n acc sy e=(r,bytes,sy',er) -> 0<=e<2^31 -> 0<=er<2^31.
Proof.
  revert acc sy e. induction fuel as [|k IH];intros acc sy e run initial.
  - cbn [GzLoadKitP.load_run] in run;injection run as _ _ _ <-;exact initial.
  - cbn [GzLoadKitP.load_run] in run. set (size:=Z.min (n-Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) in run.
    pose proof (GzReadCopyDP.sys_read_erange sy e fd size false initial) as next.
    destruct (SysState.sys_read sy e fd size false) as [[[answer errno] chunk] after].
    destruct (answer<=?0), (Z.of_nat (length acc)+answer<?n);
      first [injection run as _ _ _ <-;exact next|eapply IH;eassumption].
Qed.

Lemma file_state d g n fuel r bytes sy err :
  S.rd_f2sA g d -> 0<=n ->
  GzLoadKitP.load_run fuel (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,sy,err) ->
  S.rd_f2sA (advance g n) (changed d sy err).
Proof.
  intros [bound [wf _]] width run.
  pose proof (errno_after _ _ _ _ _ _ _ _ _ _ run ltac:(lia)) as errno.
  destruct (GzReadCopyDP.load_run_keep fuel (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0 r bytes sy err
    run ltac:(cbn;lia)) as (size & closed & wf').
  split;[|split;[exact (wf' wf)|change (-2^31<=err<2^31);lia]].
  intros open. change (SysState.s_size sy<=GzReadM.GZ_RD_FILE_MAX). rewrite size.
  apply bound;intros nofd;apply open;exact (closed nofd).
Qed.
End Handle.
