(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadReadWS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzCallA GzStateA GzStateRebuildA
  GzStateKeepA GzRepsCA GzRepsCKeepA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzipReadFileFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module Sys := TrampSysStmt.
Module P := GzStateP.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation tab := (Sys.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (Sys.SYS_END AddrAS.d_fabsent).
Local Notation writes top tp n p := [(io,io+n);(top-4416,top);(tab,fin);Sys.errno_ivl tp;(p+76,p+80)].
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rep := (GzStateA.gzrepA gd gi).
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).

Local Lemma static : fin<=AddrAS.img_hi /\ io+32768<=AddrAS.img_hi /\
  errno_addr thread+4<=AddrAS.img_hi /\ AddrAS.img_hi<=SHB /\ 0<=AddrAS.img_hi.
Proof. repeat split;apply Z.leb_le;reflexivity. Qed.

Local Lemma fields m mf p top n g flag pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let cs:=fun h=>P.gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  rw_cells psegsAS m p (cs g) -> AddrAS.img_hi<=p -> p+248<=top-4416 -> n<=32768 ->
  munch (writes top thread n p) m mf -> wmono psegsAS m mf -> rw_cells psegsAS mf (p+76) [C4 (wz flag)] ->
  rw_cells psegsAS mf p (cs (gz_set_again flag g)).
Proof.
  intros cs before lower upper width change mono stored. pose proof static as (sys & buf & err & _).
  set (prefix:=firstn 14 (cs g)). set (suffix:=skipn 15 (cs g)).
  change (rw_cells psegsAS m p (prefix++[C4 (wz (gz_again g))]++suffix)) in before.
  change (rw_cells psegsAS mf p (prefix++[C4 (wz flag)]++suffix)).
  pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ before) as first.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ before) as at_flag.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ at_flag) as last.
  apply GzUngetcFrameA.gzua_cells_join.
  - eapply rw_cells_transport;[exact first|exact change|exact mono|].
    change (disjoint_from (writes top thread n p) p 76). unfold Sys.errno_ivl;cbn [disjoint_from];intuition lia.
  - change (rw_cells psegsAS mf (p+76) ([C4 (wz flag)]++suffix)).
    apply GzUngetcFrameA.gzua_cells_join;[exact stored|].
    eapply rw_cells_transport;[exact last|exact change|exact mono|].
    change (disjoint_from (writes top thread n p) (p+76+4) 168). unfold Sys.errno_ivl;cbn [disjoint_from];intuition lia.
Qed.

Local Lemma ranges g flag : gz_ranges g -> gz_s32 flag -> gz_ranges (gz_set_again flag g).
Proof.
  intros old signed. unfold gz_ranges in old |- *. do 9 (destruct old as [first old];split;[exact first|clear first]).
  exact (conj signed (proj2 old)).
Qed.

Local Lemma represented {rc:runConstT} m mf lm p g top n flag :
  rep m lm p g -> AddrAS.img_hi<=p -> p+248<=ATOP -> ATOP<=top-4416 ->
  (forall id k,In id (gz_ownedA g) -> lm id=Some k ->
    AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  n<=32768 -> gz_s32 flag -> munch (writes top thread n p) m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf (p+76) [C4 (wz flag)] -> rep mf lm p (gz_set_again flag g).
Proof.
  intros old low high floor owned width signed writes' mono cell.
  pose proof old as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & range & rest & buf & modes & apart & block).
  pose proof (@RunDraw.atop_range rc) as atop. pose proof static as (sys & io_end & errno_end & img & nonneg).
  assert (region:forall a,p<=a<p+248 \/ gz_blks_fpA lm (gz_ownedA g) a -> AddrAS.img_hi<=a<ATOP).
  { intros a [inside|(id & k & member & found & inside)];[lia|specialize (owned id k member found);lia]. }
  assert (shadow:forall a,0<=a<=ATOP -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a fit. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply writes'. rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    pose proof block as (_ & _ & client). pose proof (@ATOP_lo rc) as heap_floor.
    clear -band client io_end errno_end sys img floor width heap_floor. unfold Sys.errno_ivl;cbn [outside].
    unfold amem_rng,SHB,HIGHMEM_LO,ATOP_MIN in *;intuition lia. }
  eapply (GzStateRebuildA.gzrepA_rebuild gd gi m mf lm p g (gz_set_again flag g) pa ma ia oa nx
    st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);try eassumption.
  - apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
  - apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
  - repeat split;try reflexivity;now left.
  - now apply ranges.
  - split;[|split].
    + intros a hit away. pose proof (region _ hit) as extent. apply writes';rewrite wa_unsigned by lia.
      clear -extent floor io_end errno_end sys width away. unfold Sys.errno_ivl,P.gz_state_w in *;cbn [outside];intuition lia.
    + intros a hit;apply shadow;pose proof (region _ hit);lia.
    + intros id k member found;apply shadow;specialize (owned _ _ member found);lia.
  - eapply (fields m mf p top n g flag pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      first [assumption|lia].
Qed.

Theorem set_flag {rc:runConstT} L R st d lb lib fk m mf p g top tp n sy err flag :
  AMalloc_iface.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m ->
  handle m d lib p g -> gz_mode g=GZ_READ -> (flag=0 \/ flag=1) -> tp=thread -> ATOP<=top-4416 -> n<=32768 ->
  munch (writes top tp n p) m mf -> wmono psegsAS m mf -> rw_cells psegsAS mf (p+76) [C4 (wz flag)] ->
  handle mf (GzipReadFileFrameA.state d sy err) lib p (gz_set_again flag g).
Proof.
  intros heap [[before [rd wr]] ih] mode bit -> stack width writes' mono stored.
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  assert (bounds:forall id k,In id (gz_blks g) -> lm id=Some k ->
    AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k member found. pose proof (GzStateA.gz_in_heapA_blk _ _ _ _ _ ih member found) as listed.
    assert (present:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;exact listed).
    exact (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ heap present). }
  pose proof before as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    ? & ? & ? & ? & (obj & found & location & obj_size) & _).
  destruct (bounds _ _ (or_introl eq_refl) found) as (lower & _ & upper).
  split;[|exact ih]. split;[|split].
  - eapply (represented m mf lm p g top n flag);try solve [assumption|lia|unfold gz_s32;lia].
    intros id k live mapped;exact (bounds id k (or_intror live) mapped).
  - intros _. destruct (rd mode) as [rh other]. exact (conj (GzReadReadWS.rdl_rhinv_again g flag rh bit) other).
  - intros write. change (gz_mode g=GZ_WRITE) in write;clear -write mode. unfold GZ_WRITE,GZ_READ in *;lia.
Qed.

Theorem result {rc:runConstT} L R st d lb lib fk m mf p g top tp n sy err :
  AMalloc_iface.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m ->
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_again g=0 -> tp=thread -> ATOP<=top-4416 -> n<=32768 ->
  munch (writes top tp n p) m mf -> wmono psegsAS m mf -> rw_cells psegsAS mf (p+76) [C4 (wz (if err=?11 then 1 else 0))] ->
  handle mf (GzipReadFileFrameA.state d sy err) lib p (GzipReadFileErrorModel.flagged g err).
Proof.
  intros heap hand mode again thread_eq stack width changed mono flag.
  assert (effect:GzipReadFileErrorModel.flagged g err=gz_set_again (if err=?11 then 1 else 0) g).
  { unfold GzipReadFileErrorModel.flagged. change SysState.EAGAIN with 11. destruct (err=?11);[reflexivity|].
    rewrite <-again;destruct g;reflexivity. }
  rewrite effect. eapply set_flag;first [eassumption|destruct (err=?11);tauto].
Qed.
