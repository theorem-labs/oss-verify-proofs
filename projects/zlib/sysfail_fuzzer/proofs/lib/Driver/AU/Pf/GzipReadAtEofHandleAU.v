(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes Frame Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzLeafKeepAU GzLeafRebuildAU GzRepsCAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsBufferedInputsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcFrameA GzipReadAtEofModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
Import ListNotations. Local Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Lemma fields_past m mf p sp g past pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let cs:=fun h=>gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  rw_cells psegsAUS m p (cs g) -> p+248<=sp-272 -> munch [(sp-272,sp);(p+92,p+96)] m mf ->
  wmono psegsAUS m mf -> rw_cells psegsAUS mf (p+92) [C4 (wz past)] ->
  rw_cells psegsAUS mf p (cs (gz_set_past past g)).
Proof.
  intros cs before apart changes writable flag.
   
  set (prefix:=firstn 17 (cs g)). set (suffix:=skipn 18 (cs g)).
  change (rw_cells psegsAUS m p (prefix++[C4 (wz (gz_past g))]++suffix)) in before.
  change (rw_cells psegsAUS mf p (prefix++[C4 (wz past)]++suffix)).
  pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ before) as first.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ before) as tail.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ tail) as last.
  assert (width:cells_size prefix=92%nat) by reflexivity.
  assert (rest:cells_size suffix=152%nat) by reflexivity.
  rewrite width in last. change (rw_cells psegsAUS m (p+92+4) suffix) in last.
  apply GzUngetcFrameA.gzua_cells_join.
  - eapply rw_cells_transport;[exact first|exact changes|exact writable|]. rewrite width;cbn [disjoint_from];lia.
  - rewrite width. change (rw_cells psegsAUS mf (p+92) ([C4 (wz past)]++suffix)).
    apply GzUngetcFrameA.gzua_cells_join;[exact flag|].
    eapply rw_cells_transport;[exact last|exact changes|exact writable|]. rewrite rest;cbn [disjoint_from cells_size csize];lia.
Qed.

Lemma fields m mf p sp g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let cs:=fun h=>gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  rw_cells psegsAUS m p (cs g) -> p+248<=sp-272 -> munch [(sp-272,sp);(p+92,p+96)] m mf ->
  wmono psegsAUS m mf -> rw_cells psegsAUS mf (p+92) [C4 (wz 1)] ->
  rw_cells psegsAUS mf p (cs (gz_set_past 1 g)).
Proof. apply fields_past. Qed.

Lemma frame_rebuild {rc:runConstT} m mf lm p g g' sp lo :
  rep m lm p g -> 0<=p -> p+248<=ATOP -> ATOP<=lo -> lo<=sp-272 ->
  (forall b k,In b (gz_ownedA g) -> lm b=Some k ->
    0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch [(sp-272,sp);(p+92,p+96);(p+112,p+120)] m mf -> wmono psegsAUS m mf ->
  (exists past skip, g'=gz_set_past past (gz_set_skip skip g)) -> gz_ranges g' ->
  (forall pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
    let cs:=fun h=>gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
    rw_cells psegsAUS m p (cs g) -> rw_cells psegsAUS mf p (cs g')) -> rep mf lm p g'.
Proof.
  intros initial lower upper floor stack owned changes writable (past & skip & ->) result_ranges updated. pose proof initial as
    (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
      self & cells & l1 & l2 & l3 & l4 & ranges & rest & bufs & modes & apart & block).
  pose proof (@RunDraw.atop_range rc) as atop. pose proof block as (_ & _ & client).
  assert (region:forall a, p<=a<p+248 \/ gz_blks_fpA lm (gz_ownedA g) a -> 0<=a<ATOP).
  { intros a [inside|(id & k & listed & mapped & bound)];[lia|specialize (owned id k listed mapped);lia]. }
  assert (shadow:forall a,0<=a<=ATOP -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a fit. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply changes. rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    cbn [outside fst snd]. unfold amem_rng,HIGHMEM_LO,SHB in client,band.
    pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. intuition lia. }
  eapply GzLeafRebuildAU.gzrepA_rebuild with (g:=g)(m:=m)(pa:=pa)(ma:=ma)(ia:=ia)(oa:=oa)(nx:=nx)
    (st:=st)(jk:=jk)(hw:=hw)(ef:=ef)(rs:=rs)(fn:=fn)(ni:=ni)(no:=no)(ao:=ao)
    (pad1:=pad1)(pad2:=pad2)(zr1:=zr1)(zr2:=zr2);try eassumption.
  - apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA.
  - apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA.
  - repeat split;try reflexivity;now left.
  - split;[|split].
    + intros a hit away. pose proof (region a hit) as extent. apply changes.
      rewrite wa_unsigned by lia. unfold gz_state_w in away;cbn [outside fst snd];intuition lia.
    + intros a hit;apply shadow;pose proof (region a hit);lia.
    + intros id k listed mapped;apply shadow;specialize (owned _ _ listed mapped);lia.
  - apply updated;exact cells.
Qed.

Lemma represented_past {rc:runConstT} m mf lm p g sp lo past :
  gz_s32 past -> rep m lm p g -> 0<=p -> p+248<=ATOP -> ATOP<=lo -> lo<=sp-272 ->
  (forall b k,In b (gz_ownedA g) -> lm b=Some k ->
    0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch [(sp-272,sp);(p+92,p+96)] m mf -> wmono psegsAUS m mf -> rw_cells psegsAUS mf (p+92) [C4 (wz past)] ->
  rep mf lm p (gz_set_past past g).
Proof.
  intros signed initial lower upper floor stack owned changes writable flag.
  eapply frame_rebuild with (g:=g)(sp:=sp)(lo:=lo);try eassumption.
  - eapply munch_weaken;[|exact changes]. intros x away;cbn [outside] in *;tauto.
  - exists past,(gz_skip g). destruct g;reflexivity.
  - destruct initial as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
       _ & _ & _ & _ & _ & _ & ranges & _).
    apply GzUngetcRepP.ranges_past;[exact ranges|exact signed].
  - intros until zr2. intros cs cells. eapply fields_past with (sp:=sp);
      [exact cells|lia|exact changes|exact writable|exact flag].
Qed.

Lemma represented {rc:runConstT} m mf lm p g sp lo :
  rep m lm p g -> 0<=p -> p+248<=ATOP -> ATOP<=lo -> lo<=sp-272 ->
  (forall b k,In b (gz_ownedA g) -> lm b=Some k ->
    0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch [(sp-272,sp);(p+92,p+96)] m mf -> wmono psegsAUS m mf -> rw_cells psegsAUS mf (p+92) [C4 (wz 1)] ->
  rep mf lm p (gz_set_past 1 g).
Proof. apply represented_past;unfold gz_s32;lia. Qed.

Lemma fields_after_skip m mf p sp g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 :
  let cs:=fun h=>gz_cells h pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 in
  rw_cells psegsAUS m p (cs g) -> p+248<=sp-272 ->
  munch [(sp-272,sp);(p+92,p+96);(p+112,p+120)] m mf -> wmono psegsAUS m mf ->
  rw_cells psegsAUS mf (p+92) [C4 (wz 1)] -> rw_cells psegsAUS mf (p+112) [C8 (wz 0)] ->
  rw_cells psegsAUS mf p (cs (GzipReadAtEofModel.after_skip g)).
Proof.
  intros cs before apart changes writable past skip.
  set (prefix:=firstn 17 (cs g)). set (middle:=firstn 4 (skipn 18 (cs g))). set (suffix:=skipn 23 (cs g)).
  change (rw_cells psegsAUS m p
    (prefix++[C4 (wz (gz_past g))]++middle++[C8 (wz (gz_skip g))]++suffix)) in before.
  change (rw_cells psegsAUS mf p (prefix++[C4 (wz 1)]++middle++[C8 (wz 0)]++suffix)).
  assert (prefix_size:cells_size prefix=92%nat) by reflexivity.
  assert (middle_size:cells_size middle=16%nat) by reflexivity.
  assert (suffix_size:cells_size suffix=128%nat) by reflexivity.
  pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ before) as head.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ before) as after_head.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ after_head) as after_past.
  change (rw_cells psegsAUS m (p+92+4) (middle++[C8 (wz (gz_skip g))]++suffix)) in after_past.
  pose proof (GzUngetcFrameA.gzua_cells_take _ _ _ _ _ after_past) as between.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ after_past) as at_skip.
  pose proof (GzUngetcFrameA.gzua_cells_drop _ _ _ _ _ at_skip) as last.
  replace (p+92+4+Z.of_nat (cells_size middle)) with (p+112) in last by (rewrite middle_size;lia).
  apply GzUngetcFrameA.gzua_cells_join.
  - eapply rw_cells_transport;[exact head|exact changes|exact writable|]. rewrite prefix_size;cbn [disjoint_from];lia.
  - change (rw_cells psegsAUS mf (p+92) ([C4 (wz 1)]++middle++[C8 (wz 0)]++suffix)).
    apply GzUngetcFrameA.gzua_cells_join;[exact past|].
    apply GzUngetcFrameA.gzua_cells_join.
    + eapply rw_cells_transport;[exact between|exact changes|exact writable|]. rewrite middle_size;cbn [disjoint_from cells_size csize];lia.
    + replace (p+92+Z.of_nat (cells_size [C4 (wz 1)])+Z.of_nat (cells_size middle)) with (p+112)
        by (rewrite middle_size;cbn;lia).
      apply GzUngetcFrameA.gzua_cells_join;[exact skip|].
      eapply rw_cells_transport;[exact last|exact changes|exact writable|]. rewrite suffix_size;cbn [disjoint_from cells_size csize];lia.
Qed.

Lemma represented_after_skip {rc:runConstT} m mf lm p g sp lo :
  rep m lm p g -> 0<=p -> p+248<=ATOP -> ATOP<=lo -> lo<=sp-272 ->
  (forall b k,In b (gz_ownedA g) -> lm b=Some k ->
    0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch [(sp-272,sp);(p+92,p+96);(p+112,p+120)] m mf -> wmono psegsAUS m mf ->
  rw_cells psegsAUS mf (p+92) [C4 (wz 1)] -> rw_cells psegsAUS mf (p+112) [C8 (wz 0)] ->
  rep mf lm p (GzipReadAtEofModel.after_skip g).
Proof.
  intros initial lower upper floor stack owned changes writable past skip.
  eapply frame_rebuild with (g:=g)(sp:=sp)(lo:=lo);try eassumption.
  - exists 1,0;reflexivity.
  - destruct initial as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
       _ & _ & _ & _ & _ & _ & ranges & _).
    pose proof (GzUngetcRepP.ranges_facts g ranges) as (have & pos & sk & offset & bound).
    apply GzUngetcRepP.ranges_past;[|unfold gz_s32;lia].
    apply (GzUngetcRepP.ranges_xfer g (gz_have g) (gz_next g) (gz_pos g) 0);
      first [exact ranges|exact have|exact pos|unfold gz_s64;lia].
  - intros until zr2. intros cs cells. eapply fields_after_skip with (sp:=sp);
      [exact cells|lia|exact changes|exact writable|exact past|exact skip].
Qed.
