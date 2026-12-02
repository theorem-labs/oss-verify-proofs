(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzGrowS_proof GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzStateA GzStateKeepA GzRepsCKeepA GzStateRewinA GzStateRebuildA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcRangeA.
Import ListNotations. Local Open Scope Z_scope.
Module P := GzStateP.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Definition writes sp p k := [(io,io+k);(sp-4368,sp);(p,p+4);(p+8,p+24);(p+92,p+96)].
Definition past g := if gz_eof g =? 0 then gz_past g else 1.
Definition returned g := gz_set_past (past g) (GzipBufferedRead.consumed g (gz_have g)).

Lemma model_result g : returned g = let h:=GzipBufferedRead.consumed g (gz_have g) in
  if gz_eof g =? 0 then h else gz_set_past 1 h.
Proof.
  unfold returned,past. destruct (gz_eof g=?0);reflexivity.
Qed.

Lemma fields m mf p sp g cursor pa ma ia oa nx st jk hw ef rs fn ni no ao pad pad2 zr1 zr2 :
  let cs:=fun h next=>P.gz_cells h pa ma ia oa next st jk hw ef rs fn ni no ao pad pad2 zr1 zr2 in
  rw_cells psegsAS m p (cs g nx) -> gz_ranges g -> gz_mode g=GZ_READ -> 0<gz_have g<=32768 ->
  io+32768<=p -> p+248<=sp-4368 -> munch (writes sp p (gz_have g)) m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf p [C4 (wz 0)] -> rw_cells psegsAS mf (p+8) [C8 (wz (cursor+gz_have g))] ->
  rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+gz_have g))] -> rw_cells psegsAS mf (p+92) [C4 (wz (past g))] ->
  rw_cells psegsAS mf p (cs (returned g) (cursor+gz_have g)).
Proof.
  intros cs initial ranges mode count above below changed mono empty next pos flag.
  assert (zero:gz_have (returned g)=0) by (change (gz_have g-gz_have g=0);lia).
  assert (dead:P.gz_next_live (returned g)=false)
    by (unfold P.gz_next_live,P.gz_rd;change (gz_mode (returned g)) with (gz_mode g);rewrite mode,Z.eqb_refl,zero;reflexivity).
  unfold cs,P.gz_cells,P.c4,P.c8 in initial |- *. rewrite dead,zero.
  change (gz_pos (returned g)) with (gz_pos (GzipBufferedRead.consumed g (gz_have g))).
  rewrite GzipGetcRangeA.position by (first [exact ranges|lia]).
  rdk_split_groups initial [1;1;1;1;13;1;14]%nat.
  assert (keep:forall a c, p+4<=a -> a+Z.of_nat (cells_size c)<=p+248 ->
    (a+Z.of_nat (cells_size c)<=p+8 \/ p+24<=a) ->
    (a+Z.of_nat (cells_size c)<=p+92 \/ p+96<=a) ->
    rw_cells psegsAS m a c -> rw_cells psegsAS mf a c).
  { intros a c lower upper offset past_ok orig. eapply rw_cells_transport;[exact orig|exact changed|exact mono|].
    unfold writes;cbn [disjoint_from];intuition lia. }
  repeat match goal with H:rw_cells _ m (p+?off) ?cells |- _ =>
    match off with 4 => idtac | 24 => idtac | 96 => idtac end;
    let new:=fresh "retained" in assert (new:rw_cells psegsAS mf (p+off) cells)
      by (apply keep;[lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact H]);clear H
  end.
  rdk_join_groups [1;1;1;1;13;1;14]%nat.
Qed.

Lemma empty_window g h : gz_mode h=GZ_READ -> gz_have h=0 -> P.gz_win_in (gz_out_live g) (gz_out_live h).
Proof.
  intros mode empty. left. unfold gz_out_live. rewrite mode,Z.eqb_refl,empty;reflexivity.
Qed.

Lemma rest_after m lm p g pa ma ia oa :
  gz_mode g=GZ_READ -> GzStateA.gzrestA gd gi m lm p g pa ma ia oa ->
  GzStateA.gzrestA gd gi m lm p (returned g) pa ma ia oa.
Proof.
  intros mode prior.
  refine (GzStateRewinA.gzrestA_rewin_out gd gi m lm p g (returned g) pa ma ia oa prior
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl _).
  apply empty_window;[exact mode|change (gz_have g-gz_have g=0);lia].
Qed.

Lemma updated {rc:runConstT} m mf d lib p g sp cursor :
  let lm:=bmapA (DState.d_blocks d) lib in
  handle m d lib p g -> GzReadRun.gz_msgok g -> gz_mode g=GZ_READ -> 0<gz_have g<=32768 ->
  AddrAS.img_hi<=p -> p+248<=ATOP -> ATOP<=sp-4368 ->
  (forall id k, In id (gz_ownedA g) -> lm id=Some k -> AddrAS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch (writes sp p (gz_have g)) m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf p [C4 (wz 0)] -> rw_cells psegsAS mf (p+8) [C8 (wz (cursor+gz_have g))] ->
  rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+gz_have g))] -> rw_cells psegsAS mf (p+92) [C4 (wz (past g))] ->
  handle mf d lib p (returned g).
Proof.
  intros lm [[rep [rd wr]] ih] msg mode count lower upper top bounds changes mono empty next pos flag.
  destruct (rd mode) as (rh & laws).
  pose proof rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad & pad2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & ranges & rest & buf & modes & apart & block).
  pose proof (@RunDraw.atop_range rc) as atop.
  assert (image:0<=io /\ io+32768<=AddrAS.img_hi /\ io+32768<=SHB) by (repeat split;apply Z.leb_le;reflexivity).
  assert (region:forall a,p<=a<p+248 \/ gz_blks_fpA lm (gz_ownedA g) a -> AddrAS.img_hi<=a<ATOP).
  { intros a [inside|(id & k & member & mapped & within)];[lia|specialize (bounds id k member mapped);lia]. }
  assert (shadow:forall a,0<=a<=ATOP -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a fit. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    pose proof block as (_ & _ & area). apply changes;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    pose proof (@ATOP_lo rc) as heap_floor. clear -area band image top count heap_floor.
    unfold writes;cbn [outside];unfold amem_rng,HIGHMEM_LO,SHB,ATOP_MIN in *;intuition lia. }
  pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & past_bit & _).
  assert (flag_ok:past g=0 \/ past g=1) by (unfold past;destruct (gz_eof g=?0);[exact past_bit|now right]).
  split;[|exact ih]. split;[|split].
  - eapply (GzStateRebuildA.gzrepA_rebuild gd gi m mf lm p g (returned g) pa ma ia oa (cursor+gz_have g)
     st jk hw ef rs fn ni no ao pad pad2 zr1 zr2);try eassumption.
    + apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
    + apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
    + repeat split;try reflexivity;now left.
    + exact (rest_after m lm p g pa ma ia oa mode rest).
    + apply GzUngetcRepP.ranges_past;[apply GzipGetcRangeA.ranges;first [exact ranges|lia]|unfold gz_s32;lia].
    + split;[|split].
      * intros a hit away. apply changes;rewrite wa_unsigned by (pose proof (region a hit);lia).
        pose proof (region a hit) as extent. clear -extent image count top away.
        unfold writes,P.gz_state_w in *;cbn [outside];intuition lia.
      * intros a hit;apply shadow;pose proof (region a hit);lia.
      * intros id k listed mapped;apply shadow;specialize (bounds _ _ listed mapped);lia.
    + eapply (fields m mf p sp g cursor pa ma ia oa nx st jk hw ef rs fn ni no ao pad pad2 zr1 zr2);first [eassumption|lia].
  - intros _. split;[|exact laws]. apply (proj1 (GzGrowS_proof.rhinvE_past _ _ (conj (GzipGetcRangeA.read_invariant g (gz_have g) rh ltac:(lia)) msg) flag_ok)).
  - intros write. change (gz_mode g=GZ_WRITE) in write;unfold GZ_READ,GZ_WRITE in *;lia.
Qed.
