(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuelSPf SysState GzipReadAtSkipBufferModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzStateKeepA GzRepsCKeepA GzStateRewinA GzStateRebuildA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA A_hinsPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtSkipBufferWalkA.
Import ListNotations. Local Open Scope Z_scope.
Module P := GzStateP.
Module M := GzipReadAtSkipBufferModel.
Local Notation wz := (Z_to_bv 64).
Local Notation writes := GzipReadAtSkipBufferWalkA.writes.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).

Local Notation amount g := (Z.min (gz_have g) (gz_skip g)).
Local Notation moved := GzReadM.gz_skip_have_m.

Lemma fields m mid p sp g cursor pa ma ia oa nx st jk hw ef rs fn ni no ao pad pad2 zr1 zr2 :
  let cs:=fun h raw=>P.gz_cells h pa ma ia oa raw st jk hw ef rs fn ni no ao pad pad2 zr1 zr2 in
  rw_cells psegsAS m p (cs g nx) -> gz_ranges g -> gz_mode g=GZ_READ -> 0<gz_skip g /\ 0<gz_have g -> p+248<=sp-272 ->
  munch (writes sp p) m mid -> wmono psegsAS m mid -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS mid p [C4 (wz (gz_have g-amount g))] -> rw_cells psegsAS mid (p+8) [C8 (wz (cursor+amount g))] ->
  rw_cells psegsAS mid (p+16) [C8 (wz (gz_pos g+amount g))] -> rw_cells psegsAS mid (p+112) [C8 (wz (gz_skip g-amount g))] ->
  rw_cells psegsAS mid p (cs (moved g) (oa+gz_next g+amount g)).
Proof.
  intros cs initial ranges mode pending below changed wm pointer count next pos zero.
  assert (live:P.gz_next_live g=true) by (unfold P.gz_next_live,P.gz_rd;rewrite mode,Z.eqb_refl;apply Z.ltb_lt;lia).
  unfold cs,P.gz_cells,P.c4,P.c8 in initial |- *. rewrite live in initial.
  rdk_split_groups initial [1;1;1;1;18;1;9]%nat.
  assert (addr:wz cursor=wz (oa+gz_next g)) by (eapply A_hinsPfA.rw_cells_C8_eqHA;[exact pointer|eassumption]).
  pose proof (f_equal (fun w=>wz (bv_unsigned w+amount g)) addr) as advanced.
  cbn beta in advanced. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.unsigned_Z_to_bv_add in advanced. rewrite advanced in next.
  change (gz_next (moved g)) with (gz_next g+amount g).
  change (gz_have (moved g)) with (gz_have g-amount g). change (gz_skip (moved g)) with (gz_skip g-amount g).
  change (gz_pos (moved g)) with (SysState.s64 (gz_pos g+amount g)).
  pose proof (GzUngetcRepP.s64_skip_have g ranges) as position.
  rewrite position.
  replace (if P.gz_next_live (moved g) then oa+(gz_next g+amount g) else oa+gz_next g+amount g)
    with (oa+gz_next g+amount g) by (destruct (P.gz_next_live (moved g));ring).
  assert (keep:forall a cs', p<=a -> a+Z.of_nat (cells_size cs')<=p+248 ->
    (p+4<=a) -> (a+Z.of_nat (cells_size cs')<=p+8 \/ p+24<=a) ->
    (a+Z.of_nat (cells_size cs')<=p+112 \/ p+120<=a) ->
    rw_cells psegsAS m a cs' -> rw_cells psegsAS mid a cs').
  { intros a cs' start end_ have_ok next_ok skip_ok orig. eapply rw_cells_transport;[exact orig|exact changed|exact wm|].
    unfold writes;cbn [disjoint_from];intuition lia. }
  repeat match goal with
    | H:rw_cells _ m (p+?off) ?cells |- _ =>
      first [match off with 4 => idtac | 24 => idtac | 120 => idtac end;
        let new:=fresh "retained" in assert (new:rw_cells psegsAS mid (p+off) cells)
         by (apply keep;[lia|cbn [cells_size csize];lia|lia|cbn [cells_size csize];lia|cbn [cells_size csize];lia|exact H]);clear H]
  end.
  rdk_join_groups [1;1;1;1;18;1;9]%nat.
Qed.

Lemma represented {rc:runConstT} m mid lm p g sp cursor :
  GzStateA.gzrepA gd gi m lm p g -> gz_mode g=GZ_READ -> 0<gz_skip g /\ 0<gz_have g -> 0<=p -> p+248<=ATOP -> ATOP<=sp-272 ->
  (forall id k, In id (gz_ownedA g) -> lm id=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch (writes sp p) m mid -> wmono psegsAS m mid -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS mid p [C4 (wz (gz_have g-amount g))] -> rw_cells psegsAS mid (p+8) [C8 (wz (cursor+amount g))] ->
  rw_cells psegsAS mid (p+16) [C8 (wz (gz_pos g+amount g))] -> rw_cells psegsAS mid (p+112) [C8 (wz (gz_skip g-amount g))] ->
  GzStateA.gzrepA gd gi mid lm p (moved g).
Proof.
  intros rep mode pending low upper top bounds changes wm ptr count next pos zero.
  pose proof rep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad & pad2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & ranges & rest & buf & modes & apart & block).
  pose proof (@RunDraw.atop_range rc) as atop.
  assert (region:forall a,p<=a<p+248 \/ gz_blks_fpA lm (gz_ownedA g) a -> 0<=a<ATOP).
  { intros a [inside|(id & k & member & mapped & within)];[lia|specialize (bounds id k member mapped);lia]. }
  assert (shadow:forall a,0<=a<=ATOP -> mid (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a fit. assert (band:SHB<=shadow_of a<HIGHMEM_LO)
      by (unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    pose proof block as (_ & _ & area). apply changes;rewrite wa_unsigned by (unfold SHB,HIGHMEM_LO in band;lia).
    unfold writes;cbn [outside];unfold amem_rng,HIGHMEM_LO,SHB in area,band. pose proof (@ATOP_lo rc). unfold ATOP_MIN in *. intuition lia. }
  eapply (GzStateRebuildA.gzrepA_rebuild gd gi m mid lm p g (moved g) pa ma ia oa (oa+gz_next g+amount g)
     st jk hw ef rs fn ni no ao pad pad2 zr1 zr2);try eassumption.
  - apply GzStateKeepA.gz_defrep_frame_of_keepA,GzRepsCKeepA.gz_defrepCA_keepA.
  - apply GzStateKeepA.gz_infrep_frame_of_keepA,GzRepsCKeepA.gz_infrepCA_keepA.
  - repeat split;try reflexivity;now left.
  - eapply GzStateRewinA.gzrestA_rewin_out;try solve [exact rest|reflexivity].
    unfold P.gz_win_in,gz_out_live. change (gz_mode (moved g)) with (gz_mode g).
    change (gz_have (moved g)) with (gz_have g-amount g). change (gz_next (moved g)) with (gz_next g+amount g).
    rewrite mode,Z.eqb_refl,(proj2 (Z.ltb_lt 0 (gz_have g)) ltac:(lia)).
    destruct (0<?gz_have g-amount g);[right;cbn [fst snd];lia|now left].
  - apply GzUngetcRepP.ranges_skip_have;exact ranges.
  - split;[|split].
    + intros a hit away. apply changes;rewrite wa_unsigned by (pose proof (region a hit);lia).
      unfold writes,P.gz_state_w in *;cbn [outside];pose proof (region a hit);intuition lia.
    + intros a hit;apply shadow;pose proof (region a hit);lia.
    + intros id k listed mapped;apply shadow;specialize (bounds _ _ listed mapped);lia.
  - eapply (fields m mid p sp g cursor pa ma ia oa nx st jk hw ef rs fn ni no ao pad pad2 zr1 zr2);first [eassumption|lia].
Qed.

Lemma consumed {rc:runConstT} m mid d lib p g sp cursor :
  let lm:=bmapA (DState.d_blocks d) lib in
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<gz_skip g /\ 0<gz_have g -> 0<=p -> p+248<=ATOP -> ATOP<=sp-272 ->
  (forall id k, In id (gz_ownedA g) -> lm id=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch (writes sp p) m mid -> wmono psegsAS m mid -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS mid p [C4 (wz (gz_have g-amount g))] -> rw_cells psegsAS mid (p+8) [C8 (wz (cursor+amount g))] ->
  rw_cells psegsAS mid (p+16) [C8 (wz (gz_pos g+amount g))] -> rw_cells psegsAS mid (p+112) [C8 (wz (gz_skip g-amount g))] ->
  handle mid d lib p (moved g).
Proof.
  intros lm [[rep [rd wr]] own] mode pending low upper top bounds changed wm pointer count next pos skip.
  split;[|exact own]. split.
  - eapply represented;first [eassumption|lia].
  - split.
    + intros _. destruct (rd mode) as [rh other]. exact (conj (GzReadFuelSPf.skip_have_rhinv g rh ltac:(lia)) other).
    + intros write. change (gz_mode g=GZ_WRITE) in write. unfold GZ_WRITE,GZ_READ in *;lia.
Qed.

Lemma updated {rc:runConstT} m mid d lib p g sp cursor :
  let lm:=bmapA (DState.d_blocks d) lib in
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<gz_skip g<=gz_have g -> 0<=p -> p+248<=ATOP -> ATOP<=sp-272 ->
  (forall id k, In id (gz_ownedA g) -> lm id=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP) ->
  munch (writes sp p) m mid -> wmono psegsAS m mid -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS mid p [C4 (wz (gz_have g-gz_skip g))] -> rw_cells psegsAS mid (p+8) [C8 (wz (cursor+gz_skip g))] ->
  rw_cells psegsAS mid (p+16) [C8 (wz (gz_pos g+gz_skip g))] -> rw_cells psegsAS mid (p+112) [C8 (wz 0)] ->
  handle mid d lib p (M.skipped g).
Proof.
  intros lm initial mode pending low upper top bounds changes wm ptr count next pos clear.
  rewrite <-M.skip_have by lia. eapply consumed;try solve [eassumption|lia].
  all: rewrite Z.min_r by lia;try rewrite Z.sub_diag;assumption.
Qed.
