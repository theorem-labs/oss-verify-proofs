(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require MatOverlay.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg AddrPS RMallocTree ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocRep RMalloc_iface RMalloc_ifaceP ArmStmtS RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtZcE ZiStmtZcEQW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section RX.
Variable segs : list Segment.

Definition RX (m m' : mem) : Prop :=
  (forall a, MatOverlay.obyte segs m' a = MatOverlay.obyte segs m a) /\ (forall a, wview segs m' a = wview segs m a).

Lemma RX_sym : forall m m', RX m m' -> RX m' m.
Proof. intros m m' [H1 H2]. split; intros a; symmetry; [apply H1|apply H2]. Qed.

Lemma RX_refl : forall m, RX m m.
Proof. intros m. split; intros a; reflexivity. Qed.

Lemma RX_of_memR : forall lo n m m', MatOverlay.RW_R segs lo n -> MatOverlay.memR segs lo n m m' -> RX m m'.
Proof.
  intros lo n m m' RW H. split; intros a.
  - exact (MatOverlay.obyte_memR segs lo n RW m m' H a).
  - exact (MatOverlay.wview_memR segs lo n m m' H a).
Qed.

Lemma RX_mrd : forall m m', RX m m' -> forall a, mrd segs m' a = mrd segs m a.
Proof. intros m m' [H _] a. rewrite !MatOverlay.mrd_obyte. apply H. Qed.

Lemma RX_rdn : forall m m', RX m m' -> forall k a,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn segs m' a k = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn segs m a k.
Proof.
  intros m m' [H _] k. induction k as [|k IH]; intros a; [reflexivity|].
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.rdn].
  change (match m' a with Some b => Some b | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.seg_rom segs a end)
    with (MatOverlay.obyte segs m' a).
  change (match m a with Some b => Some b | None => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.seg_rom segs a end)
    with (MatOverlay.obyte segs m a).
  rewrite (H a), IH. reflexivity.
Qed.

Lemma RX_bytes_at : forall m m', RX m m' -> forall a bs, bytes_at segs m a bs -> bytes_at segs m' a bs.
Proof.
  intros m m' H a bs (B1 & B2 & B3). split; [exact B1|]. split; [exact B2|].
  intros i Hi. rewrite (RX_mrd m m' H). apply B3. exact Hi.
Qed.

Lemma RX_wr_at : forall m m', RX m m' -> forall a k, wr_at segs m a k -> wr_at segs m' a k.
Proof.
  intros m m' [_ H] a k (W1 & W2 & W3). split; [exact W1|]. split; [exact W2|].
  intros i Hi. rewrite H. apply W3. exact Hi.
Qed.

Lemma RX_cells_at : forall m m', RX m m' -> forall A cs, cells_at segs m A cs -> cells_at segs m' A cs.
Proof. intros m m' H A cs [W B]. split; [exact W|]. exact (RX_bytes_at m m' H A _ B). Qed.

Lemma RX_rw_cells : forall m m', RX m m' -> forall A cs, rw_cells segs m A cs -> rw_cells segs m' A cs.
Proof.
  intros m m' H A cs [C W]. split; [exact (RX_cells_at m m' H A cs C)| exact (RX_wr_at m m' H A _ W)].
Qed.

Lemma RX_ro_cells : forall m m', RX m m' -> forall A cs, ro_cells segs m A cs -> ro_cells segs m' A cs.
Proof. intros m m' H A cs C. exact (RX_cells_at m m' H A cs C). Qed.

Lemma RX_stk : forall m m', RX m m' -> forall lo hi, stk segs m lo hi -> stk segs m' lo hi.
Proof.
  intros m m' H lo hi (S1 & S2 & S3). split; [exact S1|]. split; [exact S2|].
  intros a Ha. destruct (S3 a Ha) as (W & b & Hb). destruct H as [Ho Hw]. split.
  - rewrite Hw. exact W.
  - exists b. rewrite MatOverlay.mrd_obyte in *. rewrite Ho. exact Hb.
Qed.

Lemma RX_cell : forall m m', RX m m' -> forall a w v, MemRel.cell segs m a w v -> MemRel.cell segs m' a w v.
Proof. intros m m' H a w v C. unfold MemRel.cell in *. rewrite (RX_rdn m m' H). exact C. Qed.

Lemma RX_cells : forall m m', RX m m' -> forall P st w k f, MemRel.cells segs m P st w k f -> MemRel.cells segs m' P st w k f.
Proof. intros m m' H P st w k f C i Hi. apply (RX_cell m m' H). exact (C i Hi). Qed.

Lemma RX_fields : forall m m', RX m m' -> forall S L vs, MemRel.fields segs m S L vs -> MemRel.fields segs m' S L vs.
Proof.
  intros m m' H S L. induction L as [|[o w] L IH]; intros vs F; destruct vs as [|v vs]; cbn in F |- *; try exact F.
  destruct F as [C F]. split; [exact (RX_cell m m' H _ _ _ C)| exact (IH vs F)].
Qed.

End RX.

 
Lemma memR_mem_inv_back_u : forall segs lo n m m', MatOverlay.memR segs lo n m m' -> mem_inv segs m' -> mem_inv segs m.
Proof.
  intros segs lo n m m' H I a b E. destruct (H a) as [E'|(_ & E1 & _)].
  - apply (I a b). rewrite E'. exact E.
  - rewrite E1 in E. discriminate.
Qed.

 
Lemma memR_raw_out : forall segs lo n m m', MatOverlay.memR segs lo n m m' ->
  forall a, ~ (lo <= bv_unsigned a < lo + n) -> m' a = m a.
Proof.
  intros segs lo n m m' H a Ha. destruct (H a) as [E|(Hin & _ & _)]; [exact E|].
  exfalso. apply Ha. unfold MatOverlay.inR in Hin. apply andb_prop in Hin as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma memR_munch_fw : forall segs lo n m m', MatOverlay.memR segs lo n m m' -> munch [(lo, lo + n)] m m'.
Proof. intros segs lo n m m' H x [Hx _]. apply (memR_raw_out segs lo n m m' H). exact Hx. Qed.

Lemma memR_munch_bw : forall segs lo n m m', MatOverlay.memR segs lo n m m' -> munch [(lo, lo + n)] m' m.
Proof. intros segs lo n m m' H x [Hx _]. symmetry. apply (memR_raw_out segs lo n m m' H). exact Hx. Qed.

Lemma memR_wmono_fw : forall segs lo n m m', MatOverlay.memR segs lo n m m' -> wmono segs m m'.
Proof. intros segs lo n m m' H x W. rewrite (MatOverlay.wview_memR segs lo n m m' H x). exact W. Qed.

Lemma memR_wmono_bw : forall segs lo n m m', MatOverlay.memR segs lo n m m' -> wmono segs m' m.
Proof. intros segs lo n m m' H x W. rewrite <- (MatOverlay.wview_memR segs lo n m m' H x). exact W. Qed.

 
Section RXP.
Context {rc : runConstT}.
#[local] Notation PS := DPSImg.psegsS.

Lemma RX_aef : forall T H AEFB AEFX (m m' : mem) d, RX PS m m' ->
  @VmRep.aef_cells T H PS AEFB AEFX m d -> @VmRep.aef_cells T H PS AEFB AEFX m' d.
Proof.
  intros T H AEFB AEFX m m' d X (A1 & A2 & A3 & rest & L & A4).
  split; [exact (RX_rw_cells PS m m' X _ _ A1)|]. split; [exact (RX_rw_cells PS m m' X _ _ A2)|].
  split; [exact (RX_rw_cells PS m m' X _ _ A3)|]. exists rest. split; [exact L| exact (RX_rw_cells PS m m' X _ _ A4)].
Qed.

Lemma RX_rauxv : forall (m m' : mem) B, RX PS m m' -> RMallocTree.rauxv_ok m B -> RMallocTree.rauxv_ok m' B.
Proof.
  intros m m' B X (av & vs & r & rnd & C & B1 & B2 & REST). exists av, vs, r, rnd.
  split; [exact (RX_rw_cells PS m m' X _ _ C)|]. split; [exact (RX_bytes_at PS m m' X _ _ B1)|].
  split; [exact (RX_bytes_at PS m m' X _ _ B2)| exact REST].
Qed.

Lemma RX_pad : forall (m m' : mem) inp, RX PS m m' -> InflPadPlace.pad_place PS m inp -> InflPadPlace.pad_place PS m' inp.
Proof. intros m m' inp X (pd & PB & BA). exists pd. split; [exact PB| exact (RX_bytes_at PS m m' X _ _ BA)]. Qed.

Lemma RX_cursors : forall (m m' : mem) pv ni ai no ao, RX PS m m' ->
  ZiStmt2DP.zi_cursors m pv ni ai no ao -> ZiStmt2DP.zi_cursors m' pv ni ai no ao.
Proof.
  intros m m' pv ni ai no ao X (C1 & C2 & C3 & C4).
  split; [exact (RX_rw_cells PS m m' X _ _ C1)|]. split; [exact (RX_rw_cells PS m m' X _ _ C2)|].
  split; [exact (RX_rw_cells PS m m' X _ _ C3)| exact (RX_rw_cells PS m m' X _ _ C4)].
Qed.

Lemma RX_zsrep : forall za zf (m m' : mem) pv S z, RX PS m m' -> ZRepP.zsrep_hz za zf m pv S z -> ZRepP.zsrep_hz za zf m' pv S z.
Proof.
  intros za zf m m' pv S z X ZS. unfold ZRepP.zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  split; [exact (RX_rw_cells PS m m' X _ _ C1)|]. split; [exact (RX_rw_cells PS m m' X _ _ C2)|].
  split; [exact (RX_rw_cells PS m m' X _ _ C3)|]. split; [exact (RX_rw_cells PS m m' X _ _ C4)|].
  split; [exact (RX_rw_cells PS m m' X _ _ C5)|]. split; [exact (RX_rw_cells PS m m' X _ _ C6)|].
  split; [exact (RX_rw_cells PS m m' X _ _ C7)|]. split; [exact (RX_rw_cells PS m m' X _ _ C8)|].
  split; [exists ma; split; [exact Ema| exact (RX_rw_cells PS m m' X _ _ C9)]|].
  split; [exists ni, ai, no, ao, rs;
          split; [exact (RX_rw_cells PS m m' X _ _ D1)|]; split; [exact (RX_rw_cells PS m m' X _ _ D2)|];
          split; [exact (RX_rw_cells PS m m' X _ _ D3)|]; split; [exact (RX_rw_cells PS m m' X _ _ D4)|];
          exact (RX_rw_cells PS m m' X _ _ D5)|].
  exact R.
Qed.

Lemma RX_srep_at : forall za zf hdr (m m' : mem) L HA pv z s S W h, RX PS m m' ->
  ZiRepP.srep_inf_at_hz za zf hdr m L HA pv z s S W h -> ZiRepP.srep_inf_at_hz za zf hdr m' L HA pv z s S W h.
Proof.
  intros za zf hdr m m' L HA pv z s S W h X SA. pose proof X as X6.
  unfold ZiRepP.srep_inf_at_hz in *.
  destruct SA as (ZS & GZ & SC & (A1 & A2 & A3) & WN & RG & BLK & (W1 & W2 & W3) & APt & IV).
  split; [exact (RX_zsrep za zf m m' pv S z X ZS)|]. split; [exact GZ|].
  split; [unfold IS6P.is6_scalars in *; exact (RX_fields _ m m' X6 _ _ _ SC)|].
  split; [unfold IS6P.is6_arrays, IS6P.is6_lensA, IS6P.is6_workA, IS6P.is6_codesA in *;
          split; [exact (RX_cells _ m m' X6 _ _ _ _ _ A1)| split; [exact (RX_cells _ m m' X6 _ _ _ _ _ A2)
                                                                 | exact (RX_cells _ m m' X6 _ _ _ _ _ A3)]]|].
  split; [intros WNZ; exact (RX_cells _ m m' X6 _ _ _ _ _ (WN WNZ))|].
  split; [exact RG|]. split; [exact BLK|].
  split; [unfold ZiRepP.isk_wr; split; [exact (RX_wr_at PS m m' X _ _ W1)|]; split;
          [intros WNZ; exact (RX_wr_at PS m m' X _ _ (W2 WNZ))| exact (RX_wr_at PS m m' X _ _ W3)]|].
  split; [exact APt| exact IV].
Qed.

Lemma RX_srep_hz : forall za zf hdr (m m' : mem) L HA pv z s, RX PS m m' ->
  ZiRepP.srep_inf_hz za zf hdr m L HA pv z s -> ZiRepP.srep_inf_hz za zf hdr m' L HA pv z s.
Proof.
  intros za zf hdr m m' L HA pv z s X (s' & SQ & S & W & h & SA). exists s'. split; [exact SQ|].
  exists S, W, h. exact (RX_srep_at za zf hdr m m' L HA pv z s' S W h X SA).
Qed.

Lemma RX_srep_h : forall hk (m m' : mem) L HA pv z s, RX PS m m' ->
  ZiRepP.srep_inf_h hk m L HA pv z s -> ZiRepP.srep_inf_h hk m' L HA pv z s.
Proof. intros hk. unfold ZiRepP.srep_inf_h. intros m m' L HA pv z s X. apply RX_srep_hz. exact X. Qed.

 
Definition IMGW (A n : Z) : Prop :=
  AddrPS.seg2_lo <= A /\ A + n <= AddrPS.img_hi /\ (A + n <= RMallocRep.RLIBC \/ RMallocRep.RCTX + 928 <= A)
  /\ (A + n <= RMallocRep.RSSP_GUARD \/ RMallocRep.RSSP_GUARD + 8 <= A)
  /\ (A + n <= RMallocRep.RGOT_SSP \/ RMallocRep.RGOT_SSP + 8 <= A).

 
Lemma IMGW_of_rw : forall A n, ZiStmtZcEQW.zi_out_rw_ok A n -> IMGW A n.
Proof.
  intros A n (H1 & H2 & H3 & H4 & H5 & H6). unfold IMGW.
  try unfold RMallocRep.RLIBC. try unfold RMallocRep.RCTX. try unfold RMallocRep.RSSP_GUARD. try unfold RMallocRep.RGOT_SSP.
  split; [lia|]. split; [exact H2|]. split; [exact H6|]. split; [exact H5|]. lia.
Qed.

Lemma IMGW_write_ok : forall A n L, IMGW A n -> RMalloc_iface.rclient_write_ok L (A, A + n).
Proof. intros A n L (H1 & H2 & H3 & H4 & H5). right. left. cbn [fst snd]. repeat split; assumption. Qed.

 
Lemma RHEAP_memR : forall outp n st L (m m' : mem), IMGW outp n -> MatOverlay.memR PS outp n m m' ->
  RMalloc_iface.RHEAP st L m -> RMalloc_iface.RHEAP st L m'.
Proof.
  intros outp n st L m m' IW H HP.
  apply (RMalloc_ifaceP.RHEAP_frame_proof st L m m' [(outp, outp + n)] HP
           (memR_munch_fw PS outp n m m' H) (memR_wmono_fw PS outp n m m' H)).
  constructor; [exact (IMGW_write_ok outp n L IW)| constructor].
Qed.

Lemma RHEAP_memR_back : forall outp n st L (m m' : mem), IMGW outp n -> MatOverlay.memR PS outp n m m' ->
  RMalloc_iface.RHEAP st L m' -> RMalloc_iface.RHEAP st L m.
Proof.
  intros outp n st L m m' IW H HP.
  apply (RMalloc_ifaceP.RHEAP_frame_proof st L m' m [(outp, outp + n)] HP
           (memR_munch_bw PS outp n m m' H) (memR_wmono_bw PS outp n m m' H)).
  constructor; [exact (IMGW_write_ok outp n L IW)| constructor].
Qed.

 
Lemma zi_hook_pre_mat : forall outp n d st LB LBL (m : mem) errv ra sp tp fc lo ab,
  MatOverlay.RW_R PS outp n -> IMGW outp n ->
  ZiStmt2DP.zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
  ZiStmt2DP.zi_hook_pre d st LB LBL (MatOverlay.materialize PS outp n m) errv ra sp tp fc lo ab.
Proof.
  intros outp n d st LB LBL m errv ra sp tp fc lo ab RW IW PRE.
  pose proof (MatOverlay.materialize_memR PS outp n m) as MR.
  pose proof (RX_of_memR PS outp n m _ RW MR) as X.
  unfold ZiStmt2DP.zi_hook_pre in *.
  destruct PRE as (HP & LR & AEF & ERR & AUX & MI & STK & REST).
  split; [exact (RHEAP_memR outp n st (LB ++ LBL) m _ IW MR HP)|]. split; [exact LR|].
  split; [exact (RX_aef _ _ _ _ m _ d X AEF)|]. split; [exact (RX_rw_cells PS m _ X _ _ ERR)|].
  split; [exact (RX_rauxv m _ ab X AUX)|]. split; [exact (MatOverlay.mem_inv_materialize PS outp n m MI)|].
  split; [exact (RX_stk PS m _ X _ _ STK)| exact REST].
Qed.

 
Lemma rpres_memR_back : forall outp n LB SP (Xs : Z -> Prop) (m mR mW : mem),
  (forall a, outp <= a < outp + n -> Xs a) ->
  MatOverlay.memR PS outp n mR mW ->
  PSpPres.rpres LB SP Xs (MatOverlay.materialize PS outp n m) mW -> PSpPres.rpres LB SP Xs m mR.
Proof.
  intros outp n LB SP Xs m mR mW RX0 MRf RP a Ha HC NX.
  assert (OUT : ~ (outp <= bv_unsigned (wa a) < outp + n)) by (rewrite wa_unsigned by lia; intros Hin; exact (NX (RX0 a Hin))).
  assert (IO : MatOverlay.inR outp n (wa a) = false).
  { unfold MatOverlay.inR. destruct (outp <=? bv_unsigned (wa a)) eqn:E1; destruct (bv_unsigned (wa a) <? outp + n) eqn:E2;
      try reflexivity. exfalso. apply OUT. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
  destruct (RP a Ha HC NX) as [E W].
  split.
  - rewrite (memR_raw_out PS outp n mR mW MRf (wa a) OUT) in E.
    rewrite E. exact (MatOverlay.materialize_out PS outp n m (wa a) IO).
  - intros Wm. rewrite <- (MatOverlay.wview_memR PS outp n mR mW MRf (wa a)). apply W.
    rewrite (MatOverlay.wview_memR PS outp n m _ (MatOverlay.materialize_memR PS outp n m) (wa a)). exact Wm.
Qed.

 
Lemma mapped_mat : forall outp n (m : mem) cs, 0 <= n -> Z.of_nat (cells_size cs) = n ->
  rw_cells PS m outp cs -> MemRel.mapped (MatOverlay.materialize PS outp n m) outp n.
Proof.
  intros outp n m cs N0 CS [_ (W0 & W1 & W2)] x Hx. rewrite CS in W1, W2.
  assert (Ex : x = wa (outp + (bv_unsigned x - outp))).
  { replace (outp + (bv_unsigned x - outp)) with (bv_unsigned x) by lia. unfold wa. symmetry. apply Z_to_bv_bv_unsigned. }
  apply MatOverlay.materialize_mapped.
  - unfold MatOverlay.inR. apply andb_true_intro. split; [apply Z.leb_le| apply Z.ltb_lt]; lia.
  - rewrite Ex. apply W2. lia.
Qed.

 
Lemma prelro_mat : forall outp n (m : mem),
  0 <= RDriver_iface.PRELRO_LO -> RDriver_iface.PRELRO_HI <= outp -> RDriver_iface.PRELRO_HI <= 2^64 ->
  ArmStmtS.prelro_cells0 m -> ArmStmtS.prelro_cells0 (MatOverlay.materialize PS outp n m).
Proof.
  intros outp n m HL HH H64 P a Ha. unfold ArmStmtS.prelro_cells0 in P.
  change (KLink.wz a) with (wa a). specialize (P a Ha). change (KLink.wz a) with (wa a) in P.
  assert (IO : MatOverlay.inR outp n (wa a) = false).
  { unfold MatOverlay.inR. rewrite wa_unsigned by (unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in *; lia).
    destruct (outp <=? a) eqn:E; [|reflexivity]. apply Z.leb_le in E. exfalso.
    unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in *. lia. }
  rewrite (MatOverlay.materialize_out PS outp n m (wa a) IO). exact P.
Qed.

 
Lemma memR_ms_MS : forall outp n u R F pc fc rv (mW ro : mem),
  MatOverlay.memR_ms PS outp n u (MS R F pc fc rv mW ro) ->
  u = MS R F pc fc rv (ms_mem u) ro /\ MatOverlay.memR PS outp n (ms_mem u) mW.
Proof.
  intros outp n [r f p sv rs c m0 ro0] R F pc fc rv mW ro (E1 & E2 & E3 & E4 & E5 & E6 & E7 & HM).
  cbn in E1, E2, E3, E4, E5, E6, E7, HM. subst. split; [reflexivity| exact HM].
Qed.

Lemma memR_ms_entry : forall outp n R F pc fc rv (m ro : mem),
  MatOverlay.memR_ms PS outp n (MS R F pc fc rv m ro) (MS R F pc fc rv (MatOverlay.materialize PS outp n m) ro).
Proof.
  intros outp n R F pc fc rv m ro. unfold MatOverlay.memR_ms, MS. cbn.
  repeat split; try reflexivity. exact (MatOverlay.materialize_memR PS outp n m).
Qed.

 
Lemma zi_hook_postE_back : forall outp n (Xs : Z -> Prop) d st LB LBL (m : mem)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
    (P : mem -> (N -> option MallocBlocks.block) -> list (N * (ProgDeps.bptr * Z)) -> list N -> Prop) u u',
  MatOverlay.RW_R PS outp n -> IMGW outp n -> (forall a, outp <= a < outp + n -> Xs a) ->
  (forall (m1 m1' : mem) L nb fr, MatOverlay.memR PS outp n m1 m1' -> P m1' L nb fr -> P m1 L nb fr) ->
  MatOverlay.memR_ms PS outp n u u' ->
  ZiStmtZcE.zi_hook_postE Xs d st LB LBL (MatOverlay.materialize PS outp n m)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P u' ->
  ZiStmtZcE.zi_hook_postE Xs d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P u.
Proof.
  intros outp n Xs d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P u u'
    RW IW RX0 PT HU HP.
  unfold ZiStmtZcE.zi_hook_postE in *.
  destruct HP as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & mW
                  & nb & NL & fr & LBL' & EMS & BRK & F0 & RC & ED & ERRN & AN & NBI & NBD & LR1 & LR2 & FRM
                  & RH & SO & AEF & MI & STK & ERR & AUX & RP & PP).
  subst u'. destruct (memR_ms_MS outp n u _ _ _ _ _ mW _ HU) as [EU MR].
  pose proof (RX_sym PS _ _ (RX_of_memR PS outp n _ _ RW MR)) as X.
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', (ms_mem u), nb, NL, fr, LBL'.
  split; [exact EU|]. split; [exact BRK|]. split; [exact F0|]. split; [exact RC|]. split; [exact ED|].
  split; [exact ERRN|]. split; [exact AN|]. split; [exact NBI|]. split; [exact NBD|]. split; [exact LR1|].
  split; [exact LR2|]. split; [exact FRM|].
  split; [exact (RHEAP_memR_back outp n st' _ _ _ IW MR RH)|]. split; [exact SO|].
  split; [exact (RX_aef _ _ _ _ mW _ d' X AEF)|].
  split; [exact (memR_mem_inv_back_u PS outp n _ _ MR MI)|].
  split; [exact (RX_stk PS mW _ X _ _ STK)|]. split; [exact (RX_rw_cells PS mW _ X _ _ ERR)|].
  split; [exact (RX_rauxv mW _ ab X AUX)|].
  split; [exact (rpres_memR_back outp n _ _ Xs m _ mW RX0 MR RP)|].
  exact (PT _ _ _ _ _ MR PP).
Qed.

End RXP.
