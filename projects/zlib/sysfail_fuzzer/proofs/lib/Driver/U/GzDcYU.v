(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadRunPf GzReadFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzAvailPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzDcXU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section DcYU.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

 
Lemma cells_eq_on : forall (m m' : mem) A cs, rw_cells psegsUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegsUS m' A cs.
Proof using.
  intros m m' A cs RW H.
  refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells
            (fun a => a < A \/ A + Z.of_nat (cells_size cs) <= a) m m' A cs _ RW _).
  - intros a Ha Hn. pose proof (H a ltac:(lia)) as E. split; [exact E|].
    intros W. unfold wview in *. rewrite E. exact W.
  - intros a Ha. lia.
Qed.

 
Lemma cells_swap : forall (m : mem) A cs1 cs2, rw_cells psegsUS m A cs1 -> cells_wf cs2 ->
  cells_bytes cs2 = cells_bytes cs1 -> cells_size cs2 = cells_size cs1 -> rw_cells psegsUS m A cs2.
Proof using.
  intros m A cs1 cs2 H W2 EB ES. unfold Step.rw_cells, Cells.cells_at in *. destruct H as [[W1 B1] R1].
  split; [split; [exact W2| rewrite EB; exact B1]| rewrite ES; exact R1].
Qed.

Lemma wa_u : forall a, 0 <= a < 2^64 -> bv_unsigned (Mem.wa a) = a.
Proof using. intros a Ha. unfold Mem.wa. apply unsigned_lit. lia. Qed.

 
Definition guser (ret : Z) (acc : list Z) (g : gzst) : gzst :=
  if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 (gz_set_have (Z.of_nat (length acc)) g))
  else gz_set_have (Z.of_nat (length acc)) g.

Lemma guser_have0 : forall ret acc g, gz_have g = 0 -> gz_set_have 0 (guser ret acc g) = GzDcXU.xgU ret g.
Proof using.
  intros ret acc [] H. cbn in H. subst. unfold guser, GzDcXU.xgU. destruct (ret =? 1); reflexivity.
Qed.

Lemma ranges_xg : forall ret g, gz_ranges g -> gz_ranges (GzDcXU.xgU ret g).
Proof using.
  intros ret g H. unfold GzDcXU.xgU. destruct (ret =? 1); [|exact H].
  unfold gz_ranges, gz_bytes_ok, gz_posbound in *. cbn.
  unfold gz_u32, gz_s32, gz_s64, LOOK, GZ_OFF_MAX in *. intuition lia.
Qed.

Lemma rhinv_xg : forall ret g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (GzDcXU.xgU ret g).
Proof using.
  intros ret g H. unfold GzDcXU.xgU. destruct (ret =? 1); [|exact H].
  apply GzReadRunPf.rhinv_set_how_look. apply GzReadRunPf.rhinv_set_junk. exact H.
Qed.

 
Lemma gzrep_rebuild_o : forall (m m' : mem) L p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gzrep psegsUS gz_defrep gz_infrep m L p g -> gz_self g' = gz_self g -> (forall b, In b (gz_owned g') -> In b (gz_owned g)) ->
  gzrest psegsUS gz_defrep gz_infrep m L p g' pa ma ia oa ->
  gz_ranges g' -> (gz_bufs g' = false -> gz_in g' = None /\ gz_out g' = None) ->
  (gz_mode g' = GZ_READ \/ gz_mode g' = GZ_WRITE) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Frame.wmono psegsUS m m' ->
  (forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g) a) -> ~ gz_state_w p a -> m' (wa a) = m (wa a)) ->
  rw_cells psegsUS m' p (gz_cells g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gzrep psegsUS gz_defrep gz_infrep m' L p g'.
Proof using FDH FIH.
  intros m m' L p g g' pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep Es Hown Hrest
         Hrg Hbf Hmd L1 L2 L3 L4 Hmono Ha0 Hc.
  destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                    q1 & q2 & q3 & q4 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap).
  assert (Hap' : gz_apart L g' p).
  { intros b k Hb Hk. exact (Hap b k (Hown b Hb) Hk). }
  assert (Ha : forall a, (p <= a < p + 248 \/ gz_blks_fp L (gz_owned g') a) -> ~ gz_state_w p a ->
               m' (wa a) = m (wa a)).
  { intros a [Hp|(b & k & Hb & Hk & Hr)] Hw; apply Ha0; try exact Hw; [left; exact Hp|].
    right. exists b, k. split; [exact (Hown b Hb)|]. split; [exact Hk| exact Hr]. }
  exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [rewrite Es; exact Hs|].
  split; [exact Hc|].
  split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
  split; [exact Hrg|].
  split; [exact (GzStateRebuildP.gzrest_munch_fp psegsUS gz_defrep gz_infrep m m' L p g' pa ma ia oa
                   FDH FIH Hrest Hap' Hmono Ha)|].
  split; [exact Hbf|]. split; [exact Hmd|]. exact Hap'.
Qed.

 
Definition gout (ret : Z) (acc : list Z) (g : gzst) : gzst :=
  let g2 := match gz_out g with
            | Some (bo, oo) => gz_set_x (Z.of_nat (length acc)) 0 (gz_pos g)
                                 (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g)
            | None => gz_set_have (Z.of_nat (length acc)) g
            end in
  if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 g2) else g2.

Section DcPost.
  Context {rc : runConstT}.
  Variable p : Z.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.

   
  Definition rep_hnX (m : mem) (L : N -> option block) (g : gzst) (h nx : Z) : Prop :=
    exists m0, gzrep psegsUS gz_defrep gz_infrep m0 L p (gz_set_have 0 g) /\ rw_cells psegsUS m p [C4 (wz h)]
      /\ rw_cells psegsUS m (p + 8) [C8 (wz nx)]
      /\ (forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) -> m x = m0 x).

   
  Definition xbit (x : word) : bool :=
    ((p <=? bv_unsigned x) && (bv_unsigned x <? p + 4)) || ((p + 8 <=? bv_unsigned x) && (bv_unsigned x <? p + 16)).
  Definition mixm (m m' : mem) : mem := fun x => if xbit x then m x else m' x.

  Lemma xbit_true : forall x, xbit x = true <-> (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16).
  Proof using HPB.
    intros x. unfold xbit. rewrite orb_true_iff, !andb_true_iff, !Z.leb_le, !Z.ltb_lt. tauto.
  Qed.

  Lemma mix_wmono : forall m m', Frame.wmono psegsUS m m' -> Frame.wmono psegsUS m (mixm m m').
  Proof using.
    intros m m' WM x H. unfold wview in *. unfold mixm.
    destruct (xbit x); [exact H|]. pose proof (WM x) as W. unfold wview in W. exact (W H).
  Qed.

   
  Lemma user_post : forall (ret had b0 : Z) (acc : list Z) (g : gzst) (m m' : mem) (L : N -> option block)
      (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte),
    blk_is L (gz_self g) p 248 ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa -> (gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> gz_apart L g p ->
    (forall b k, In b (gz_owned g) -> L b = Some k -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= 2^64) ->
    gz_have g = 0 -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_msgok g ->
    GzReadRun.gz_rdWB g -> gz_how g <> COPY ->
    (exists junk : list byte,
       rw_cells psegsUS m b0 [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]) ->
    (forall a, b0 <= a < b0 + had -> ~ (p <= a < p + 248)) ->
    0 <= Z.of_nat (length acc) <= had -> 0 <= b0 -> b0 + had < 2^64 ->
    Frame.wmono psegsUS m m' -> (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) ->
    rw_cells psegsUS m' p (C4 (wz (Z.of_nat (length acc))) :: CB 4 pad1 :: C8 (wz b0)
                      :: skipn 3 (gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni
                                    (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)) ->
    rep_hnX m' L (guser ret acc g) (Z.of_nat (length acc)) b0
    /\ GzReadM.gz_rhinv (gz_set_have 0 (guser ret acc g))
    /\ GzReadRun.gz_wq (guser ret acc g) /\ GzReadRun.gz_ui (guser ret acc g)
    /\ gz_have (guser ret acc g) = Z.of_nat (length acc)
    /\ rw_cells psegsUS m' b0 [CB (length acc) (map (Z_to_bv 8) acc)]
    /\ (gz_how (guser ret acc g) = COPY -> gz_avail_in (guser ret acc g) = 0)
    /\ GzReadRun.gz_msgok (guser ret acc g) /\ GzReadRun.gz_rdWB (guser ret acc g)
    /\ (exists junk : list byte, rw_cells psegsUS m' b0 [CB (Z.to_nat had) junk]).
  Proof using FDH FIH HPB.
    intros ret had b0 acc g m m' L pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2 BI Hc L1 L2 L3 L4 RG RS BF MD AP
      BND HV RH WQ UI MO RW HW (junk & OB) OAP HA HB0 HBH WM HM Hc'.
    set (h := Z.of_nat (length acc)) in *.
    set (no := b0 + h) in *. set (ao := had - h) in *.
    set (m0 := mixm m m').
     
    change (C4 (wz h) :: CB 4 pad1 :: C8 (wz b0) :: skipn 3 (gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni
              no ao pad1 pad2 zr1 zr2))
      with ([C4 (wz h)] ++ [CB 4 pad1] ++ [C8 (wz b0)] ++ skipn 3 (gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef
              rs fn ni no ao pad1 pad2 zr1 zr2)) in Hc'.
    apply GzAvailPfU.rw_cells_split2 in Hc' as (C1' & R1').
    replace (p + Z.of_nat (cells_size [C4 (wz h)])) with (p + 4) in R1' by (cbn; lia).
    apply GzAvailPfU.rw_cells_split2 in R1' as (C2' & R2').
    replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) in R2' by (cbn; lia).
    apply GzAvailPfU.rw_cells_split2 in R2' as (C3' & C4').
    replace (p + 8 + Z.of_nat (cells_size [C8 (wz b0)])) with (p + 16) in C4' by (cbn; lia).
     
    change (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      with ([c4 (gz_have g)] ++ [CB 4 pad1] ++ [c8 (if gz_next_live g then oa + gz_next g else nx)]
            ++ skipn 3 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) in Hc.
    pose proof Hc as Hc0.
    apply GzAvailPfU.rw_cells_split2 in Hc0 as (D1 & S1).
    replace (p + Z.of_nat (cells_size [c4 (gz_have g)])) with (p + 4) in S1 by (cbn; lia).
    apply GzAvailPfU.rw_cells_split2 in S1 as (_ & S2).
    replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) in S2 by (cbn; lia).
    apply GzAvailPfU.rw_cells_split2 in S2 as (D3 & _).
     
    assert (M0x : forall a, (p <= a < p + 4 \/ p + 8 <= a < p + 16) -> m0 (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha. unfold m0, mixm. assert (Hx : xbit (Mem.wa a) = true).
      { apply xbit_true. rewrite wa_u by lia. exact Ha. }
      rewrite Hx. reflexivity. }
    assert (M0o : forall x : word, ~ (p <= bv_unsigned x < p + 4 \/ p + 8 <= bv_unsigned x < p + 16) -> m0 x = m' x).
    { intros x Hx. unfold m0, mixm. destruct (xbit x) eqn:E; [| reflexivity].
      exfalso. apply Hx. apply xbit_true. exact E. }
     
    assert (Hcx : rw_cells psegsUS m0 p (gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { assert (E3 : gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                   = [c4 (gz_have g)] ++ [CB 4 pad1] ++ [c8 (if gz_next_live g then oa + gz_next g else nx)]
                     ++ skipn 3 (gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
        by (unfold GzDcXU.xgU; destruct (ret =? 1); reflexivity).
      rewrite E3.
      apply GzAvailPfU.rw_cells_join2.
      - apply (cells_eq_on m m0 p _ D1). intros a Ha. cbn in Ha. apply M0x. lia.
      - replace (p + Z.of_nat (cells_size [c4 (gz_have g)])) with (p + 4) by (cbn; lia).
        apply GzAvailPfU.rw_cells_join2.
        + apply (cells_eq_on m' m0 (p + 4) _ C2'). intros a Ha. cbn in Ha.
          apply M0o. rewrite wa_u by lia. lia.
        + replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) by (cbn; lia).
          apply GzAvailPfU.rw_cells_join2.
          * apply (cells_eq_on m m0 (p + 8) _ D3). intros a Ha. cbn in Ha. apply M0x. lia.
          * replace (p + 8 + Z.of_nat (cells_size [c8 (if gz_next_live g then oa + gz_next g else nx)])) with (p + 16)
              by (cbn; lia).
            apply (cells_eq_on m' m0 (p + 16) _ C4'). intros a Ha.
            assert (SZ : cells_size (skipn 3 (gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni no ao pad1
                                                pad2 zr1 zr2)) = 232%nat)
              by (unfold GzDcXU.xgU; destruct (ret =? 1); reflexivity).
            rewrite SZ in Ha. apply M0o. rewrite wa_u by lia. lia. }
     
    assert (REP0 : gzrep psegsUS gz_defrep gz_infrep m0 L p (GzDcXU.xgU ret g)).
    { assert (Hrep : gzrep psegsUS gz_defrep gz_infrep m L p g).
      { exists pa, ma, ia, oa, nx, st', jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
        split; [exact BI|]. split; [exact Hc|]. exact (conj L1 (conj L2 (conj L3 (conj L4 (conj RG (conj RS
          (conj BF (conj MD AP)))))))). }
      apply (GzStateRebuildP.gzrep_rebuild psegsUS gz_defrep gz_infrep m m0 L p g (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni
               no ao pad1 pad2 zr1 zr2 FDH FIH Hrep).
      - unfold GzStateRebuildP.gz_same_blocks, GzDcXU.xgU. destruct (ret =? 1); cbn; repeat split; left; reflexivity.
      - unfold GzDcXU.xgU. destruct (ret =? 1); exact RS.
      - exact (ranges_xg ret g RG).
      - unfold GzDcXU.xgU. destruct (ret =? 1); exact BF.
      - unfold GzDcXU.xgU. destruct (ret =? 1); exact MD.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - exact (mix_wmono m m' WM).
      - intros a Ha Hw.
        assert (A64 : 0 <= a < 2^64).
        { destruct Ha as [Ha|(b & k & Hb & Hk & Ha)]; [lia|].
          destruct (BND b k Hb Hk) as (B1 & B2). lia. }
        assert (Aout : ~ (p <= a < p + 76)).
        { destruct Ha as [Ha|(b & k & Hb & Hk & Ha)].
          - unfold gz_state_w in Hw. lia.
          - destruct (AP b k Hb Hk) as [E|E]; lia. }
        destruct (xbit (Mem.wa a)) eqn:E.
        + unfold m0, mixm. rewrite E. reflexivity.
        + unfold m0, mixm. rewrite E. apply HM. rewrite wa_u by exact A64. exact Aout.
      - exact Hcx. }
     
    assert (OB' : forall a, b0 <= a < b0 + had -> m' (Mem.wa a) = m (Mem.wa a)).
    { intros a Ha. apply HM. rewrite wa_u by lia. pose proof (OAP a Ha). lia. }
    pose proof OB as OB0.
    change [CB (length acc) (zbytes acc); CB (Z.to_nat ao) junk] with ([CB (length acc) (zbytes acc)] ++ [CB (Z.to_nat ao) junk])
      in OB0.
    apply GzAvailPfU.rw_cells_split2 in OB0 as (OB1 & _).
    split.
    { exists m0. rewrite (guser_have0 ret acc g HV). split; [exact REP0|].
      split; [exact C1'|]. split; [exact C3'|].
      intros x Hx. symmetry. exact (M0o x Hx). }
    split; [rewrite (guser_have0 ret acc g HV); exact (rhinv_xg ret g RH)|].
    split; [unfold guser; destruct (ret =? 1); exact WQ|].
    split; [unfold guser; destruct (ret =? 1); exact UI|].
    split; [unfold guser; destruct (ret =? 1); reflexivity|].
    split.
    { apply (cells_eq_on m m' b0 _ OB1). intros a Ha. cbn [cells_size csize] in Ha. apply OB'. unfold h in HA. lia. }
    split.
    { unfold guser. destruct (ret =? 1); cbn [gz_how gz_set_how gz_set_junk gz_set_have]; intros E.
      - exfalso. unfold LOOK, COPY in E. lia.
      - exfalso. exact (HW E). }
    split; [unfold guser; destruct (ret =? 1); exact MO|].
    split; [unfold guser; destruct (ret =? 1); exact RW|].
    exists (zbytes acc ++ junk).
    assert (LJ : length junk = Z.to_nat ao).
    { destruct OB as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (_ & W2 & _). exact W2. }
    apply (cells_eq_on m m' b0 _); [| intros a Ha; cbn [cells_size csize] in Ha; apply OB'; lia].
    apply (cells_swap m b0 _ _ OB).
    - cbn [cells_wf cell_wf]. split; [| exact I].
      unfold zbytes. rewrite length_app, length_map, LJ. unfold ao, h in *. lia.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
    - cbn [cells_size csize]. unfold ao, h in *. lia.
  Qed.

  Lemma out_post : forall (ret had b0 : Z) (acc : list Z) (g : gzst) (m m' : mem) (L : N -> option block)
      (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte) (bo : N) (oo : list Z) (k : block),
    blk_is L (gz_self g) p 248 ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                       (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> gz_apart L g p ->
    (forall b k, In b (gz_owned g) -> L b = Some k -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= 2^64) ->
    gz_have g = 0 -> GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_msgok g ->
    GzReadRun.gz_rdWB g -> gz_how g <> COPY ->
    (exists junk : list byte,
       rw_cells psegsUS m b0 [CB (length acc) (zbytes acc); CB (Z.to_nat (had - Z.of_nat (length acc))) junk]) ->
    0 <= Z.of_nat (length acc) <= had ->
    gz_out g = Some (bo, oo) -> L bo = Some k -> blk_addr k = b0 -> had <= Z.of_nat (length oo) ->
    Z.of_nat (length oo) = 2 * gz_size g -> 0 < gz_size g -> had < 2^31 ->
    Forall (fun c => 0 <= c < 256) acc ->
    0 <= gz_pos g + Z.of_nat (length acc) -> gz_pos g + gz_skip g + Z.of_nat (length acc) <= GZ_OFF_MAX ->
    Frame.wmono psegsUS m m' -> (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) ->
    rw_cells psegsUS m' p (C4 (wz (Z.of_nat (length acc))) :: CB 4 pad1 :: C8 (wz b0)
                      :: skipn 3 (gz_cells (GzDcXU.xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni
                                    (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)) ->
    gzrep psegsUS gz_defrep gz_infrep m' L p (gout ret acc g) /\ GzReadM.gz_rhinv (gout ret acc g)
    /\ GzReadRun.gz_wq (gout ret acc g) /\ GzReadRun.gz_ui (gout ret acc g)
    /\ (gz_how (gout ret acc g) = COPY -> gz_avail_in (gout ret acc g) = 0)
    /\ GzReadRun.gz_msgok (gout ret acc g) /\ GzReadRun.gz_rdWB (gout ret acc g).
  Proof using FDH FIH HPB.
    intros ret had b0 acc g m m' L pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2 bo oo k BI Hc L1 L2 L3 L4 RG RS
      MD AP BND HV RH WQ UI MO RW HW (junk & OB) HA EO EK EA HLO LO2 S0 H31 BY PB1 PB2 WM HM Hc'.
    set (h := Z.of_nat (length acc)) in *.
    set (no := b0 + h) in *. set (ao := had - h) in *.
    set (gx := gz_set_x h 0 (gz_pos g) (gz_set_out (Some (bo, GzReadM.write_at oo 0 acc)) g)).
    assert (EG : gout ret acc g = if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx)
      by (unfold gout; rewrite EO; reflexivity).
    rewrite EG.
    assert (RD : (gz_mode g =? GZ_READ) = true) by (destruct RH as (M & _); rewrite M; apply Z.eqb_refl).
     
    assert (BUFT : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); reflexivity).
    pose proof RS as (RP & RC & RM & RB & RSt).
    destruct (RB BUFT) as (HI & HO).
    rewrite EO in HO. destruct HO as ((k' & Ek' & Ea' & Hks') & _ & _ & j1 & j2 & HWB).
    rewrite EK in Ek'. injection Ek' as <-. subst oa.
     
    assert (OLg : gz_out_live g = (0, 0)) by (unfold gz_out_live; rewrite RD, HV; reflexivity).
    rewrite OLg in HWB. cbn [fst snd] in HWB.
    change [CB (Z.to_nat 0) j1; CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0)); CB (length oo - Z.to_nat 0) j2]
      with ([CB (Z.to_nat 0) j1] ++ [CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))] ++ [CB (length oo - Z.to_nat 0) j2])
      in HWB.
    apply GzAvailPfU.rw_cells_split2 in HWB as (HEAD1 & HWB2).
    apply GzAvailPfU.rw_cells_split2 in HWB2 as (_ & WHOLE).
    replace (blk_addr k + Z.of_nat (cells_size [CB (Z.to_nat 0) j1])
             + Z.of_nat (cells_size [CB (Z.to_nat (0 - 0)) (zbytes (gz_slice oo 0 0))])) with (blk_addr k) in WHOLE
      by (cbn; lia).
    assert (LJ2 : length j2 = length oo).
    { destruct WHOLE as [[W _] _]. cbn [cells_wf cell_wf] in W. destruct W as (W & _). rewrite W. cbn. lia. }
    assert (TAIL : rw_cells psegsUS m (blk_addr k + h) [CB (length oo - Z.to_nat h) (skipn (length acc) j2)]).
    { assert (W2 : rw_cells psegsUS m (blk_addr k) ([CB (length acc) (firstn (length acc) j2)]
                                               ++ [CB (length oo - Z.to_nat h) (skipn (length acc) j2)])).
      { apply (cells_swap m (blk_addr k) _ _ WHOLE).
        - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn, LJ2. unfold h in *.
          split; [lia|]. split; [lia| exact I].
        - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. exact (firstn_skipn (length acc) j2).
        - cbn [cells_size csize app]. unfold h in *. lia. }
      apply GzAvailPfU.rw_cells_split2 in W2 as (_ & W2).
      replace (blk_addr k + Z.of_nat (cells_size [CB (length acc) (firstn (length acc) j2)])) with (blk_addr k + h) in W2
        by (cbn; unfold h; lia).
      exact W2. }
    pose proof OB as OB0.
    change [CB (length acc) (zbytes acc); CB (Z.to_nat ao) junk] with ([CB (length acc) (zbytes acc)] ++ [CB (Z.to_nat ao) junk])
      in OB0.
    apply GzAvailPfU.rw_cells_split2 in OB0 as (OB1 & _). rewrite <- EA in OB1.
     
    assert (REP : gzrep psegsUS gz_defrep gz_infrep m' L p (if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx)).
    { assert (BF0 : gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
        by (intros Hb; rewrite Hb in BUFT; discriminate BUFT).
      assert (Hrep : gzrep psegsUS gz_defrep gz_infrep m L p g).
      { exists pa, ma, ia, (blk_addr k), nx, st', jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
        split; [exact BI|]. split; [exact Hc|]. exact (conj L1 (conj L2 (conj L3 (conj L4 (conj RG (conj RS
          (conj BF0 (conj MD AP)))))))). }
      assert (LW : length (GzReadM.write_at oo 0 acc) = length oo) by exact (GzReadFacts.write_at_length oo 0%nat acc).
      assert (SL : gz_slice (GzReadM.write_at oo 0 acc) 0 h = acc).
      { unfold h. replace (Z.of_nat (length acc)) with (Z.of_nat (0 + length acc)) by reflexivity.
        rewrite (GzReadFacts.write_at_slice0 oo 0%nat acc ltac:(lia)). reflexivity. }
      assert (WF : Forall (fun c => 0 <= c < 256) (GzReadM.write_at oo 0 acc)).
      { apply GzReadRunPf.write_at_Forall; [| exact BY].
        destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BO & _).
        destruct BO as (_ & _ & _ & BO). rewrite EO in BO. exact BO. }
      apply (gzrep_rebuild_o m m' L p g _ pa ma ia (blk_addr k) b0 st' jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep).
      - destruct (ret =? 1); reflexivity.
      - intros b Hb. assert (EOW : gz_owned (if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx) = gz_owned g)
          by (unfold gz_owned, gz_blks, gx; destruct (ret =? 1); cbn; rewrite EO; reflexivity).
        rewrite EOW in Hb. exact Hb.
      -  
        assert (OL : gz_out_live gx = (0, h)).
        { unfold gz_out_live, gx. cbn. rewrite RD. destruct (0 <? h) eqn:E; [reflexivity|].
          apply Z.ltb_ge in E. unfold h in *. f_equal. lia. }
        assert (Hrx : gzrest psegsUS gz_defrep gz_infrep m L p gx pa ma ia (blk_addr k)).
        { refine (conj RP (conj RC (conj RM (conj _ RSt)))).
          intros _. split; [exact HI|].
          rewrite OL. unfold gx. cbn [fst snd gz_out gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out].
          split; [exists k; split; [exact EK|]; split; [reflexivity| rewrite LW; exact Hks']|].
          split; [unfold h; lia|]. split; [rewrite LW; unfold h in *; lia|].
          exists j1, (skipn (length acc) j2). rewrite SL. rewrite LW.
          change [CB (Z.to_nat 0) j1; CB (Z.to_nat (h - 0)) (zbytes acc); CB (length oo - Z.to_nat h) (skipn (length acc) j2)]
            with ([CB (Z.to_nat 0) j1] ++ [CB (Z.to_nat (h - 0)) (zbytes acc)]
                  ++ [CB (length oo - Z.to_nat h) (skipn (length acc) j2)]).
          apply GzAvailPfU.rw_cells_join2; [exact HEAD1|].
          replace (blk_addr k + Z.of_nat (cells_size [CB (Z.to_nat 0) j1])) with (blk_addr k) by (cbn; lia).
          apply GzAvailPfU.rw_cells_join2.
          - replace (Z.to_nat (h - 0)) with (length acc) by (unfold h; lia). exact OB1.
          - replace (blk_addr k + Z.of_nat (cells_size [CB (Z.to_nat (h - 0)) (zbytes acc)])) with (blk_addr k + h)
              by (cbn [cells_size csize]; unfold h; lia).
            exact TAIL. }
        destruct (ret =? 1); exact Hrx.
      -  
        unfold gz_ranges, gz_bytes_ok, gz_posbound in RG |- *.
        destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17
                        & R18 & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & ((P1 & P2) & P3)).
        unfold gx. unfold gz_u32, gz_s32, gz_s64, LOOK, GZ_OFF_MAX in R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12,
          R13, R14, R15, R16, R17, R18, R19, R20, R21, P3, PB2 |- *.
        destruct (ret =? 1).
        + cbn. (repeat split); first [assumption | exact WF | unfold h in *; lia].
        + cbn. (repeat split); first [assumption | exact WF | unfold h in *; lia].
      - intros Hb. exfalso. revert Hb. unfold gz_bufs, gx. destruct (ret =? 1); cbn;
          rewrite (proj2 (Z.eqb_neq (gz_size g) 0) ltac:(lia)); intros E; discriminate E.
      - destruct (ret =? 1); exact MD.
      - exact L1.
      - exact L2.
      - exact L3.
      - exact L4.
      - exact WM.
      - intros a Ha Hw.
        assert (A64 : 0 <= a < 2^64).
        { destruct Ha as [Ha|(b & k2 & Hb & Hk & Ha)]; [lia|].
          destruct (BND b k2 Hb Hk) as (B1 & B2). lia. }
        apply HM. rewrite wa_u by exact A64.
        destruct Ha as [Ha|(b & k2 & Hb & Hk & Ha)].
        + unfold gz_state_w in Hw. lia.
        + destruct (AP b k2 Hb Hk) as [E|E]; lia.
      - assert (E3 : gz_cells (if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 gx) else gx) pa ma ia (blk_addr k) b0 st'
                       jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                     = C4 (wz h) :: CB 4 pad1 :: C8 (wz b0)
                       :: skipn 3 (gz_cells (GzDcXU.xgU ret g) pa ma ia (blk_addr k) nx st' jk hw ef rs fn ni no ao pad1 pad2
                                     zr1 zr2)).
        { unfold gx, GzDcXU.xgU, gz_cells, gz_next_live, gz_rd, c4, c8.
          destruct (ret =? 1); cbn [gz_set_how gz_set_junk gz_set_x gz_set_pos gz_set_next gz_set_have gz_set_out
                                     gz_have gz_next gz_mode skipn];
            rewrite RD; destruct (0 <? h); rewrite ?EA, ?Z.add_0_r; reflexivity. }
        rewrite E3. exact Hc'. }
    split; [exact REP|].
    split.
    { assert (RX : GzReadM.gz_rhinv gx)
        by exact (GzReadRunPf.rhinv_out_x g bo oo acc RH S0 EO ltac:(unfold h in *; lia)).
      destruct (ret =? 1); [apply GzReadRunPf.rhinv_set_how_look; apply GzReadRunPf.rhinv_set_junk|]; exact RX. }
    split; [destruct (ret =? 1); exact WQ|].
    split; [destruct (ret =? 1); exact UI|].
    split.
    { unfold gx. destruct (ret =? 1); cbn [gz_how gz_set_how gz_set_junk gz_set_x gz_set_pos gz_set_next gz_set_have
                                              gz_set_out];
        intros E.
      - exfalso. unfold LOOK, COPY in E. lia.
      - exfalso. exact (HW E). }
    split; [destruct (ret =? 1); exact MO|].
    destruct (ret =? 1); exact RW.
  Qed.
End DcPost.

End DcYU.
