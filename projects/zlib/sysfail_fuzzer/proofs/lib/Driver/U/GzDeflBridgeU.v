(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzRheapLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmt2DU ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface GzRheapGapU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame InitMem.
Open Scope Z_scope.

 
Definition gz_dupd (g : gzst) (z' : ZIface.zstrm) (ds' : DeflateState.deflate_state) (o : list Z) (c : Z) : gzst :=
  let no := GzWrite_m.ptr_off (gz_next_out g) in
  let g1 := fst (GzWrite_m.in_adv g [] c) in
  gz_set_strm (GzDef z' ds')
    (gz_set_out (GzWrite_m.buf_set (gz_out g1) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_out g1)) no o))
       (gz_set_next_out (GpBuf (no + GzWrite_m.zlen o)) (gz_set_avail_out (gz_avail_out g1 - GzWrite_m.zlen o) g1))).

 
Lemma gz_dupd_mode : forall g z' ds' o c, gz_mode (gz_dupd g z' ds' o c) = gz_mode g.
Proof. reflexivity. Qed.
Lemma gz_dupd_next : forall g z' ds' o c, gz_next (gz_dupd g z' ds' o c) = gz_next g.
Proof. reflexivity. Qed.
Lemma gz_dupd_strm : forall g z' ds' o c, gz_strm (gz_dupd g z' ds' o c) = GzDef z' ds'.
Proof. reflexivity. Qed.
Lemma gz_dupd_next_out : forall g z' ds' o c,
  gz_next_out (gz_dupd g z' ds' o c) = GpBuf (GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o).
Proof. reflexivity. Qed.
Lemma gz_dupd_path : forall g z' ds' o c, gz_path (gz_dupd g z' ds' o c) = gz_path g.
Proof. reflexivity. Qed.
Lemma gz_dupd_size : forall g z' ds' o c, gz_size (gz_dupd g z' ds' o c) = gz_size g.
Proof. reflexivity. Qed.
Lemma gz_dupd_pos : forall g z' ds' o c, gz_pos (gz_dupd g z' ds' o c) = gz_pos g.
Proof. reflexivity. Qed.
Lemma gz_dupd_skip : forall g z' ds' o c, gz_skip (gz_dupd g z' ds' o c) = gz_skip g.
Proof. reflexivity. Qed.
Lemma gz_dupd_have : forall g z' ds' o c, gz_have (gz_dupd g z' ds' o c) = gz_have g.
Proof. reflexivity. Qed.
Lemma gz_dupd_msg : forall g z' ds' o c, gz_msg (gz_dupd g z' ds' o c) = gz_msg g.
Proof. reflexivity. Qed.
Lemma gz_dupd_in : forall g z' ds' o c, gz_in (gz_dupd g z' ds' o c) = gz_in g.
Proof. reflexivity. Qed.
Lemma gz_dupd_out : forall g z' ds' o c,
  gz_out (gz_dupd g z' ds' o c)
  = GzWrite_m.buf_set (gz_out g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_out g)) (GzWrite_m.ptr_off (gz_next_out g)) o).
Proof. reflexivity. Qed.

 
Lemma Forall_firstn_dU : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (firstn n l).
Proof.
  intros P n; induction n as [|n IH]; intros l H; [constructor|].
  destruct l as [|x l]; [constructor|]. inversion H; subst. cbn [firstn]. constructor; [assumption| apply IH; assumption].
Qed.
Lemma Forall_skipn_dU : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
Proof.
  intros P n; induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|x l]; [constructor|]. inversion H; subst. cbn [skipn]. apply IH; assumption.
Qed.

 
 
Lemma rw_cells_CB_regain_dU : forall (m m' : mem) a n j,
  rw_cells psegsUS m a [CB n j] -> wmono psegsUS m m' -> (a + Z.of_nat n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_lo \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_hi <= a) ->
  exists j', rw_cells psegsUS m' a [CB n j'].
Proof.
  intros m m' a n j R W HA.
  pose proof (u8arr_of_rw_cells psegsUS m a n j R) as U.
  pose proof R as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [Hn _].
  destruct U as [Hb Hw].
  destruct Hw as (W0 & W1 & WH).
  assert (PR : forall x, a <= x < a + Z.of_nat (length j) -> exists b, mrd psegsUS m' (wa x) = Some b).
  { intros x Hx.
    pose proof (WH (x - a) ltac:(lia)) as H. replace (a + (x - a)) with x in H by lia.
    apply W in H.
    assert (UA : bv_unsigned (wa x) = x) by (unfold wa; rewrite unsigned_lit; [reflexivity| lia]).
    rewrite (ref_wview_overlay m' (wa x)) in H by (rewrite UA; lia).
    rewrite (ref_mrd_overlay m' (wa x)) by (rewrite UA; lia).
    destruct (m' (wa x)) as [b|]; [exists b; reflexivity| congruence]. }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRheapLawsU.bytes_of_present m' (length j) a ltac:(lia) ltac:(lia) PR) as (bs & Lb & Hb').
  exists bs. subst n. rewrite <- Lb.
  apply rw_cells_of_u8arr. split; [exact Hb'|].
  split; [lia|]. split; [lia|]. intros i Hi. apply W. apply WH. lia.
Qed.

 
Lemma disjoint_blk_ivls_dU : forall (L : N -> option block) (ids : list N) a n,
  (forall b k, In b ids -> L b = Some k -> a + n <= blk_addr k \/ blk_addr k + blk_size k <= a) ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.blk_ivls L ids) a n.
Proof.
  intros L ids a n H. induction ids as [|b ids IH]; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.blk_ivls flat_map]; [exact I|].
  destruct (L b) as [k|] eqn:Lb.
  - cbn [app disjoint_from]. split.
    + destruct (H b k ltac:(left; reflexivity) Lb); cbn [fst snd]; lia.
    + apply IH. intros b' k' Hb' Lk'. exact (H b' k' ltac:(right; exact Hb') Lk').
  - cbn [app]. apply IH. intros b' k' Hb' Lk'. exact (H b' k' ltac:(right; exact Hb') Lk').
Qed.

Lemma disjoint_from_app_dU : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof.
  induction W1 as [|[lo hi] W1 IH]; intros W2 a n H1 H2; cbn [app disjoint_from] in *; [exact H2|].
  destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH W2 a n H1b H2)].
Qed.

 
Lemma rw_cells_split_dU : forall m A l1 l2, rw_cells psegsUS m A (l1 ++ l2) ->
  rw_cells psegsUS m A l1 /\ rw_cells psegsUS m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros m A l1 l2 [[W B] R].
  apply cells_wf_app in W as [W1 W2]. rewrite cells_bytes_app in B. apply bytes_at_app in B as [B1 B2].
  rewrite (cells_bytes_length l1 W1) in B2. rewrite cells_size_app in R.
  split; (split; [split; assumption |]); (eapply wr_at_sub; [exact R | lia | lia]).
Qed.

Lemma rw_cells_app_dU : forall m A l1 l2, rw_cells psegsUS m A l1 -> rw_cells psegsUS m (A + Z.of_nat (cells_size l1)) l2 ->
  rw_cells psegsUS m A (l1 ++ l2).
Proof.
  intros m A l1 l2 [[W1 B1] R1] [[W2 B2] R2].
  split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length l1 W1). exact B2.
  - rewrite cells_size_app. destruct R1 as (Ra & Rb & Rc). destruct R2 as (Sa & Sb & Sc).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (cells_size l1))) as [L|G].
    + apply Rc. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size l1) + (i - Z.of_nat (cells_size l1))) by lia. apply Sc. lia.
Qed.

Lemma rw_cells_mid_dU : forall m A pre c post,
  rw_cells psegsUS m A (pre ++ c :: post) -> rw_cells psegsUS m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A pre c post H. destruct (rw_cells_split_dU m A pre (c :: post) H) as [_ H2].
  change (c :: post) with ([c] ++ post) in H2. exact (proj1 (rw_cells_split_dU m _ [c] post H2)).
Qed.

 
Lemma rw_cells_CB2_merge_dU : forall m A n1 b1 n2 b2,
  rw_cells psegsUS m A [CB n1 b1; CB n2 b2] -> rw_cells psegsUS m A [CB (n1 + n2) (b1 ++ b2)].
Proof.
  intros m A n1 b1 n2 b2 [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as (E1 & E2 & _).
  split; [split|].
  - cbn. split; [rewrite length_app; lia| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in Hb |- *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. replace (n1 + n2 + 0)%nat with (n1 + (n2 + 0))%nat by lia. exact Hw.
Qed.

Lemma rw_cells_CB2_split_dU : forall m A n1 b1 n2 b2,
  length b1 = n1 -> rw_cells psegsUS m A [CB (n1 + n2) (b1 ++ b2)] -> rw_cells psegsUS m A [CB n1 b1; CB n2 b2].
Proof.
  intros m A n1 b1 n2 b2 L1 [[Hwf Hb] Hw]. cbn in Hwf. destruct Hwf as (E & _). rewrite length_app in E.
  split; [split|].
  - cbn. split; [exact L1|]. split; [lia| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in Hb |- *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. replace (n1 + (n2 + 0))%nat with (n1 + n2 + 0)%nat by lia. exact Hw.
Qed.

 
Lemma splice_length_dU : forall (l o : list Z) q, 0 <= q -> q + GzWrite_m.zlen o <= GzWrite_m.zlen l ->
  length (GzWrite_m.splice l q o) = length l.
Proof.
  intros l o q Q0 QL. unfold GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip, GzWrite_m.zlen in *.
  rewrite !length_app, length_firstn, length_skipn. lia.
Qed.

Lemma slice_splice_end_dU : forall (l o : list Z) lo q, 0 <= lo <= q -> q + GzWrite_m.zlen o <= GzWrite_m.zlen l ->
  gz_slice (GzWrite_m.splice l q o) lo (q + GzWrite_m.zlen o) = gz_slice l lo q ++ o.
Proof.
  intros l o lo q LQ QL. unfold gz_slice, GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip, GzWrite_m.zlen in *.
  assert (FL : length (firstn (Z.to_nat q) l) = Z.to_nat q) by (rewrite length_firstn; lia).
  rewrite skipn_app. rewrite FL.
  replace (Z.to_nat lo - Z.to_nat q)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite firstn_app. rewrite length_skipn, FL.
  rewrite (firstn_all2 (skipn (Z.to_nat lo) (firstn (Z.to_nat q) l))) by (rewrite length_skipn, FL; lia).
  replace (Z.to_nat (q + Z.of_nat (length o) - lo) - (Z.to_nat q - Z.to_nat lo))%nat with (length o) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  f_equal. rewrite firstn_skipn_comm. f_equal. f_equal. lia.
Qed.



Lemma buf_ok_out_dupd_dU : forall (m m' : mem) L b os oa lo q o ao junk' W,
  GzStateP.buf_ok psegsUS m L (Some (b, os)) oa lo q ->
  ao = GzWrite_m.zlen os - q -> GzWrite_m.zlen o <= ao ->
  munch W m m' -> wmono psegsUS m m' -> disjoint_from W oa q ->
  rw_cells psegsUS m' (oa + q) [CB (length o) (Stdio.to_bytes o); CB (Z.to_nat (ao - GzWrite_m.zlen o)) junk'] ->
  GzStateP.buf_ok psegsUS m' L (Some (b, GzWrite_m.splice os q o)) oa lo (q + GzWrite_m.zlen o).
Proof.
  intros m m' L b os oa lo q o ao junk' W (BI & (L0 & LQ) & QL & j1 & j2 & R) EA OL MU WM DJ RO.
  assert (SL : length (GzWrite_m.splice os q o) = length os) by (apply splice_length_dU; unfold GzWrite_m.zlen in *; lia).
  unfold GzWrite_m.zlen in *.
  split; [rewrite SL; exact BI|].
  split; [lia|]. split; [rewrite SL; lia|].
  change [CB (Z.to_nat lo) j1; CB (Z.to_nat (q - lo)) (GzStateP.zbytes (gz_slice os lo q)); CB (length os - Z.to_nat q) j2]
    with ([CB (Z.to_nat lo) j1; CB (Z.to_nat (q - lo)) (GzStateP.zbytes (gz_slice os lo q))]
          ++ [CB (length os - Z.to_nat q) j2]) in R.
  destruct (rw_cells_split_dU m oa _ _ R) as [RP _].
  assert (SZP : Z.of_nat (cells_size [CB (Z.to_nat lo) j1; CB (Z.to_nat (q - lo)) (GzStateP.zbytes (gz_slice os lo q))]) = q)
    by (cbn [cells_size csize]; lia).
  assert (RP' : rw_cells psegsUS m' oa [CB (Z.to_nat lo) j1; CB (Z.to_nat (q - lo)) (GzStateP.zbytes (gz_slice os lo q))]).
  { eapply rw_cells_transport; [exact RP | exact MU | exact WM |]. rewrite SZP. exact DJ. }
  pose proof (rw_cells_app_dU m' oa _ _ RP' ltac:(rewrite SZP; exact RO)) as RA.
  change ([CB (Z.to_nat lo) j1; CB (Z.to_nat (q - lo)) (GzStateP.zbytes (gz_slice os lo q))]
          ++ [CB (length o) (Stdio.to_bytes o); CB (Z.to_nat (ao - Z.of_nat (length o))) junk'])
    with ([CB (Z.to_nat lo) j1] ++ ([CB (Z.to_nat (q - lo)) (GzStateP.zbytes (gz_slice os lo q));
            CB (length o) (Stdio.to_bytes o)] ++ [CB (Z.to_nat (ao - Z.of_nat (length o))) junk'])) in RA.
  destruct (rw_cells_split_dU m' oa _ _ RA) as [R1 R23].
  destruct (rw_cells_split_dU m' _ _ _ R23) as [R2 R3].
  pose proof (rw_cells_CB2_merge_dU m' _ _ _ _ _ R2) as R2m.
  exists j1, junk'.
  rewrite (slice_splice_end_dU os o lo q ltac:(lia) ltac:(unfold GzWrite_m.zlen; lia)).
  unfold GzStateP.zbytes. rewrite map_app.
  change (map (Z_to_bv 8) o) with (Stdio.to_bytes o).
  change [CB (Z.to_nat lo) j1; CB (Z.to_nat (q + Z.of_nat (length o) - lo))
            (map (Z_to_bv 8) (gz_slice os lo q) ++ Stdio.to_bytes o);
          CB (length (GzWrite_m.splice os q o) - Z.to_nat (q + Z.of_nat (length o))) junk']
    with ([CB (Z.to_nat lo) j1] ++ ([CB (Z.to_nat (q + Z.of_nat (length o) - lo))
            (map (Z_to_bv 8) (gz_slice os lo q) ++ Stdio.to_bytes o)]
          ++ [CB (length (GzWrite_m.splice os q o) - Z.to_nat (q + Z.of_nat (length o))) junk'])).
  apply rw_cells_app_dU; [exact R1|].
  apply rw_cells_app_dU.
  - replace (Z.to_nat (q + Z.of_nat (length o) - lo)) with (Z.to_nat (q - lo) + length o)%nat by lia. exact R2m.
  - rewrite SL. replace (length os - Z.to_nat (q + Z.of_nat (length o)))%nat with (Z.to_nat (ao - Z.of_nat (length o))) by lia.
    match goal with |- rw_cells _ _ ?a _ => match type of R3 with rw_cells _ _ ?b _ => replace a with b by (cbn [cells_size csize]; lia) end end.
    exact R3.
Qed.

 
Lemma rw_cells_CB_cut_dU : forall m A n bs k, (k <= n)%nat ->
  rw_cells psegsUS m A [CB n bs] -> rw_cells psegsUS m A [CB k (firstn k bs); CB (n - k) (skipn k bs)].
Proof.
  intros m A n bs k K R. pose proof R as [[Hwf _] _]. cbn in Hwf. destruct Hwf as (E & _).
  apply rw_cells_CB2_split_dU; [rewrite length_firstn; lia|].
  rewrite firstn_skipn. replace (k + (n - k))%nat with n by lia. exact R.
Qed.

 
Lemma buf_ok_sub_dU : forall (m : mem) L b s a lo hi lo' hi',
  GzStateP.buf_ok psegsUS m L (Some (b, s)) a lo hi ->
  0 <= lo' <= hi' -> hi' <= Z.of_nat (length s) -> (lo' = hi' \/ (lo <= lo' /\ hi' <= hi)) ->
  GzStateP.buf_ok psegsUS m L (Some (b, s)) a lo' hi'.
Proof.
  intros m L b s a lo hi lo' hi' (BI & (L0 & LH) & HL & j1 & j2 & R) R0 R1 CASE.
  split; [exact BI|]. split; [lia|]. split; [lia|].
  pose proof R as [[Hwf _] _]. cbn in Hwf. destruct Hwf as (E1 & E2 & E3 & _).
  unfold GzStateP.zbytes in *.
   
  change [CB (Z.to_nat lo) j1; CB (Z.to_nat (hi - lo)) (map (Z_to_bv 8) (gz_slice s lo hi)); CB (length s - Z.to_nat hi) j2]
    with ([CB (Z.to_nat lo) j1; CB (Z.to_nat (hi - lo)) (map (Z_to_bv 8) (gz_slice s lo hi))]
          ++ [CB (length s - Z.to_nat hi) j2]) in R.
  destruct (rw_cells_split_dU m a _ _ R) as [Ra Rb].
  pose proof (rw_cells_CB2_merge_dU m a _ _ _ _ Ra) as Ram.
  cbn [cells_size csize] in Rb.
  replace (a + Z.of_nat (Z.to_nat lo + (Z.to_nat (hi - lo) + 0))) with (a + Z.of_nat (Z.to_nat lo + Z.to_nat (hi - lo))) in Rb
    by (f_equal; f_equal; lia).
  pose proof (rw_cells_app_dU m a _ _ Ram ltac:(cbn [cells_size csize]; rewrite Nat.add_0_r; exact Rb)) as Rall.
  pose proof (rw_cells_CB2_merge_dU m a _ _ _ _ Rall) as RW.
  set (whole := (j1 ++ map (Z_to_bv 8) (gz_slice s lo hi)) ++ j2) in RW.
  set (N := (Z.to_nat lo + Z.to_nat (hi - lo) + (length s - Z.to_nat hi))%nat) in RW.
  assert (EN : N = length s) by (unfold N; lia).
  assert (LW : length whole = length s).
  { unfold whole. rewrite !length_app, length_map. unfold gz_slice. rewrite length_firstn, length_skipn. lia. }
   
  pose proof (rw_cells_CB_cut_dU m a N whole (Z.to_nat lo') ltac:(unfold N; lia) RW) as C1.
  change [CB (Z.to_nat lo') (firstn (Z.to_nat lo') whole); CB (N - Z.to_nat lo') (skipn (Z.to_nat lo') whole)]
    with ([CB (Z.to_nat lo') (firstn (Z.to_nat lo') whole)] ++ [CB (N - Z.to_nat lo') (skipn (Z.to_nat lo') whole)]) in C1.
  destruct (rw_cells_split_dU m a _ _ C1) as [C1a C1b].
  assert (KC : (Z.to_nat (hi' - lo') <= N - Z.to_nat lo')%nat) by (unfold N; lia).
  pose proof (rw_cells_CB_cut_dU m _ (N - Z.to_nat lo') (skipn (Z.to_nat lo') whole) (Z.to_nat (hi' - lo')) KC C1b) as C2.
  exists (firstn (Z.to_nat lo') whole), (skipn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') whole)).
  assert (MID : firstn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') whole) = map (Z_to_bv 8) (gz_slice s lo' hi')).
  { destruct CASE as [EQ| (LL & HH)].
    - subst hi'. replace (lo' - lo') with 0 by lia. cbn [Z.to_nat firstn]. unfold gz_slice.
      replace (lo' - lo') with 0 by lia. reflexivity.
    - unfold whole. rewrite <- app_assoc.
      rewrite skipn_app. replace (Z.to_nat lo' - length j1)%nat with (Z.to_nat lo' - Z.to_nat lo)%nat by (clear - E1; lia).
      rewrite (skipn_all2 j1) by lia. cbn [app].
      rewrite skipn_app. rewrite firstn_app. rewrite length_skipn, length_map.
      assert (LS : length (gz_slice s lo hi) = Z.to_nat (hi - lo))
        by (unfold gz_slice; rewrite length_firstn, length_skipn; clear - HL L0 LH; lia).
      rewrite LS.
      replace (Z.to_nat (hi' - lo') - (Z.to_nat (hi - lo) - (Z.to_nat lo' - Z.to_nat lo)))%nat with 0%nat
        by (clear - LL HH R0 L0 LH; lia).
      rewrite firstn_O, app_nil_r.
      rewrite skipn_map, firstn_map. f_equal.
      unfold gz_slice. rewrite skipn_firstn_comm, firstn_firstn, skipn_skipn.
      rewrite (Nat.min_l (Z.to_nat (hi' - lo'))) by lia.
      replace (Z.to_nat lo' - Z.to_nat lo + Z.to_nat lo)%nat with (Z.to_nat lo') by lia. reflexivity. }
  rewrite <- MID.
  change [CB (Z.to_nat lo') (firstn (Z.to_nat lo') whole);
          CB (Z.to_nat (hi' - lo')) (firstn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') whole));
          CB (length s - Z.to_nat hi') (skipn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') whole))]
    with ([CB (Z.to_nat lo') (firstn (Z.to_nat lo') whole)]
          ++ [CB (Z.to_nat (hi' - lo')) (firstn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') whole));
              CB (length s - Z.to_nat hi') (skipn (Z.to_nat (hi' - lo')) (skipn (Z.to_nat lo') whole))]).
  apply rw_cells_app_dU; [exact C1a|].
  rewrite EN in C2. replace (length s - Z.to_nat hi')%nat with (length s - Z.to_nat lo' - Z.to_nat (hi' - lo'))%nat
    by (clear - R0 R1; lia).
  exact C2.
Qed.

 
Definition gzc_pre_dU (g : gzst) (pa ma ia oa nx st jk hw ef rs fn : Z) (pad1 pad2 : list byte) : list cell :=
  [GzStateP.c4 (gz_have g); CB 4 pad1; GzStateP.c8 (if GzStateP.gz_next_live g then oa + gz_next g else nx);
   GzStateP.c8 (gz_pos g); GzStateP.c4 (gz_mode g); GzStateP.c4 (gz_fd g); GzStateP.c8 pa; GzStateP.c4 (gz_size g);
   GzStateP.c4 (gz_want g); GzStateP.c8 ia; GzStateP.c8 oa; GzStateP.c4 (gz_direct g);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk); GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw);
   GzStateP.c4 (gz_again g); GzStateP.c8 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef); GzStateP.c4 (gz_past g);
   GzStateP.c4 (gz_level g); GzStateP.c4 (gz_strategy g);
   GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs);
   GzStateP.c4 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn);
   GzStateP.c8 (gz_skip g); GzStateP.c4 (gz_err g); CB 4 pad2; GzStateP.c8 ma].
Definition gzc_suf_dU (g : gzst) (ia oa ni no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [GzStateP.c8 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)); GzStateP.c4 (gz_avail_in g);
   CB 12 zr1; GzStateP.c8 (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no);
   GzStateP.c4 (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].

Lemma gz_cells_split_dU : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
  = gzc_pre_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 ++ gzc_suf_dU g ia oa ni no ao zr1 zr2.
Proof. reflexivity. Qed.

Lemma gzc_pre_dupd_dU : forall g z' ds' o c pa ma ia oa nx st jk hw ef rs fn pad1 pad2,
  gzc_pre_dU (gz_dupd g z' ds' o c) pa ma ia oa nx st jk hw ef rs fn pad1 pad2
  = gzc_pre_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2.
Proof. reflexivity. Qed.

Lemma gzc_pre_size_dU : forall g pa ma ia oa nx st jk hw ef rs fn pad1 pad2, length pad1 = 4%nat -> length pad2 = 4%nat ->
  cells_size (gzc_pre_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2) = 136%nat.
Proof. intros. reflexivity. Qed.



Lemma gz_cells_dupd_dU : forall (m m' : mem) p g z' ds' o c pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    (W : list (Z * Z)) (NI : Z),
  rw_cells psegsUS m p (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  munch W m m' -> wmono psegsUS m m' -> disjoint_from W p 136 -> (p + 248 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_lo \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_hi <= p) ->
  rw_cells psegsUS m' (p + 136) [C8 (Z_to_bv 64 NI)] ->
  rw_cells psegsUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g - c))] ->
  rw_cells psegsUS m' (p + 160) [C8 (Z_to_bv 64 (oa + GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o))] ->
  rw_cells psegsUS m' (p + 168) [C4 (Z_to_bv 64 (gz_avail_out g - GzWrite_m.zlen o))] ->
  (gz_avail_in g - c <> 0 -> NI = GzStateP.gz_ptr_val ia (GzWrite_m.ptr_add (gz_next_in g) c)) ->
  exists ni' no' ao' zr1' zr2', length zr1' = 12%nat /\ length zr2' = 76%nat /\
    rw_cells psegsUS m' p (GzStateP.gz_cells (gz_dupd g z' ds' o c) pa ma ia oa nx st jk hw ef rs fn ni' no' ao' pad1 pad2
                            zr1' zr2').
Proof.
  intros m m' p g z' ds' o c pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 W NI
    H LP1 LP2 LZ1 LZ2 MU WM DJ HP CNI CAI CNO CAO ENI.
  rewrite gz_cells_split_dU in H. destruct (rw_cells_split_dU m p _ _ H) as [HPRE HSUF].
  rewrite (gzc_pre_size_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 LP1 LP2) in HSUF.
  change (Z.of_nat 136) with 136 in HSUF.
  assert (PRE' : rw_cells psegsUS m' p (gzc_pre_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2)).
  { eapply rw_cells_transport; [exact HPRE | exact MU | exact WM |].
    rewrite (gzc_pre_size_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 LP1 LP2). exact DJ. }
  unfold gzc_suf_dU in HSUF.
  pose proof (rw_cells_mid_dU m (p + 136) [_; _] _ _ HSUF) as Z1.
  pose proof (rw_cells_mid_dU m (p + 136) [_; _; _; _; _] _ [] HSUF) as Z2.
  match type of Z1 with rw_cells _ _ ?a _ => replace a with (p + 148) in Z1 by (cbn; lia) end.
  match type of Z2 with rw_cells _ _ ?a _ => replace a with (p + 172) in Z2 by (cbn; lia) end.
  destruct (rw_cells_CB_regain_dU m m' (p + 148) 12 zr1 Z1 WM ltac:(change (Z.of_nat 12) with 12; lia)) as (zr1' & Z1').
  destruct (rw_cells_CB_regain_dU m m' (p + 172) 76 zr2 Z2 WM ltac:(change (Z.of_nat 76) with 76; lia)) as (zr2' & Z2').
  pose proof (rw_cells_bound psegsUS _ _ _ Z1') as _.
  assert (L1' : length zr1' = 12%nat) by (destruct Z1' as [[Hw _] _]; cbn in Hw; exact (proj1 Hw)).
  assert (L2' : length zr2' = 76%nat) by (destruct Z2' as [[Hw _] _]; cbn in Hw; exact (proj1 Hw)).
  exists NI, (oa + GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o), (gz_avail_out g - GzWrite_m.zlen o), zr1', zr2'.
  split; [exact L1'|]. split; [exact L2'|].
  rewrite gz_cells_split_dU, gzc_pre_dupd_dU.
  apply rw_cells_app_dU; [exact PRE'|].
  rewrite (gzc_pre_size_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 LP1 LP2). change (Z.of_nat 136) with 136.
  unfold gzc_suf_dU.
   
  assert (EIN : GzStateP.c8 (if gz_avail_in (gz_dupd g z' ds' o c) =? 0 then NI
                             else GzStateP.gz_ptr_val ia (gz_next_in (gz_dupd g z' ds' o c))) = C8 (Z_to_bv 64 NI)).
  { assert (AV : gz_avail_in (gz_dupd g z' ds' o c) = gz_avail_in g - c) by reflexivity.
    assert (NXI : gz_next_in (gz_dupd g z' ds' o c) = GzWrite_m.ptr_add (gz_next_in g) c) by reflexivity.
    rewrite AV, NXI. unfold GzStateP.c8.
    destruct (Z.eqb_spec (gz_avail_in g - c) 0) as [E|E]; [reflexivity|]. rewrite (ENI E). reflexivity. }
  rewrite EIN.
  change [C8 (Z_to_bv 64 NI); _; _; _; _; _] with ([C8 (Z_to_bv 64 NI)] ++ [GzStateP.c4 (gz_avail_in (gz_dupd g z' ds' o c));
    CB 12 zr1'; GzStateP.c8 (if GzStateP.gz_has_def (gz_dupd g z' ds' o c)
                              then GzStateP.gz_ptr_val oa (gz_next_out (gz_dupd g z' ds' o c))
                              else oa + GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o);
    GzStateP.c4 (GzStateP.pick (GzStateP.gz_has_def (gz_dupd g z' ds' o c)) (gz_avail_out (gz_dupd g z' ds' o c))
                   (gz_avail_out g - GzWrite_m.zlen o)); CB 76 zr2']).
  apply rw_cells_app_dU; [exact CNI|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (p + 136 + 8) with (p + 144) by lia.
  change [GzStateP.c4 _; _; _; _; _] with ([GzStateP.c4 (gz_avail_in g - c)] ++ [CB 12 zr1';
    GzStateP.c8 (GzStateP.gz_ptr_val oa (GpBuf (GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o)));
    GzStateP.c4 (gz_avail_out g - GzWrite_m.zlen o); CB 76 zr2']).
  apply rw_cells_app_dU; [exact CAI|]. cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (p + 144 + 4) with (p + 148) by lia.
  change [CB 12 zr1'; _; _; _] with ([CB 12 zr1'] ++ [GzStateP.c8 (GzStateP.gz_ptr_val oa (GpBuf (GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o)));
    GzStateP.c4 (gz_avail_out g - GzWrite_m.zlen o); CB 76 zr2']).
  apply rw_cells_app_dU; [exact Z1'|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (p + 148 + 12) with (p + 160) by lia.
  assert (ENO : GzStateP.c8 (GzStateP.gz_ptr_val oa (GpBuf (GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o)))
                = C8 (Z_to_bv 64 (oa + GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o))).
  { unfold GzStateP.c8, GzStateP.gz_ptr_val. f_equal. f_equal. lia. }
  rewrite ENO.
  change [C8 _; _; _] with ([C8 (Z_to_bv 64 (oa + GzWrite_m.ptr_off (gz_next_out g) + GzWrite_m.zlen o))] ++
    [GzStateP.c4 (gz_avail_out g - GzWrite_m.zlen o); CB 76 zr2']).
  apply rw_cells_app_dU; [exact CNO|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (p + 160 + 8) with (p + 168) by lia.
  change [GzStateP.c4 _; _] with ([GzStateP.c4 (gz_avail_out g - GzWrite_m.zlen o)] ++ [CB 76 zr2']).
  apply rw_cells_app_dU; [exact CAO|]. cbn [cells_size csize GzStateP.c4 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
  replace (p + 168 + 4) with (p + 172) by lia. exact Z2'.
Qed.

 
Lemma disjoint_from_sub_dU : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' ->
  disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros a n a' n' H H1 H2 H3; cbn [disjoint_from] in *; [exact I|].
  destruct H as [Ha Hb]. split; [lia| exact (IH a n a' n' Hb H1 H2 H3)].
Qed.

Lemma gz_blks_dupd_dU : forall g z ds z' ds' o c b os, gz_strm g = GzDef z ds -> gz_out g = Some (b, os) ->
  gz_def_blks ds' = gz_def_blks ds -> gz_blks (gz_dupd g z' ds' o c) = gz_blks g.
Proof.
  intros g z ds z' ds' o c b os ES EO ED.
  assert (E1 : gz_self (gz_dupd g z' ds' o c) = gz_self g) by reflexivity.
  assert (E2 : gz_path_blk (gz_dupd g z' ds' o c) = gz_path_blk g) by reflexivity.
  assert (E3 : gz_in (gz_dupd g z' ds' o c) = gz_in g) by reflexivity.
  assert (E4 : gz_msg (gz_dupd g z' ds' o c) = gz_msg g) by reflexivity.
  assert (E5 : gz_strm (gz_dupd g z' ds' o c) = GzDef z' ds') by reflexivity.
  assert (E6 : gz_out (gz_dupd g z' ds' o c)
               = GzWrite_m.buf_set (gz_out g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_out g))
                                                  (GzWrite_m.ptr_off (gz_next_out g)) o)) by reflexivity.
  unfold gz_blks. rewrite E1, E2, E3, E4, E5, E6, EO, ES. cbn [GzWrite_m.buf_set gz_strm_blks]. rewrite ED. reflexivity.
Qed.

 
Lemma blks_path_ne_out_dU : forall g b os, List.NoDup (gz_blks g) -> gz_out g = Some (b, os) -> gz_path_blk g <> b.
Proof.
  intros g b os ND EO E. unfold gz_blks in ND. rewrite EO in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [_ ND1]. apply NoDup_cons_iff in ND1. destruct ND1 as [N2 _].
  apply N2. rewrite E. apply in_or_app. right. left. reflexivity.
Qed.

Lemma blks_in_ne_out_dU : forall g b os bi si, List.NoDup (gz_blks g) -> gz_out g = Some (b, os) -> gz_in g = Some (bi, si) ->
  bi <> b.
Proof.
  intros g b os bi si ND EO EI E. unfold gz_blks in ND. rewrite EO, EI in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [_ ND1]. apply NoDup_cons_iff in ND1. destruct ND1 as [_ ND2].
  apply NoDup_cons_iff in ND2. destruct ND2 as [N3 _]. apply N3. left. symmetry. exact E.
Qed.

Lemma blks_msg_ne_out_dU : forall g b os bm sm, List.NoDup (gz_blks g) -> gz_out g = Some (b, os) -> gz_msg g = GzMsg bm sm ->
  bm <> b.
Proof.
  intros g b os bm sm ND EO EM E. unfold gz_blks in ND. rewrite EO, EM in ND. cbn [app] in ND.
  change (List.NoDup ((gz_self g :: gz_path_blk g :: match gz_in g with Some (b0, _) => [b0] | None => [] end)
                 ++ b :: bm :: gz_strm_blks (gz_strm g))) in ND.
  apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. left. exact E.
Qed.

 
Lemma gz_ranges_dupd_dU : forall g z' ds' o c, gz_ranges g -> 0 <= c <= gz_avail_in g ->
  GzWrite_m.zlen o <= gz_avail_out g -> Forall (fun x => 0 <= x < 256) o -> gz_ranges (gz_dupd g z' ds' o c).
Proof.
  intros g z' ds' o c Hr C0 OL OB.
  destruct Hr as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19
                  & R20 & R21 & R22 & R23).
  unfold gz_u32 in R20, R21. unfold GzWrite_m.zlen in OL.
  assert (BY : gz_bytes_ok (gz_dupd g z' ds' o c)).
  { destruct R22 as (P1 & P2 & P3 & P4). unfold gz_bytes_ok.
    rewrite gz_dupd_path, gz_dupd_msg, gz_dupd_in, gz_dupd_out.
    split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
    destruct (gz_out g) as [[b s]|]; cbn [GzWrite_m.buf_set GzWrite_m.buf_bytes] in P4 |- *; [| exact I].
    unfold GzWrite_m.splice, GzWrite_m.zfirst, GzWrite_m.zskip.
    apply Forall_app; split; [apply Forall_firstn_dU; exact P4|].
    apply Forall_app; split; [exact OB | apply Forall_skipn_dU; exact P4]. }
  assert (PB : gz_posbound (gz_dupd g z' ds' o c)).
  { unfold gz_posbound. rewrite gz_dupd_pos, gz_dupd_skip, gz_dupd_have. exact R23. }
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11 (conj R12
          (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19
            (conj (ltac:(clear - R20 C0; unfold gz_u32; lia) : gz_u32 (gz_avail_in g - c))
               (conj (ltac:(clear - R21 OL; unfold gz_u32, GzWrite_m.zlen; lia) : gz_u32 (gz_avail_out g - GzWrite_m.zlen o))
                  (conj BY PB)))
          ))))))))))))))))))).
Qed.

Lemma msg_ok_dupd_dU : forall (m m' : mem) L g z' ds' o c ma W,
  GzStateP.msg_ok psegsUS m L g ma -> munch W m m' -> wmono psegsUS m m' ->
  (forall bm sm k, gz_msg g = GzMsg bm sm -> L bm = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  GzStateP.msg_ok psegsUS m' L (gz_dupd g z' ds' o c) ma.
Proof.
  intros m m' L g z' ds' o c ma W HMSG MU WM DJM.
  unfold GzStateP.msg_ok in *. change (gz_msg (gz_dupd g z' ds' o c)) with (gz_msg g).
  change (gz_err (gz_dupd g z' ds' o c)) with (gz_err g).
  destruct (gz_msg g) as [|bm sm] eqn:EM; [exact HMSG|].
  destruct HMSG as (HE & HBm & HR). pose proof HBm as (km & Lkm & Akm & Nkm).
  split; [exact HE|]. split; [exact HBm|].
  eapply rw_cells_transport; [exact HR | exact MU | exact WM |].
  pose proof (DJM bm sm km eq_refl Lkm) as D.
  eapply disjoint_from_sub_dU; [exact D | lia | | lia]. cbn [cells_size csize]. lia.
Qed.

Lemma buf_in_dupd_dU : forall (m m' : mem) L g z' ds' o c ia W,
  GzStateP.buf_ok psegsUS m L (gz_in g) ia (fst (gz_in_live g)) (snd (gz_in_live g)) ->
  0 <= c <= gz_avail_in g -> munch W m m' -> wmono psegsUS m m' ->
  (forall bi si k, gz_in g = Some (bi, si) -> L bi = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  GzStateP.buf_ok psegsUS m' L (gz_in (gz_dupd g z' ds' o c)) ia (fst (gz_in_live (gz_dupd g z' ds' o c)))
    (snd (gz_in_live (gz_dupd g z' ds' o c))).
Proof.
  intros m m' L g z' ds' o c ia W BIN C0 MU WM DJI.
  change (gz_in (gz_dupd g z' ds' o c)) with (gz_in g).
  change (gz_in_live (gz_dupd g z' ds' o c)) with
    (match GzWrite_m.ptr_add (gz_next_in g) c with
     | GpBuf q => if gz_avail_in g - c =? 0 then (0, 0) else (q, q + (gz_avail_in g - c))
     | GpAt _ => (0, 0) end).
  destruct (gz_in g) as [[bi si]|] eqn:EI; [|exact I].
  destruct BIN as (HBi & (LO & LH) & HL & j1 & j2 & RI). pose proof HBi as (ki & Lki & Aki & Nki).
  assert (BIm' : GzStateP.buf_ok psegsUS m' L (Some (bi, si)) ia (fst (gz_in_live g)) (snd (gz_in_live g))).
  { split; [exact HBi|]. split; [lia|]. split; [exact HL|]. exists j1, j2.
    eapply rw_cells_transport; [exact RI | exact MU | exact WM |].
    pose proof (DJI bi si ki eq_refl Lki) as D.
    eapply disjoint_from_sub_dU; [exact D | lia | | lia]. cbn [cells_size csize]. lia. }
  clear RI. unfold gz_in_live in BIm', LO, LH, HL.
  destruct (gz_next_in g) as [q0|a0]; cbn [GzWrite_m.ptr_add].
  - destruct (Z.eqb_spec (gz_avail_in g - c) 0) as [E0|E0].
    + apply (buf_ok_sub_dU m' L bi si ia _ _ 0 0 BIm'); [lia| lia| left; reflexivity].
    + destruct (Z.eqb_spec (gz_avail_in g) 0) as [E1|E1]; [lia|]. cbn [fst snd] in BIm', LO, LH, HL |- *.
      apply (buf_ok_sub_dU m' L bi si ia _ _ (q0 + c) (q0 + c + (gz_avail_in g - c)) BIm'); [lia| lia| right; lia].
  - apply (buf_ok_sub_dU m' L bi si ia _ _ 0 0 BIm'); [lia| lia| left; reflexivity].
Qed.

Lemma gz_out_dupd_dU : forall g z' ds' o c b os q, gz_out g = Some (b, os) -> gz_next_out g = GpBuf q ->
  gz_out (gz_dupd g z' ds' o c) = Some (b, GzWrite_m.splice os q o).
Proof.
  intros g z' ds' o c b os q EO EQ.
  change (gz_out (gz_dupd g z' ds' o c))
    with (GzWrite_m.buf_set (gz_out g) (GzWrite_m.splice (GzWrite_m.buf_bytes (gz_out g)) (GzWrite_m.ptr_off (gz_next_out g)) o)).
  rewrite EO, EQ. reflexivity.
Qed.

Lemma gz_out_live_dupd_dU : forall g z' ds' o c q, gz_mode g = GZ_WRITE -> gz_next_out g = GpBuf q ->
  gz_out_live (gz_dupd g z' ds' o c) = (gz_next g, q + GzWrite_m.zlen o).
Proof.
  intros g z' ds' o c q GW EQ. unfold gz_out_live.
  rewrite gz_dupd_mode, gz_dupd_strm, gz_dupd_next_out, gz_dupd_next, GW, EQ. reflexivity.
Qed.



Lemma gzrep_dupd_dU : forall (m m' : mem) L p g z ds z' ds' o c b os q kout W NI junk',
  GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g ->
  gz_mode g = GZ_WRITE -> gz_size g <> 0 -> gz_strm g = GzDef z ds -> gz_out g = Some (b, os) ->
  gz_next_out g = GpBuf q -> gz_avail_out g = GzWrite_m.zlen os - q -> L b = Some kout ->
  0 <= c <= gz_avail_in g -> GzWrite_m.zlen o <= gz_avail_out g -> Forall (fun x => 0 <= x < 256) o ->
  gz_def_blks ds' = gz_def_blks ds -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds' ->
  munch W m m' -> wmono psegsUS m m' -> (p + 248 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_lo \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_hi <= p) ->
  disjoint_from W p 136 ->
  (forall k, L (gz_path_blk g) = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  (forall bi si k, gz_in g = Some (bi, si) -> L bi = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  (forall bm sm k, gz_msg g = GzMsg bm sm -> L bm = Some k -> disjoint_from W (blk_addr k) (blk_size k)) ->
  disjoint_from W (blk_addr kout) q ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC m' L (p + 136) z' ds' ->
  rw_cells psegsUS m' (p + 136) [C8 (Z_to_bv 64 NI)] ->
  rw_cells psegsUS m' (p + 144) [C4 (Z_to_bv 64 (gz_avail_in g - c))] ->
  rw_cells psegsUS m' (p + 160) [C8 (Z_to_bv 64 (blk_addr kout + q + GzWrite_m.zlen o))] ->
  rw_cells psegsUS m' (p + 168) [C4 (Z_to_bv 64 (gz_avail_out g - GzWrite_m.zlen o))] ->
  (gz_avail_in g - c <> 0 -> exists bi si ki, gz_in g = Some (bi, si) /\ L bi = Some ki
                                 /\ NI = GzStateP.gz_ptr_val (blk_addr ki) (GzWrite_m.ptr_add (gz_next_in g) c)) ->
  rw_cells psegsUS m' (blk_addr kout + q)
    [CB (length o) (Stdio.to_bytes o); CB (Z.to_nat (gz_avail_out g - GzWrite_m.zlen o)) junk'] ->
  GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m' L p (gz_dupd g z' ds' o c).
Proof.
  intros m m' L p g z ds z' ds' o c b os q kout W NI junk' GR GW SZ ES EO EQ EAO LK C0 OL OB ED DB MU WM HP DJS DJP DJI DJM
    DJO DR CNI CAI CNO CAO ENI RO.
  destruct GR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & Hr & (HPB & HPC & HMSG & HBUF & HSTRM) & Hb & Hm & Hap).
  assert (BU : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
  destruct (HBUF BU) as [BIN BOUT].
  assert (OL0 : gz_out_live g = (gz_next g, q)).
  { unfold gz_out_live. rewrite GW, ES, EQ. reflexivity. }
  rewrite EO, OL0 in BOUT.
  pose proof BOUT as ((ko & Lko & Ako & Nko) & _).
  rewrite LK in Lko. injection Lko as <-. subst oa.
   
  destruct (gz_cells_dupd_dU m m' p g z' ds' o c pa ma ia (blk_addr kout) nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 W NI
              Hc L1 L2 L3 L4 MU WM DJS HP CNI CAI
              ltac:(rewrite EQ; cbn [GzWrite_m.ptr_off]; exact CNO) CAO)
    as (ni' & no' & ao' & zr1' & zr2' & L3' & L4' & Hc').
  { intros NZ. destruct (ENI NZ) as (bi & si & ki & EI & LKi & ENI').
    pose proof BIN as BIN'. rewrite EI in BIN'. destruct BIN' as ((ki' & Lki & Aki & _) & _).
    rewrite LKi in Lki. injection Lki as <-. rewrite Aki in ENI'. exact ENI'. }
  exists pa, ma, ia, (blk_addr kout), nx, st, jk, hw, ef, rs, fn, ni', no', ao', pad1, pad2, zr1', zr2'.
  split; [exact Hs|]. split; [exact Hc'|]. split; [exact L1|]. split; [exact L2|]. split; [exact L3'|]. split; [exact L4'|].
  split; [exact (gz_ranges_dupd_dU g z' ds' o c Hr C0 OL OB)|].
  split.
  {  
    split; [exact HPB|]. split.
    { pose proof HPB as (kp & Lkp & Akp & Nkp).
      rewrite gz_dupd_path.
      eapply rw_cells_transport; [exact HPC | exact MU | exact WM |].
      pose proof (DJP kp Lkp) as D.
      eapply disjoint_from_sub_dU; [exact D | lia | | lia]. cbn [cells_size csize]. lia. }
    split; [exact (msg_ok_dupd_dU m m' L g z' ds' o c ma W HMSG MU WM DJM)|].
    split.
    { intros _. split.
      - exact (buf_in_dupd_dU m m' L g z' ds' o c ia W BIN C0 MU WM DJI).
      - rewrite (gz_out_dupd_dU g z' ds' o c b os q EO EQ), (gz_out_live_dupd_dU g z' ds' o c q GW EQ).
        exact (buf_ok_out_dupd_dU m m' L b os (blk_addr kout) (gz_next g) q o (gz_avail_out g) junk' W BOUT EAO OL MU WM DJO
                 RO). }
    unfold GzStateP.gz_strm_ok. rewrite gz_dupd_strm.
    split; [exact DR | exact DB]. }
  split; [intros H; unfold GzStateP.gz_bufs in H, BU; rewrite gz_dupd_size in H; rewrite BU in H; discriminate H|].
  split; [rewrite gz_dupd_mode; exact Hm|].
  unfold GzStateP.gz_apart, GzStateP.gz_owned. rewrite (gz_blks_dupd_dU g z ds z' ds' o c b os ES EO ED). exact Hap.
Qed.

 
Lemma gzrep_dcall_pre_dU : forall (m : mem) L p g z ds b os q,
  GzStateP.gzrep psegsUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC m L p g ->
  gz_mode g = GZ_WRITE -> gz_size g <> 0 -> gz_strm g = GzDef z ds -> gz_out g = Some (b, os) ->
  gz_next_out g = GpBuf q -> gz_avail_out g = GzWrite_m.zlen os - q ->
  exists ia NI kout j2,
    L b = Some kout /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC m L (p + 136) z ds
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd.ZdRdiBlkDefU.dsk_blk ds
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors m (p + 136) NI (gz_avail_in g) (blk_addr kout + q) (gz_avail_out g)
    /\ (gz_avail_in g <> 0 -> NI = GzStateP.gz_ptr_val ia (gz_next_in g))
    /\ rw_cells psegsUS m (blk_addr kout + q) [CB (Z.to_nat (gz_avail_out g)) j2]
    /\ 0 <= q /\ GzWrite_m.zlen os <= blk_size kout
    /\ (forall bi si, gz_in g = Some (bi, si) -> exists ki, L bi = Some ki /\ blk_addr ki = ia).
Proof.
  intros m L p g z ds b os q GR GW SZ ES EO EQ EAO.
  destruct GR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & Hr & (HPB & HPC & HMSG & HBUF & HSTRM) & Hb & Hm & Hap).
  assert (BU : GzStateP.gz_bufs g = true) by (unfold GzStateP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
  destruct (HBUF BU) as [BIN BOUT].
  assert (OL0 : gz_out_live g = (gz_next g, q)) by (unfold gz_out_live; rewrite GW, ES, EQ; reflexivity).
  rewrite EO, OL0 in BOUT. cbn [fst snd] in BOUT.
  destruct BOUT as ((kout & Lk & Ak & Nk) & (LO & LQ) & QL & j1 & j2 & RO).
  unfold GzStateP.gz_strm_ok in HSTRM. rewrite ES in HSTRM. destruct HSTRM as [DR DB].
  rewrite gz_cells_split_dU in Hc. destruct (rw_cells_split_dU m p _ _ Hc) as [_ HSUF].
  rewrite (gzc_pre_size_dU g pa ma ia oa nx st jk hw ef rs fn pad1 pad2 L1 L2) in HSUF.
  change (Z.of_nat 136) with 136 in HSUF. unfold gzc_suf_dU in HSUF.
  assert (HD : GzStateP.gz_has_def g = true) by (unfold GzStateP.gz_has_def; rewrite ES; reflexivity).
  rewrite HD in HSUF. cbn [GzStateP.pick] in HSUF. rewrite EQ in HSUF. cbn [GzStateP.gz_ptr_val] in HSUF.
  pose proof (rw_cells_mid_dU m (p + 136) [] _ _ HSUF) as C0.
  pose proof (rw_cells_mid_dU m (p + 136) [_] _ _ HSUF) as C1.
  pose proof (rw_cells_mid_dU m (p + 136) [_; _; _] _ _ HSUF) as C3.
  pose proof (rw_cells_mid_dU m (p + 136) [_; _; _; _] _ _ HSUF) as C4.
  cbn [cells_size csize GzStateP.c4 GzStateP.c8 Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in C0, C1, C3, C4.
  exists ia, (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)), kout, j2.
  split; [exact Lk|]. split; [exact DR|]. split; [exact DB|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.zs_cursors, GzStateP.c4, GzStateP.c8 in *.
    split; [match type of C0 with rw_cells _ _ ?a _ => replace (p + 136 + 0x0) with a by (cbn; lia) end; exact C0|].
    split; [match type of C1 with rw_cells _ _ ?a _ => replace (p + 136 + 0x8) with a by (cbn; lia) end; exact C1|].
    split; [match type of C3 with rw_cells _ _ ?a _ => replace (p + 136 + 0x18) with a by (cbn; lia) end; rewrite Ak; exact C3|].
    match type of C4 with rw_cells _ _ ?a _ => replace (p + 136 + 0x20) with a by (cbn; lia) end; exact C4. }
  split; [intros NZ; rewrite (proj2 (Z.eqb_neq _ _) NZ); reflexivity|].
  split.
  { change [CB (Z.to_nat (gz_next g)) j1; CB (Z.to_nat (q - gz_next g)) (GzStateP.zbytes (gz_slice os (gz_next g) q));
            CB (length os - Z.to_nat q) j2]
      with ([CB (Z.to_nat (gz_next g)) j1; CB (Z.to_nat (q - gz_next g)) (GzStateP.zbytes (gz_slice os (gz_next g) q))]
            ++ [CB (length os - Z.to_nat q) j2]) in RO.
    destruct (rw_cells_split_dU m oa _ _ RO) as [_ RT].
    cbn [cells_size csize] in RT. rewrite Ak.
    replace (Z.to_nat (gz_avail_out g)) with (length os - Z.to_nat q)%nat by (rewrite EAO; unfold GzWrite_m.zlen; lia).
    match type of RT with rw_cells _ _ ?a _ => replace (oa + q) with a by lia end. exact RT. }
  split; [lia|]. split; [unfold GzWrite_m.zlen; lia|].
  intros bi si EI. rewrite EI in BIN. destruct BIN as ((ki & Lki & Aki & _) & _). exists ki. auto.
Qed.

 
Lemma nodup_app_disj_dU : forall (l1 l2 : list N) x, List.NoDup (l1 ++ l2) -> In x l1 -> ~ In x l2.
Proof.
  induction l1 as [|y l1 IH]; intros l2 x ND H; [destruct H|].
  cbn [app] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
  destruct H as [<-|H]; [intros Hx; apply NI; apply in_or_app; right; exact Hx| exact (IH l2 x ND H)].
Qed.

Section DWin.
Context {rc : runConstT}.

 
Lemma gzblk_disj_dU : forall (st : PState) LB (m : mem) L g b1 b2 k1 k2,
  GzStateP.gz_in_heap L g LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 ->
  L b1 = Some k1 -> L b2 = Some k2 ->
  blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
Proof.
  intros st LB m L g b1 b2 k1 k2 (ND & HIN & INJ) RH I1 I2 NE L1 L2.
  destruct (HIN b1 I1) as (k1' & L1' & In1). rewrite L1 in L1'. injection L1' as <-.
  destruct (HIN b2 I2) as (k2' & L2' & In2). rewrite L2 in L2'. injection L2' as <-.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRheapLawsU.gz_rheap_disj_U st LB m k1 k2 RH In1 In2). intros E. exact (NE (INJ b1 b2 k1 k2 I1 I2 L1 L2 E)).
Qed.

 
Lemma strm_in_blks_dU : forall g x, In x (gz_strm_blks (gz_strm g)) -> In x (gz_blks g).
Proof. intros g x H. unfold gz_blks. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
  apply in_or_app. right. exact H. Qed.

 
Lemma dwin_of_dU : forall L pv ds o1 o2 lo sp a n,
  (a + n <= pv \/ pv + 112 <= a) ->
  (forall d kd, In d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L d = Some kd -> a + n <= blk_addr kd \/ blk_addr kd + blk_size kd <= a) ->
  (a + n <= o1 \/ o2 <= a) -> (a + n <= lo \/ sp <= a) ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L pv ds ++ [(o1, o2); (lo, sp)]) a n.
Proof.
  intros L pv ds o1 o2 lo sp a n H1 H2 H3 H4. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE. cbn [app disjoint_from].
  split; [exact H1|]. apply disjoint_from_app_dU; [apply disjoint_blk_ivls_dU; exact H2|].
  cbn [disjoint_from]. split; [exact H3|]. split; [exact H4| exact I].
Qed.

 
Lemma path_notin_strm_dU : forall g, List.NoDup (gz_blks g) -> ~ In (gz_path_blk g) (gz_strm_blks (gz_strm g)).
Proof.
  intros g ND H. unfold gz_blks in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [N _].
  apply N. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact H.
Qed.

Lemma in_notin_strm_dU : forall g bi si, List.NoDup (gz_blks g) -> gz_in g = Some (bi, si) ->
  ~ In bi (gz_strm_blks (gz_strm g)).
Proof.
  intros g bi si ND EI H. unfold gz_blks in ND. rewrite EI in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
  apply NoDup_cons_iff in ND. destruct ND as [N _].
  apply N. apply in_or_app. right. apply in_or_app. right. exact H.
Qed.

Lemma out_notin_strm_dU : forall g b os, List.NoDup (gz_blks g) -> gz_out g = Some (b, os) ->
  ~ In b (gz_strm_blks (gz_strm g)).
Proof.
  intros g b os ND EO H. unfold gz_blks in ND. rewrite EO in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
  apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. apply in_or_app. right. exact H.
Qed.

Lemma msg_notin_strm_dU : forall g bm sm, List.NoDup (gz_blks g) -> gz_msg g = GzMsg bm sm ->
  ~ In bm (gz_strm_blks (gz_strm g)).
Proof.
  intros g bm sm ND EM H. unfold gz_blks in ND. rewrite EM in ND. cbn [app] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
  rewrite app_assoc in ND. apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right. exact H.
Qed.

Lemma gz_dwin_apart_dU : forall (st : PState) LB (m : mem) L p g z ds b os kout q ao lo sp,
  GzStateP.gz_in_heap L g LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m -> GzStateP.gz_apart L g p ->
  GzStateP.blk_is L (gz_self g) p 248 ->
  gz_strm g = GzDef z ds -> gz_out g = Some (b, os) -> L b = Some kout ->
  0 <= q -> 0 <= ao -> q + ao <= blk_size kout -> ATOP <= lo ->
  disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)]) p 136
  /\ (forall k, L (gz_path_blk g) = Some k ->
        disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)])
          (blk_addr k) (blk_size k))
  /\ (forall bi si k, gz_in g = Some (bi, si) -> L bi = Some k ->
        disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)])
          (blk_addr k) (blk_size k))
  /\ (forall bm sm k, gz_msg g = GzMsg bm sm -> L bm = Some k ->
        disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)])
          (blk_addr k) (blk_size k))
  /\ disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)])
       (blk_addr kout) q.
Proof.
  intros st LB m L p g z ds b os kout q ao lo sp GIH RH GAP BIS ES EO LK Q0 A0 QA LO.
  pose proof GIH as (ND0 & HIN & _).
  assert (ND : List.NoDup (gz_blks g)) by (apply NoDup_ListNoDup; exact ND0).
  assert (BELOW : forall x k, In x (gz_blks g) -> L x = Some k -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
  { intros x k Ix Lx. destruct (HIN x Ix) as (k' & Lk' & Ik'). rewrite Lx in Lk'. injection Lk' as <-.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRheapLawsU.gz_rheap_below_U st LB m k RH Ik') as (B0 & _ & B1). lia. }
  pose proof BIS as (ks & Lks & Aks & Nks).
  pose proof (BELOW _ ks ltac:(left; reflexivity) Lks) as (S0 & S1).
  assert (IOUT : In b (gz_blks g)) by (unfold gz_blks; rewrite EO; apply in_or_app; right; apply in_or_app; right;
                                      apply in_or_app; left; left; reflexivity).
  pose proof (BELOW _ kout IOUT LK) as (O0 & O1).
  pose proof (GAP b kout (GzStateP.in_owned_out g b os EO) LK) as OAP.
   
  assert (DSB : forall d, In d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> In d (gz_strm_blks (gz_strm g))).
  { intros d Hd. rewrite ES. exact Hd. }
  assert (DOWN : forall d kd, In d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L d = Some kd -> blk_addr kd + blk_size kd <= p \/ p + 248 <= blk_addr kd).
  { intros d kd Hd Ld. exact (GAP d kd (GzStateP.in_owned_strm g d (DSB d Hd)) Ld). }
   
  assert (OTHER : forall x k, In x (GzStateP.gz_owned g) -> ~ In x (gz_strm_blks (gz_strm g)) -> x <> b -> L x = Some k ->
             disjoint_from (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls L (p + 136) ds ++ [(blk_addr kout + q, blk_addr kout + q + ao); (lo, sp)])
               (blk_addr k) (blk_size k)).
  { intros x k Ox NS NB Lx.
    assert (Ix : In x (gz_blks g)) by (unfold GzStateP.gz_owned in Ox; unfold gz_blks; right; exact Ox).
    pose proof (BELOW x k Ix Lx) as (X0 & X1).
    pose proof (GAP x k Ox Lx) as XAP.
    pose proof (gzblk_disj_dU st LB m L g x b k kout GIH RH Ix IOUT NB Lx LK) as XB.
    apply dwin_of_dU.
    - lia.
    - intros d kd Hd Ld. assert (NE : x <> d) by (intros E; subst d; exact (NS (DSB x Hd))).
      exact (gzblk_disj_dU st LB m L g x d k kd GIH RH Ix (strm_in_blks_dU g d (DSB d Hd)) NE Lx Ld).
    - lia.
    - left. lia. }
  split.
  { apply dwin_of_dU; [lia| | lia | left; lia].
    intros d kd Hd Ld. destruct (DOWN d kd Hd Ld); lia. }
  split.
  { intros k Lk. apply (OTHER _ k (GzStateP.in_owned_path g) (path_notin_strm_dU g ND) (blks_path_ne_out_dU g b os ND EO) Lk). }
  split.
  { intros bi si k EI Lk.
    apply (OTHER _ k (GzStateP.in_owned_in g bi si EI) (in_notin_strm_dU g bi si ND EI) (blks_in_ne_out_dU g b os bi si ND EO EI) Lk). }
  split.
  { intros bm sm k EM Lk.
    apply (OTHER _ k (GzStateP.in_owned_msg g bm sm EM) (msg_notin_strm_dU g bm sm ND EM) (blks_msg_ne_out_dU g b os bm sm ND EO EM) Lk). }
  apply dwin_of_dU; [lia| | lia | left; lia].
  intros d kd Hd Ld. assert (NE : b <> d) by (intros E; subst d; exact (out_notin_strm_dU g b os ND EO (DSB b Hd))).
  destruct (gzblk_disj_dU st LB m L g b d kout kd GIH RH IOUT (strm_in_blks_dU g d (DSB d Hd)) NE LK Ld); lia.
Qed.

 
Lemma gzblk_gap_dU : forall (st : PState) LB (m : mem) L g b1 b2 k1 k2,
  GzStateP.gz_in_heap L g LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m ->
  In b1 (gz_blks g) -> In b2 (gz_blks g) -> b1 <> b2 -> L b1 = Some k1 -> L b2 = Some k2 ->
  blk_addr k1 + blk_size k1 < blk_addr k2 \/ blk_addr k2 + blk_size k2 < blk_addr k1.
Proof.
  intros st LB m L g b1 b2 k1 k2 (ND & HIN & INJ) RH I1 I2 NE L1 L2.
  destruct (HIN b1 I1) as (k1' & L1' & In1). rewrite L1 in L1'. injection L1' as <-.
  destruct (HIN b2 I2) as (k2' & L2' & In2). rewrite L2 in L2'. injection L2' as <-.
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRheapGapU.GZ_RHEAP_GAP_U st LB m k1 k2 RH In1 In2).
  intros E. exact (NE (INJ b1 b2 k1 k2 I1 I2 L1 L2 E)).
Qed.

 
Lemma gz_stk_apart_dU : forall (st : PState) LB (m : mem) L p g z ds lo (sp : word),
  GzStateP.gz_in_heap L g LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m ->
  GzStateP.blk_is L (gz_self g) p 248 -> gz_strm g = GzDef z ds -> ATOP <= lo ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.stk_apart L (p + 136) ds lo sp.
Proof.
  intros st LB m L p g z ds lo sp GIH RH BIS ES LO. pose proof GIH as (_ & HIN & _).
  assert (BELOW : forall x k, In x (gz_blks g) -> L x = Some k -> blk_addr k + blk_size k <= ATOP).
  { intros x k Ix Lx. destruct (HIN x Ix) as (k' & Lk' & Ik'). rewrite Lx in Lk'. injection Lk' as <-.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRheapLawsU.gz_rheap_below_U st LB m k RH Ik') as (_ & _ & B1).
    exact B1. }
  pose proof BIS as (ks & Lks & Aks & Nks). pose proof (BELOW _ ks ltac:(left; reflexivity) Lks) as S1.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.stk_apart,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.strm_ivls,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.ZSTRM_SIZE.
  constructor; [cbn [fst snd]; right; lia|].
  apply Forall_forall. intros iv Hiv.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.blk_ivls in Hiv. apply in_flat_map in Hiv.
  destruct Hiv as (d & Hd & Hiv). destruct (L d) as [kd|] eqn:Ld; [|destruct Hiv].
  destruct Hiv as [<-|[]]. cbn [fst snd]. right.
  assert (Id : In d (gz_blks g)) by (apply strm_in_blks_dU; rewrite ES; exact Hd).
  pose proof (BELOW d kd Id Ld). lia.
Qed.

 
Lemma gz_outp_below_dU : forall (st : PState) LB (m : mem) L p g z ds b os kout q ao,
  GzStateP.gz_in_heap L g LB -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st LB m ->
  GzStateP.blk_is L (gz_self g) p 248 -> gz_strm g = GzDef z ds -> gz_out g = Some (b, os) -> L b = Some kout ->
  0 <= q -> 0 <= ao -> q + ao <= blk_size kout ->
  forall a, blk_addr kout + q - 1 <= a < blk_addr kout + q + ao ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm (p + 136) a
    /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_blks L
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
Proof.
  intros st LB m L p g z ds b os kout q ao GIH RH BIS ES EO LK Q0 A0 QA a Ha.
  pose proof GIH as (ND0 & HIN & _).
  assert (ND : List.NoDup (gz_blks g)) by (apply NoDup_ListNoDup; exact ND0).
  pose proof BIS as (ks & Lks & Aks & Nks).
  assert (IOUT : In b (gz_blks g)) by (unfold gz_blks; rewrite EO; apply in_or_app; right; apply in_or_app; right;
                                      apply in_or_app; left; left; reflexivity).
  assert (NS : b <> gz_self g).
  { intros E. unfold gz_blks in ND. rewrite EO in ND. cbn [app] in ND. apply NoDup_cons_iff in ND. destruct ND as [N _].
    apply N. rewrite <- E. right. apply in_or_app. right. left. reflexivity. }
  split.
  - intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.fp_strm in FS.
    match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
    rewrite E112 in FS.
    destruct (gzblk_gap_dU st LB m L g b (gz_self g) kout ks GIH RH IOUT ltac:(left; reflexivity) NS LK Lks); lia.
  - intros (d & kd & Hd & Ld & Hr).
    assert (DS : In d (gz_strm_blks (gz_strm g))) by (rewrite ES; exact Hd).
    assert (NE : b <> d) by (intros E; subst d; exact (out_notin_strm_dU g b os ND EO DS)).
    destruct (gzblk_gap_dU st LB m L g b d kout kd GIH RH IOUT (strm_in_blks_dU g d DS) NE LK Ld); lia.
Qed.
End DWin.
