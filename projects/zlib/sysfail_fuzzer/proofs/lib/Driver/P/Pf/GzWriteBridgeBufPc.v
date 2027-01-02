(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWriteIfacePc.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma gwf_rwc_nth : forall (m : mem) A (cs : list cell) (k : nat) (c : cell),
  nth_error cs k = Some c -> rw_cells psegsS m A cs ->
  rw_cells psegsS m (A + Z.of_nat (cells_size (firstn k cs))) [c].
Proof.
  intros m A cs k c E [[Hwf Hb] Hw].
  destruct (nth_error_split cs k c E) as (l1 & l2 & Ecs & Hl1). subst cs.
  rewrite <- Hl1, firstn_app_exact.
  apply cells_wf_app in Hwf. destruct Hwf as [W1 [Wc W2]].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  apply bytes_at_app in Hb. destruct Hb as [_ Hb]. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite cells_bytes_length in Hb by exact W1.
  split; [split; [cbn [cells_wf]; split; [exact Wc| exact I]|]|].
  - cbn [cells_bytes]. rewrite app_nil_r. exact Hb.
  - rewrite cells_size_app in Hw. cbn [cells_size] in Hw |- *.
    apply (wr_at_sub psegsS m A _ _ _ Hw); lia.
Qed.

Lemma gwf_rwc_split3 : forall (m : mem) A pre c post,
  rw_cells psegsS m A (pre ++ c :: post) ->
  rw_cells psegsS m A pre /\ rw_cells psegsS m (A + Z.of_nat (cells_size pre)) [c]
  /\ rw_cells psegsS m (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) post.
Proof.
  intros m A pre c post H.
  apply rw_cells_app in H. destruct H as [H1 H2].
  change (c :: post) with ([c] ++ post) in H2. apply rw_cells_app in H2. destruct H2 as [H2 H3].
  cbn [cells_size] in H3. rewrite Nat.add_0_r in H3. auto.
Qed.

Lemma gwf_rwc_join3 : forall (m : mem) A pre c post,
  rw_cells psegsS m A pre -> rw_cells psegsS m (A + Z.of_nat (cells_size pre)) [c] ->
  rw_cells psegsS m (A + Z.of_nat (cells_size pre) + Z.of_nat (csize c)) post ->
  rw_cells psegsS m A (pre ++ c :: post).
Proof.
  intros m A pre c post H1 H2 H3.
  apply rw_cells_app. split; [exact H1|].
  change (c :: post) with ([c] ++ post). apply rw_cells_app. split; [exact H2|].
  cbn [cells_size]. rewrite Nat.add_0_r. exact H3.
Qed.

 
Lemma gwf_rwc_patch1 : forall (m m' : mem) W A p1 c c' p2,
  rw_cells psegsS m A (p1 ++ c :: p2) -> csize c' = csize c ->
  munch W m m' -> wmono psegsS m m' ->
  disjoint_from W A (Z.of_nat (cells_size p1)) ->
  disjoint_from W (A + Z.of_nat (cells_size p1) + Z.of_nat (csize c)) (Z.of_nat (cells_size p2)) ->
  rw_cells psegsS m' (A + Z.of_nat (cells_size p1)) [c'] ->
  rw_cells psegsS m' A (p1 ++ c' :: p2).
Proof.
  intros m m' W A p1 c c' p2 H Hs MU WM D1 D2 Hc.
  destruct (gwf_rwc_split3 _ _ _ _ _ H) as (H1 & _ & H3).
  apply gwf_rwc_join3; [exact (rw_cells_transport psegsS W m m' A p1 H1 MU WM D1) | exact Hc |].
  rewrite Hs. exact (rw_cells_transport psegsS W m m' _ p2 H3 MU WM D2).
Qed.

 
Lemma gwf_rwc_patch2 : forall (m m' : mem) W A p1 c1 c1' p2 c2 c2' p3,
  rw_cells psegsS m A (p1 ++ c1 :: p2 ++ c2 :: p3) -> csize c1' = csize c1 -> csize c2' = csize c2 ->
  munch W m m' -> wmono psegsS m m' ->
  disjoint_from W A (Z.of_nat (cells_size p1)) ->
  disjoint_from W (A + Z.of_nat (cells_size p1) + Z.of_nat (csize c1)) (Z.of_nat (cells_size p2)) ->
  disjoint_from W (A + Z.of_nat (cells_size p1) + Z.of_nat (csize c1) + Z.of_nat (cells_size p2) + Z.of_nat (csize c2))
    (Z.of_nat (cells_size p3)) ->
  rw_cells psegsS m' (A + Z.of_nat (cells_size p1)) [c1'] ->
  rw_cells psegsS m' (A + Z.of_nat (cells_size p1) + Z.of_nat (csize c1) + Z.of_nat (cells_size p2)) [c2'] ->
  rw_cells psegsS m' A (p1 ++ c1' :: p2 ++ c2' :: p3).
Proof.
  intros m m' W A p1 c1 c1' p2 c2 c2' p3 H S1 S2 MU WM D1 D2 D3 C1 C2.
  destruct (gwf_rwc_split3 _ _ _ _ _ H) as (H1 & _ & H3).
  destruct (gwf_rwc_split3 _ _ _ _ _ H3) as (H4 & _ & H6).
  apply gwf_rwc_join3; [exact (rw_cells_transport psegsS W m m' A p1 H1 MU WM D1) | exact C1 |].
  rewrite S1. apply gwf_rwc_join3; [exact (rw_cells_transport psegsS W m m' _ p2 H4 MU WM D2) | exact C2 |].
  rewrite S2. exact (rw_cells_transport psegsS W m m' _ p3 H6 MU WM D3).
Qed.

Lemma gwf_zbv_s64 : forall x, Z_to_bv 64 (SysState.s64 x) = Z_to_bv 64 x.
Proof.
  intros x. apply bv_eq. rewrite !unsigned_lit_wrap. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (_ <? _); Z.div_mod_to_equations; lia.
Qed.

Lemma gwf_cells_get : GzWriteIfacePc.Buf.gwf_cells_get_stmt.
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 H.
  pose proof (rw_cells_bound psegsS _ _ _ H) as [B0 B1]. cbn [gz_cells cells_size csize c4 c8] in B1.
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in H.
  pose proof (gwf_rwc_nth m p cs 27 _ eq_refl H) as R144.
  pose proof (gwf_rwc_nth m p cs 26 _ eq_refl H) as R136.
  pose proof (gwf_rwc_nth m p cs 9 _ eq_refl H) as R48.
  pose proof (gwf_rwc_nth m p cs 7 _ eq_refl H) as R40.
  pose proof (gwf_rwc_nth m p cs 3 _ eq_refl H) as R16.
  pose proof (gwf_rwc_nth m p cs 14 _ eq_refl H) as R76.
  subst cs.
  cbn [firstn gz_cells cells_size csize c4 c8 Z.of_nat Pos.of_succ_nat Pos.succ] in R144, R136, R48, R40, R16, R76.
  split; [lia|]. split; [lia|].
  split; [exact R144|]. split; [exact R136|]. split; [exact R48|]. split; [exact R40|]. split; [exact R16| exact R76].
Qed.

Lemma gwf_cells_la0 : GzWriteIfacePc.Buf.gwf_cells_la0_stmt.
Proof.
  intros m m' p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hav H MU WM Hc.
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in H.
  assert (E : cs = firstn 26 cs ++ c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) :: skipn 27 cs)
    by reflexivity.
  assert (E' : gz_cells (gz_set_next_in (GpBuf 0) g) pa ma ia oa nx st jk hw ef rs fn ia no ao pad1 pad2 zr1 zr2
               = firstn 26 cs ++ c8 ia :: skipn 27 cs).
  { subst cs. unfold gz_cells. change (gz_avail_in (gz_set_next_in (GpBuf 0) g)) with (gz_avail_in g).
    rewrite Hav. reflexivity. }
  assert (S1 : Z.of_nat (cells_size (firstn 26 cs)) = 136) by reflexivity.
  assert (S2 : Z.of_nat (cells_size (skipn 27 cs)) = 104) by reflexivity.
  rewrite E in H. rewrite E'.
  apply (gwf_rwc_patch1 m m' [(p + 136, p + 144)] p _ _ (c8 ia) _ H eq_refl MU WM).
  - rewrite S1. cbn [disjoint_from]. split; [lia| exact I].
  - rewrite S1, S2. cbn [disjoint_from csize c8]. split; [lia| exact I].
  - rewrite S1. exact Hc.
Qed.

Lemma gwf_cells_lcu : GzWriteIfacePc.Buf.gwf_cells_lcu_stmt.
Proof.
  intros m m' p g o copy pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 A0 C0 Hni H MU WM Ha Hp.
  set (g3 := gz_set_pos (SysState.s64 (gz_pos (gz_set_in o g) + copy))
               (gz_set_avail_in (gz_avail_in (gz_set_in o g) + copy) (gz_set_in o g))).
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in H.
  assert (N : (if gz_avail_in g + copy =? 0 then ni else gz_ptr_val ia (gz_next_in g))
              = (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))).
  { destruct (Z.eqb_spec (gz_avail_in g) 0) as [E0|E0]; destruct (Z.eqb_spec (gz_avail_in g + copy) 0) as [E1|E1];
      try reflexivity; [symmetry; exact (Hni E0) | lia]. }
  assert (E : cs = firstn 3 cs ++ c8 (gz_pos g) :: (firstn 23 (skipn 4 cs) ++ c4 (gz_avail_in g) :: skipn 28 cs))
    by reflexivity.
  assert (E' : gz_cells g3 pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               = firstn 3 cs ++ c8 (SysState.s64 (gz_pos g + copy))
                   :: (firstn 23 (skipn 4 cs) ++ c4 (gz_avail_in g + copy) :: skipn 28 cs)).
  { subst cs g3. unfold gz_cells.
    change (gz_avail_in (gz_set_pos (SysState.s64 (gz_pos (gz_set_in o g) + copy))
              (gz_set_avail_in (gz_avail_in (gz_set_in o g) + copy) (gz_set_in o g)))) with (gz_avail_in g + copy).
    change (gz_next_in (gz_set_pos (SysState.s64 (gz_pos (gz_set_in o g) + copy))
              (gz_set_avail_in (gz_avail_in (gz_set_in o g) + copy) (gz_set_in o g)))) with (gz_next_in g).
    rewrite N. reflexivity. }
  assert (S1 : Z.of_nat (cells_size (firstn 3 cs)) = 16) by reflexivity.
  assert (S2 : Z.of_nat (cells_size (firstn 23 (skipn 4 cs))) = 120) by reflexivity.
  assert (S3 : Z.of_nat (cells_size (skipn 28 cs)) = 100) by reflexivity.
  rewrite E in H. rewrite E'.
  apply (gwf_rwc_patch2 m m' [(p + 144, p + 148); (p + 16, p + 24)] p _ _ (c8 (SysState.s64 (gz_pos g + copy))) _ _
           (c4 (gz_avail_in g + copy)) _ H eq_refl eq_refl MU WM).
  - rewrite S1. cbn [disjoint_from]. split; [lia| split; [lia| exact I]].
  - rewrite S1, S2. cbn [disjoint_from csize c8]. split; [lia| split; [lia| exact I]].
  - rewrite S1, S2, S3. cbn [disjoint_from csize c8 c4]. split; [lia| split; [lia| exact I]].
  - rewrite S1. unfold c8. rewrite gwf_zbv_s64. exact Hp.
  - rewrite S1, S2. cbn [csize c8]. replace (p + 16 + Z.of_nat 8 + 120) with (p + 144) by lia. exact Ha.
Qed.

Lemma gwf_in_addr : GzWriteIfacePc.Buf.gwf_in_addr_stmt.
Proof.
  intros DR IR m L p g pa ma ia oa Hrest Hw Hs Hpos.
  destruct Hrest as (_ & _ & _ & Hbuf & _).
  assert (Bf : gz_bufs g = true) by (unfold gz_bufs; rewrite (proj2 (Z.eqb_neq _ 0) Hs); reflexivity).
  destruct (Hbuf Bf) as [Hi _].
  destruct Hw as (HM & HW1 & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  destruct (H1 Hs) as (Esz & (b & bs & Ein & Hlen & _) & _).
  rewrite Ein in Hi. destruct Hi as ((k & Hk & Ha & Hn) & Hlh & Hh & j1 & j2 & Hc).
  pose proof (Hpos b bs k Ein Hk) as P0. rewrite Ha in P0.
  pose proof (rw_cells_bound psegsS _ _ _ Hc) as [_ B]. cbn [cells_size csize] in B.
  unfold GzWrite_m.zlen in Hlen.
  set (lo := fst (gz_in_live g)) in *. set (hi := snd (gz_in_live g)) in *. clearbody lo hi.
  clear - P0 B Hlen Hlh Hh. split; [lia|].
  rewrite <- Hlen. apply (Z.le_trans _ (ia + Z.of_nat (length bs))); [lia|].
  assert (E : (Z.to_nat lo + (Z.to_nat (hi - lo) + (length bs - Z.to_nat hi + 0)) = length bs)%nat) by lia.
  rewrite E in B. exact B.
Qed.

Lemma gwf_head_bounds : GzWriteIfacePc.Buf.gwf_head_bounds_stmt.
Proof.
  intros g ia bse t n Hw Hs I0 I1 Hn Hnz Hz. cbv zeta.
  destruct Hw as (HM & HW1 & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  destruct (H1 Hs) as (Esz & _ & Hni & _ & _).
  clear HM HD HS HA HR HF H0 H1.
  unfold GzWrite_m.UINT_MAX.
  destruct (Z.eqb_spec (gz_avail_in g) 0) as [E0|E0].
  - try rewrite (proj2 (Z.eqb_eq _ _) E0). cbv iota.
    cbn [gz_set_next_in gz_next_in gz_avail_in gz_size GzWrite_m.ptr_off].
    destruct (Hz E0) as [-> ->]. rewrite E0, Z.sub_diag, Z.mod_0_l by lia.
    rewrite (Z.mod_small (gz_size g - (0 + 0))) by lia.
    split; [intros C; lia|]. repeat split; lia.
  - try rewrite (proj2 (Z.eqb_neq _ _) E0). cbv iota.
    destruct (Hnz E0) as [Eb Et].
    destruct Hni as [[A _]|(q & Eq & Q0 & A0 & Q1)]; [contradiction|].
    rewrite Eq in Eb |- *. cbn [gz_ptr_val GzWrite_m.ptr_off] in Eb |- *. subst bse t.
    replace (ia + q + gz_avail_in g - ia) with (q + gz_avail_in g) by ring.
    rewrite (Z.mod_small (q + gz_avail_in g)) by lia.
    rewrite (Z.mod_small (gz_size g - (q + gz_avail_in g))) by lia.
    split; [intros _; lia|]. repeat split; lia.
Qed.

Lemma gwf_upd_bounds : GzWriteIfacePc.Buf.gwf_upd_bounds_stmt.
Proof.
  intros g copy n cur Hw Hs Hpb Hh Hn Hpo C0 C1. cbv zeta. intros Hc.
  destruct Hw as (HM & HW1 & HW2 & HD & HS & HA & HR & HF & H0 & H1).
  destruct (H1 Hs) as (Esz & _ & Hni & _ & _).
  clear HM HD HS HA HR HF H0 H1.
  destruct Hpb as ((Pk & Pp) & Ps). rewrite Hh in Pp, Ps.
  unfold GzWrite_m.UINT_MAX, GZ_OFF_MAX in *.
  destruct (Z.eqb_spec (gz_avail_in g) 0) as [E0|E0].
  - try rewrite (proj2 (Z.eqb_eq _ _) E0) in Hc. try rewrite (proj2 (Z.eqb_eq _ _) E0). cbv iota in Hc |- *.
    cbn [gz_set_next_in gz_next_in gz_avail_in gz_size gz_pos GzWrite_m.ptr_off] in Hc |- *.
    rewrite E0 in Hc |- *. rewrite (Z.mod_small (gz_size g - (0 + 0))) in Hc by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros _; reflexivity| intros C; lia].
  - try rewrite (proj2 (Z.eqb_neq _ _) E0) in Hc. try rewrite (proj2 (Z.eqb_neq _ _) E0). cbv iota in Hc |- *.
    destruct Hni as [[A _]|(q & Eq & Q0 & A0 & Q1)]; [contradiction|].
    rewrite Eq in Hc |- *. cbn [GzWrite_m.ptr_off] in Hc |- *.
    rewrite (Z.mod_small (gz_size g - (q + gz_avail_in g))) in Hc by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros C; lia| intros _; exists q; split; [reflexivity| exact Q0]].
Qed.

Print Assumptions gwf_cells_get.
Print Assumptions gwf_cells_la0.
Print Assumptions gwf_cells_lcu.
Print Assumptions gwf_in_addr.
Print Assumptions gwf_head_bounds.
Print Assumptions gwf_upd_bounds.
