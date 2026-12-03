(* w5b-carry P4 (          ): W5B/A/Zh_kit.v from live:J6O/A/Zh_kit.v, source md5                                  *)
(* J6O (       ,           ):              preload-both2 Both/A/Zh_kit.v          -> J6O/A/Zh_kit.v; Requires re-pointed by                   ; literals minigzip-both -> gzio-both by the mg2gz pass *)
(* [comment removed for export] *)
(* both_move (mmap-port):                 ASan tree and moved to the both r2 image *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bosegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma land_m32 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551584 = 32 * (x / 32).
Proof.
  intros x Hx. change 18446744073709551584 with (Z.ldiff (Z.ones 64) (Z.ones 5)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2^5) with 32. lia.
Qed.

Lemma le1_lit : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z_to_bv8_mod. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with (2^64). rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^56); reflexivity].
Qed.

Lemma wr_at_app : forall (m : mem) a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at bosegs m a (n1 + n2) <-> wr_at bosegs m a n1 /\ wr_at bosegs m (a + n1) n2.
Proof.
  intros m a n1 n2 H1 H2. unfold wr_at. split.
  - intros (Ha & Hb & H). repeat split; try lia.
    + intros i Hi. apply H. lia.
    + intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
  - intros ((Ha & Hb & HA) & (Ha' & Hb' & HB)). repeat split; try lia.
    intros i Hi. destruct (Z.lt_ge_cases i n1).
    + apply HA. lia.
    + replace (a + i) with (a + n1 + (i - n1)) by lia. apply HB. lia.
Qed.

Lemma rw_cells_app : forall (m : mem) A cs1 cs2,
  rw_cells bosegs m A (cs1 ++ cs2) <-> rw_cells bosegs m A cs1 /\ rw_cells bosegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  rewrite wr_at_app by lia. rewrite bytes_at_app.
  split.
  - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
    rewrite (cells_bytes_length cs1 W1) in B2. tauto.
  - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
    rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
Qed.

Lemma wr_at_sub : forall (m : mem) a n a' n', wr_at bosegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> wr_at bosegs m a' n'.
Proof.
  intros m a n a' n' (W1 & W2 & W3) H1 H2 H3. split; [lia| split; [lia|]].
  intros i Hi. replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.

Lemma rw_cells_recast : forall (m : mem) A cs cs', rw_cells bosegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells bosegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma rw_C8_CB : forall (m : mem) a w, rw_cells bosegs m a [C8 w] -> rw_cells bosegs m a [CB 8 (cells_bytes [C8 w])].
Proof.
  intros m a w H. apply (rw_cells_recast m a _ _ H); [| reflexivity]. split; [| exact I]. cbn [cell_wf].
  exact (cells_bytes_length [C8 w] (conj I I)).
Qed.

Lemma rw_cells_bytes : forall (m : mem) A cs, rw_cells bosegs m A cs -> bytes_at bosegs m A (cells_bytes cs).
Proof. intros m A cs [[_ B] _]. exact B. Qed.

Lemma Z_to_le_bytes_inv : forall (bs : list byte), Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Rb. change (bv_modulus 8) with 256 in Rb.
  assert (R0 : 0 <= bytes_le_to_Z bs).
  { clear. induction bs as [|c cs IHc]; cbn [bytes_le_to_Z]; [lia|]. pose proof (bv_unsigned_in_range 8 c) as Rc. change (bv_modulus 8) with 256 in Rc.
    rewrite lor_shiftl8_add by lia. lia. }
  rewrite lor_shiftl8_add by lia. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    symmetry. apply (Z.mod_unique_pos _ _ (bytes_le_to_Z bs)); lia.
  - rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256.
    replace ((bv_unsigned b + 256 * bytes_le_to_Z bs) / 256) with (bytes_le_to_Z bs); [exact IH|].
    apply (Z.div_unique_pos _ _ _ (bv_unsigned b)); lia.
Qed.

Lemma le8_of_bytes : forall bs : list byte, length bs = 8%nat -> exists z, 0 <= z < 2^64 /\ le8 (Z_to_bv 64 z) = bs.
Proof.
  intros bs L. exists (bytes_le_to_Z bs mod 2^64). split; [apply Z.mod_pos_bound; lia|].
  unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite Z.mod_mod by lia.
  rewrite <- (Z_to_le_bytes_inv bs) at 2. rewrite L.
  rewrite <- (Z_to_le_bytes_mod 8 (bytes_le_to_Z bs) 64) by lia. reflexivity.
Qed.

Lemma le4_of_bytes : forall bs : list byte, length bs = 4%nat -> exists z, 0 <= z < 2^32 /\ le4 (Z_to_bv 64 z) = bs.
Proof.
  intros bs L. exists (bytes_le_to_Z bs mod 2^32). assert (R : 0 <= bytes_le_to_Z bs mod 2^32 < 2^32) by (apply Z.mod_pos_bound; lia).
  split; [exact R|].
  unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). rewrite (Z.mod_small _ (2^64)) by lia.
  rewrite <- (Z_to_le_bytes_inv bs) at 2. rewrite L.
  rewrite <- (Z_to_le_bytes_mod 4 (bytes_le_to_Z bs) 32) by lia. reflexivity.
Qed.

Lemma bytes_at_inj : forall (m : mem) a (l1 l2 : list byte), bytes_at bosegs m a l1 -> bytes_at bosegs m a l2 -> length l1 = length l2 -> l1 = l2.
Proof.
  intros m a l1 l2 (_ & _ & H1) (_ & _ & H2) L. apply nth_error_ext. intros i.
  destruct (Nat.lt_ge_cases i (length l1)) as [Hi|Hi].
  - rewrite <- (H1 i Hi). rewrite <- (H2 i ltac:(lia)). reflexivity.
  - rewrite (proj2 (nth_error_None l1 i) Hi), (proj2 (nth_error_None l2 i) ltac:(lia)). reflexivity.
Qed.

Lemma wr_at_wmono' : forall (m m' : mem) a n, wr_at bosegs m a n -> wmono bosegs m m' -> wr_at bosegs m' a n.
Proof. intros m m' a n (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros i Hi. exact (W _ (H i Hi)). Qed.

Lemma zs_pub_of_bytes : forall bs : list byte, length bs = 48%nat ->
  exists ni ai ti no ao to p1 p2,
    cells_bytes (zs_pub ni ai ti no ao to p1 p2) = bs /\ cells_wf (zs_pub ni ai ti no ao to p1 p2).
Proof.
  intros bs L.
  pose proof (mk_CB_cells_bytes [8; 4; 4; 8; 8; 4; 4; 8]%nat bs L) as EB.
  pose proof (mk_CB_cells_wf [8; 4; 4; 8; 8; 4; 4; 8]%nat bs L) as WF.
  cbn [mk_CB_cells] in EB, WF. cbn [cells_wf cell_wf] in WF.
  destruct WF as (L0 & L1 & L2 & L3 & L4 & L5 & L6 & L7 & _).
  set (c0 := firstn 8 bs) in *. set (r0 := skipn 8 bs) in *.
  set (c1 := firstn 4 r0) in *. set (r1 := skipn 4 r0) in *.
  set (c2 := firstn 4 r1) in *. set (r2 := skipn 4 r1) in *.
  set (c3 := firstn 8 r2) in *. set (r3 := skipn 8 r2) in *.
  set (c4 := firstn 8 r3) in *. set (r4 := skipn 8 r3) in *.
  set (c5 := firstn 4 r4) in *. set (r5 := skipn 4 r4) in *.
  set (c6 := firstn 4 r5) in *. set (r6 := skipn 4 r5) in *.
  set (c7 := firstn 8 r6) in *.
  destruct (le8_of_bytes c0 L0) as (ni & Rni & Eni). destruct (le4_of_bytes c1 L1) as (ai & Rai & Eai).
  destruct (le8_of_bytes c3 L3) as (ti & Rti & Eti). destruct (le8_of_bytes c4 L4) as (no & Rno & Eno).
  destruct (le4_of_bytes c5 L5) as (ao & Rao & Eao). destruct (le8_of_bytes c7 L7) as (to & Rto & Eto).
  exists ni, ai, ti, no, ao, to, c2, c6. split.
  - unfold zs_pub. cbn [cells_bytes cbytes] in EB |- *. rewrite Eni, Eai, Eti, Eno, Eao, Eto. exact EB.
  - unfold zs_pub. cbn [cells_wf cell_wf]. repeat split; assumption.
Qed.

Lemma strm_cells_of_junk : forall (m : mem) S junk, rw_cells bosegs m S [CB 112 junk] -> bytes_at bosegs m (S + 64) (repeat z8 24) ->
  exists ni ai ti no ao to p1 p2 jmsg jstate jrest,
    rw_cells bosegs m S (zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jrest]).
Proof.
  intros m S junk H ZB.
  apply (rw_cells_split_CB bosegs _ _ [] 112 _ [] [48; 8; 8; 24; 24]%nat) in H; [| reflexivity]. cbn [mk_CB_cells app] in H.
  set (j0 := firstn 48 junk) in *. set (r0 := skipn 48 junk) in *. set (j1 := firstn 8 r0) in *. set (r1 := skipn 8 r0) in *.
  set (j2 := firstn 8 r1) in *. set (r2 := skipn 8 r1) in *. set (j3 := firstn 24 r2) in *. set (r3 := skipn 24 r2) in *.
  set (j4 := firstn 24 r3) in *.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (L0 & L1 & L2 & L3 & L4 & _).

  assert (E3 : j3 = repeat z8 24).
  { change [CB 48 j0; CB 8 j1; CB 8 j2; CB 24 j3; CB 24 j4] with ([CB 48 j0; CB 8 j1; CB 8 j2] ++ [CB 24 j3] ++ [CB 24 j4]) in H.
    apply rw_cells_app in H as (_ & H3). apply rw_cells_app in H3 as (H3 & _). cbn [cells_size csize Nat.add] in H3.
    apply rw_cells_bytes in H3. cbn [cells_bytes cbytes app] in H3. rewrite app_nil_r in H3.
    apply (bytes_at_inj m (S + 64) j3 (repeat z8 24)); [exact H3| exact ZB| rewrite L3, repeat_length; reflexivity]. }
  destruct (zs_pub_of_bytes j0 L0) as (ni & ai & ti & no & ao & to & p1 & p2 & EB & WFP).
  destruct (le8_of_bytes j1 L1) as (z1 & _ & E1). destruct (le8_of_bytes j2 L2) as (z2 & _ & E2).
  exists ni, ai, ti, no, ao, to, p1, p2, (Z_to_bv 64 z1), (Z_to_bv 64 z2), j4.
  apply (rw_cells_recast m S _ _ H).
  - apply cells_wf_app. split; [exact WFP|]. cbn [cells_wf cell_wf]. repeat split; try exact I. exact L4.
  - rewrite cells_bytes_app, EB. cbn [cells_bytes cbytes]. rewrite E1, E2, E3. reflexivity.
Qed.

Lemma shad_add : forall f k, f mod 8 = 0 -> k mod 8 = 0 -> shad (f + k) = shad f + k / 8.
Proof. intros f k Hf Hk. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma acc_granule0 : forall (m : mem) a, a mod 8 = 0 -> acc bosegs m a 8 -> bytes_at bosegs m (shad a) [z8].
Proof.
  intros m a Ha H. destruct (H 7 ltac:(lia)) as (b & HB & OK).
  replace (shad (a + 7)) with (shad a) in HB by (unfold shad; Z.div_mod_to_equations; lia).
  assert (E : b = z8).
  { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
    replace ((a + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
  subst b. exact HB.
Qed.

Lemma acc_of_zero_bytes : forall (m : mem) a (k : nat), a mod 8 = 0 -> 0 <= a ->
  bytes_at bosegs m (shad a) (repeat z8 k) -> acc bosegs m a (8 * Z.of_nat k).
Proof. intros m a k Ha Ha0 H. exact (acc_zero_run bosegs m a k Ha Ha0 H). Qed.

Section Kit.
Variable RT : rt_sig.

Lemma aclient_mono : forall live frames sp live' frames' sp' a,
  aclient live frames sp a -> (forall e, In e live -> In e live') -> (forall e, In e frames -> In e frames') -> sp' <= sp ->
  aclient live' frames' sp' a.
Proof.
  intros live frames sp live' frames' sp' a H HL HF Hsp. destruct H as [H|[H|[H|[H|H]]]].
  - left. lia.
  - right; left. exact H.
  - right; right; left. destruct H as (p & n & Hin & Hp). exists p, n. split; [apply HL; exact Hin| exact Hp].
  - right; right; right; left. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
  - right; right; right; right. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
Qed.

Lemma stk_wmono' : forall (m m' : mem) lo hi, stk bosegs m lo hi -> wmono bosegs m m' -> stk bosegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw'| exact (wview_mrd_A m' _ Hw')].
Qed.

Hypothesis AF : art_facts RT.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma ASTA_switch : forall (Σ Σ' : rts RT) PMc Pm c, ASTA RT Σ PMc Pm c -> rt_allow RT Σ' = rt_allow RT Σ ->
  (forall mo, ARTM RT Σ mo -> ARTM RT Σ' mo) -> ASTA RT Σ' PMc Pm c.
Proof.
  intros Σ Σ' PMc Pm c H HA HM. unfold ASTA in *. rewrite HA.
  eapply AST_conseq; [exact H| auto|]. intros mo [H1 H2]. split; [apply HM; exact H1| exact H2].
Qed.

Lemma newframe_apart : forall (Σ Σ1 : rts RT) (m1 : mem) Fr k usp a,
  ART RT Σ1 m1 -> rt_frames RT Σ1 = (Fr, k) :: rt_frames RT Σ -> rt_live RT Σ1 = rt_live RT Σ -> rt_sp0 RT Σ1 = rt_sp0 RT Σ ->
  rt_sp0 RT Σ - STACK_WIN <= usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp a ->
  ~ (Fr <= a < Fr + fs_size k) /\ ~ (shad Fr <= a < shad (Fr + fs_size k)).
Proof using AF.
  intros Σ Σ1 m1 Fr k usp a ART1 FRS LV SP0 LU Ha.
  assert (INF : In (Fr, k) (rt_frames RT Σ1)) by (rewrite FRS; left; reflexivity).
  pose proof (af_frames_range RT AF Σ1 m1 Fr k ART1 INF) as (R0 & R1 & R2 & R3).
  pose proof (af_fshadow_apart RT AF Σ1 m1 Fr k ART1 INF) as (SL & SF).
  pose proof (af_sp0_range RT AF Σ1 m1 ART1) as SPR. pose proof (af_sp0_win RT AF Σ1 m1 ART1) as SPW.
  rewrite SP0 in R1, SPR, SPW.
  assert (FSZ : 0 <= fs_size k) by (unfold fs_size; apply Z.shiftl_nonneg; lia).
  assert (SH1 : shad (Fr + fs_size k) <= 2^44 + SHB).
  { unfold shad. assert ((Fr + fs_size k) / 8 <= 2^44) by (apply Z.div_le_upper_bound; ul). lia. }
  assert (SH0 : SHB <= shad Fr) by (unfold shad; assert (0 <= Fr / 8) by (apply Z.div_pos; lia); lia).
  assert (SHM : shad Fr <= shad (Fr + fs_size k)) by (unfold shad; pose proof (Z.div_le_mono Fr (Fr + fs_size k) 8 ltac:(lia) ltac:(lia)); lia).
  destruct Ha as [H|[H|[H|[H|H]]]].
  - split; unfold SHB in *; ul.
  - pose proof (client_static_range a H). split; [destruct R2; unfold SEGTOP_A in *; lia|]. unfold SHB, SEGTOP_A in *. lia.
  - destruct H as (p & n & Hin & Hp). rewrite <- LV in Hin. destruct (R3 p n Hin); destruct (SL p n Hin); split; lia.
  - destruct H as (f & k' & Hin & Hf).
    destruct (af_frames_disj RT AF Σ1 m1 Fr k f k' [] (rt_frames RT Σ) ART1 FRS Hin) as [D|D];
      (destruct (SF f k' ltac:(rewrite FRS; right; exact Hin)) as [E|E]); split; lia.
  - destruct H as (f & k' & Hin & Hf).
    assert (INf : In (f, k') (rt_frames RT Σ1)) by (rewrite FRS; right; exact Hin).
    pose proof (af_fshadow_apart RT AF Σ1 m1 f k' ART1 INf) as (_ & SF').
    destruct (af_frames_disj RT AF Σ1 m1 Fr k f k' [] (rt_frames RT Σ) ART1 FRS Hin) as [D|D].
    + pose proof (Z.div_le_mono (Fr + fs_size k) f 8 ltac:(lia) D). destruct (SF' Fr k INF) as [E|E]; split; unfold shad in *; lia.
    + assert (FSZ' : 0 <= fs_size k') by (unfold fs_size; apply Z.shiftl_nonneg; lia).
      pose proof (Z.div_le_mono (f + fs_size k') Fr 8 ltac:(lia) D). destruct (SF' Fr k INF) as [E|E]; split; unfold shad in *; lia.
Qed.

End Kit.

Definition zal (k x r : Z) : Prop := (x mod k = r)%Z.
Lemma zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k)%Z. rewrite <- H. apply Z.div_mod. lia. Qed.
Ltac zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Ltac zget_mod t :=
  lazymatch type of t with
  | (?x mod ?k = ?r)%Z => let H' := fresh "Hzm" in pose proof t as H'
  | ?A /\ ?B => first [ zget_mod constr:(proj1 t) | zget_mod constr:(proj2 t) ]
  end.
Ltac zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => zlit x; zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (zal k x r) in H
  | H : context [(?x mod ?k = ?r)%Z] |- _ =>
      lazymatch type of H with (_ mod _ = _)%Z => fail | _ => idtac end;
      (try zget_mod H); change (x mod k = r)%Z with (zal k x r) in H
  end;
  repeat match goal with
  | H : context [(2 ^ ?k)%Z] |- _ => let T := type of H in zify_arith_prop T;
      let v := eval cbv in (2 ^ k)%Z in lazymatch v with Zpos _ => change (2 ^ k)%Z with v in H end
  end.

Ltac to_cps RT AF W c Hc Σ MST :=
  lazymatch type of W with evt bosegs _ ?X =>
    let W' := fresh "W'" in
    assert (W' : forall ms, eq X ms -> evt bosegs _ ms) by (intros ms <-; exact W);
    clear W; apply (cps_realizes bosegs _ _ _ c (asta_evt' RT AF Σ _ _ _ MST W') Hc); clear W' end.
