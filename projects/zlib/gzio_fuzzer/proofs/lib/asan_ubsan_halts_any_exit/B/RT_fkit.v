(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/pem/proofs/lib/A/RT_fkit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 116 of its 408 lines of code are new or changed and 69 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_freelift RT_geo0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Definition CONSTS_LITS : list (Z * Z) :=
  [ (845624, 845648); (845648, 845649); (0xc8a50, 0xc8a58); (0xc8a60, 0xc8a68); (0x161820, 0x161828); (0x163938, 0x163940);
    (0x1639ac, 0x1639ad); (0xd15e0, 0xd15e1); (0xd15e4, 0xd15e8); (0x604cc0, 0x604cc8); (0x6260c0, 0x6260c8);
    (0xc8a70, 0xc8a90); (0xd1d78, 0xd1d80); (0xd2a60, 0xd2a78); (0xc8a90, 0xc8a98); (0xca8e8, 0xca8f0); (0xd15dc, 0xd15dd);
    (0x163920, 0x163928); (821872, 821880); (859512, 859520); (821960, 821968); (859520, 859524);
    (0x16399d, 0x16399e); (0x1639a4, 0x1639a5); (0xc8a68, 0xc8a70); (0xc8a98, 0xc8aa0); (0xca8e0, 0xca8e8); (0xcf595, 0xcf596);
    (0xd2a7c, 0xd2a80); (0x1638ca, 0x1638cb); (0xc96e8, 0xc96f0); (0xc9700, 0xc9708); (0xc95d8, 0xc95e0); (0xd2a59, 0xd2a5a);
    (0xca7a0, 0xca7a8); (0xca890, 0xca898); (0xca778, 0xca780); (0x1639a3, 0x1639a4); (0xcf538, 0xcf540); (0xcf540, 0xcf544);
    (0x153fe2, 0x153fe3); (0xcf5a4, 0xcf5a8); (0xcf5ac, 0xcf5b0); (0xcf5cd, 0xcf5ce); (0x604d28, 0x604d2c); (0xc96c8, 0xc96d0);
    (0x163840, 0x163848); (0x163848, 0x163850); (0xcea30, 0xcea48); (0xcf5a8, 0xcf5ac);
    (0xca7b0, 0xca7c8); (0xcf630, 0xcf638); (0xc82d0, 0xc82e0); (0xc8968, 0xc8970); (0xc8a40, 0xc8a50); (0xc96d0, 0xc96e0);
    (0xc96f0, 0xc9700); (0xc9730, 0xc9740); (0xca770, 0xca778); (0xca7d8, 0xca7f0); (0xcf590, 0xcf594); (0x1638fc, 0x1638fd);
    (0x163c20, 0x163c21); (0xca798, 0xca7a0); (0x1639a6, 0x1639a8);

    (0xc8ab0, 0xc8ab8); (0x163983, 0x163984); (0x16399c, 0x16399d); (0x624fd8, 0x624fe0);

    (0xc96e0, 0xc96e8); (0xc8970, 0xc8978); (0xca828, 0xca830); (0xca810, 0xca818); (0xd15c0, 0xd15c8); (0x1638f2, 0x1638f3);

   (0xca790, 0xca798); (0xca7a8, 0xca7b0);

   (0x1639a5, 0x1639a6) ].

Local Lemma In_CONSTS_LITS_b : forall e : Z * Z,
  existsb (fun p => andb (Z.eqb (fst p) (fst e)) (Z.eqb (snd p) (snd e))) CONSTS_LITS = true -> In e CONSTS_LITS.
Proof.
  intros e H. apply existsb_exists in H as (p & Hp & Hq). apply andb_true_iff in Hq as (H1 & H2).
  apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. destruct p as [a b], e as [a' b']. cbn [fst snd] in *. subst. exact Hp.
Qed.

Lemma consts_rngs_kind : forall L r, In r (consts_rngs L) ->
  In r CONSTS_LITS \/ (l_T L <= fst r /\ snd r <= l_T L + 0x30) \/ r = (l_T L + 0xc60, l_T L + 0xc60 + 1)
  \/ (l_TCX L <= fst r /\ snd r <= l_TCX L + 0x10000).
Proof.
  intros L r Hr. unfold consts_rngs in Hr. unfold_consts.
  repeat (destruct Hr as [<-|Hr]; [first [solve [left; lazymatch goal with |- In ?e _ =>
                                                   lazymatch e with context [L] => fail | _ => idtac end end;
                                                 apply In_CONSTS_LITS_b; vm_compute; reflexivity]
                                         | solve [right; left; cbn [fst snd]; lia] | solve [right; right; left; reflexivity]
                                         | solve [right; right; right; cbn [fst snd]; lia]] |]).
  destruct Hr.
Qed.

Lemma dsjb_all : forall V l, forallb (fun r => dsjb V (fst r) (snd r - fst r)) l = true ->
  Forall (fun r => disjoint_from V (fst r) (snd r - fst r)) l.
Proof.
  intros V l H. apply Forall_forall. intros r Hr. exact (dsjb_sound _ _ _ (proj1 (forallb_forall _ _) H r Hr)).
Qed.
Lemma dsjb_all' : forall V l, forallb (fun r => dsjb V (fst r) (snd r)) l = true -> Forall (fun r => disjoint_from V (fst r) (snd r)) l.
Proof.
  intros V l H. apply Forall_forall. intros r Hr. exact (dsjb_sound _ _ _ (proj1 (forallb_forall _ _) H r Hr)).
Qed.

Definition DEP_LITS : list (Z * Z) :=
  [(0x1b3c58, 0x5b3c58 + 4 - 0x1b3c58); (0x5b3c68, 8); (0x1a3c48, 8); (0x1a3c58, 0x1a3c60 + 4 - 0x1a3c58)].

Lemma ris_of_whole : forall SB (W : list ivl) (DC : list Z), (forall a n, RIS_of SB <= a -> a + n <= RIS_of SB + 4096 -> disjoint_from W a n) ->
  forall c a n, 1 <= c <= 31 -> ~ In c DC -> rinfo (RIS_of SB) c <= a -> a + n <= rinfo (RIS_of SB) c + 120 -> disjoint_from W a n.
Proof. intros SB W DC H c a n Hc _ H1 H2. apply H; unfold rinfo in *; lia. Qed.

Section FKit.
Variables (Σ : rtsA) (m : mem) (W : list ivl) (D : list (Z * nat)) (DS : list nat) (TZ IZ : list ivl) (usp : Z) (DC : list Z).
Hypothesis HG : geo_ok Σ.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).

Hypothesis HW_img : forall a n, 0x10000 <= a -> a + n <= SEGTOP_A -> disjoint_from IZ a n -> disjoint_from W a n.
Hypothesis HW_T : forall a n, T <= a -> a + n <= T + 4096 -> disjoint_from TZ a n -> disjoint_from W a n.
Hypothesis HW_grant : forall i b gn a n, nth_error (startup_grants L) i = Some (b, gn) -> (i = 1 \/ i = 3 \/ i = 4 \/ i = 5)%nat ->
  b <= a -> a + n <= b + gn -> disjoint_from W a n.

Hypothesis HW_ris : forall c a n, 1 <= c <= 31 -> ~ In c DC -> rinfo (RIS_of SB) c <= a -> a + n <= rinfo (RIS_of SB) c + 120 ->
  disjoint_from W a n.
Hypothesis HW_fa : forall c a n, 1 <= c <= 31 -> ~ In c DC -> fa SB c <= a -> a + n <= fa SB c + kFaCap -> disjoint_from W a n.
Hypothesis HW_slot : forall c i st a n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> ~ In (c, i) D ->
  p_abeg SB c i <= a -> a + n <= p_abeg SB c i + ClassSize c -> disjoint_from W a n.
Hypothesis HW_shad_slot : forall c i st a n, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> ~ In (c, i) D ->
  shad (p_abeg SB c i) <= a -> a + n <= shad (p_abeg SB c i + ClassSize c) -> disjoint_from W a n.
Hypothesis HW_shad_reg : forall c a n, 1 <= c <= 31 -> ~ In c DC -> shad (rb SB c + ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) <= a ->
  a + n <= shad (rb SB c + 2 ^ 32) -> disjoint_from W a n.
Hypothesis HW_shad_app : forall lo hi a n, 0 <= lo -> hi <= 2 ^ 47 -> (hi <= l_PRB L \/ l_PRB L + 0x2000011000 <= lo) ->
  (forall k s, nth_error (sec Σ) k = Some s -> In k DS -> hi <= s_mb s \/ s_mb s + smsz (s_n s) <= lo) ->
  shad lo <= a -> a + n <= shad hi -> disjoint_from W a n.
Hypothesis HW_secmap : forall k s a n, nth_error (sec Σ) k = Some s -> ~ In k DS -> s_mb s <= a -> a + n <= s_mb s + smsz (s_n s) ->
  disjoint_from W a n.

Lemma fk_aceil : 2 ^ 44 + SHB <= l_ACEIL L /\ l_ACEIL L <= 2 ^ 47.
Proof. pose proof (g_aceil Σ HG) as (X & Y & _). lia. Qed.

Lemma fk_prb : 0 < l_PRB L /\ l_PRB L + 0x2000011000 <= l_ACEIL L /\ SEGTOP_A <= l_PRB L /\ l_PRB L <= SB
  /\ SB + 2 ^ 37 + 4096 <= l_PRB L + 0x2000011000.
Proof.
  (* plain proof. The replayed term carried 1.3.1's startup_grants (DNB's grant
     0x101fc0; 1.4 has 0x100000). PRB's grant (the list's head) is grant_ok, and g_prb places SB inside it. *)
  pose proof (g_grant Σ HG (l_PRB L) 0x2000011000 ltac:(cbn [startup_grants In]; left; reflexivity)) as (G0 & _ & G2 & _ & G4).
  pose proof (g_prb Σ HG) as (P1 & P2 & _).
  unfold SEGTOP_A in *.
  split; [lia|]. split; [lia|]. split; [destruct G4; lia|]. split; lia.
Qed.

Lemma fk_slot : forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st ->
  rb SB c <= p_abeg SB c i /\ p_abeg SB c i + ClassSize c <= rb SB c + ClassSize c * Z.of_nat (length (r_st (pr Σ c)))
  /\ ClassSize c * Z.of_nat (length (r_st (pr Σ c))) <= r_muser (pr Σ c) <= kUserCap /\ 32 <= ClassSize c.
Proof.
  intros c i st Hc Hn. pose proof HG as (_ & HR & _). destruct HR as (HR & _).
  pose proof (HR c Hc) as (W1 & _ & W3 & _). pose proof (ClassSize_range c Hc) as (Hcs & Hm).
  pose proof (proj1 (nth_error_Some (r_st (pr Σ c)) i) ltac:(rewrite Hn; discriminate)) as Hlt.
  assert (Hx : Z.of_nat i * ClassSize c + ClassSize c <= ClassSize c * Z.of_nat (length (r_st (pr Σ c)))).
  { replace (ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) with (Z.of_nat (length (r_st (pr Σ c))) * ClassSize c) by ring.
    replace (Z.of_nat i * ClassSize c + ClassSize c) with ((Z.of_nat i + 1) * ClassSize c) by ring.
    apply Z.mul_le_mono_nonneg_r; lia. }
  assert (0 <= Z.of_nat i * ClassSize c) by (apply Z.mul_nonneg_nonneg; lia).
  unfold p_abeg, rb in *. repeat split; lia.
Qed.

Lemma kv_reg : forall c, 1 <= c <= 31 -> ~ In c DC -> reg_avoid W SB c (pr Σ c).
Proof.
  intros c Hc HDC. pose proof fk_prb as (P0 & P1 & P2 & P3 & P4). pose proof HG as (_ & HR & _). destruct HR as (HR & _).
  pose proof (HR c Hc) as (W1 & W2 & W3 & W4 & W5 & W6 & _). pose proof (ClassSize_range c Hc) as (Hcs & Hm32).
  assert (Hau : 0 <= ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) by (apply Z.mul_nonneg_nonneg; lia).
  unfold reg_avoid. split; [|split].
  - apply (HW_ris c); [exact Hc | exact HDC | lia | lia].
  - apply (HW_fa c); [exact Hc | exact HDC | lia | unfold kFaCap in *; lia].
  - apply (HW_shad_reg c); [exact Hc | exact HDC | lia|].
    pose proof (div8_add (rb SB c + ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) (r_muser (pr Σ c) - ClassSize c * Z.of_nat (length (r_st (pr Σ c))))
                  ltac:(unfold rb; lia) ltac:(lia)) as X.
    assert ((rb SB c + r_muser (pr Σ c)) / 8 <= (rb SB c + 2 ^ 32) / 8) by (apply Z.div_le_mono; unfold kUserCap in *; lia).
    pose proof (Z.div_pos (r_muser (pr Σ c) - ClassSize c * Z.of_nat (length (r_st (pr Σ c)))) 8 ltac:(lia) ltac:(lia)).
    replace (rb SB c + ClassSize c * Z.of_nat (length (r_st (pr Σ c))) + (r_muser (pr Σ c) - ClassSize c * Z.of_nat (length (r_st (pr Σ c)))))
      with (rb SB c + r_muser (pr Σ c)) in X by ring.
    unfold shad. lia.
Qed.

Lemma kv_pclass : forall c, 1 <= c <= 31 -> disjoint_from TZ (pc_addr T c) 80 -> pclass_avoid W T c.
Proof. intros c Hc HZ. unfold pclass_avoid. apply HW_T; [unfold pc_addr; lia | unfold pc_addr; lia | exact HZ]. Qed.

Lemma fk_shad_le : forall a x y, 0 <= a -> 0 <= x -> 0 <= y -> shad a + x / 8 + y / 8 <= shad (a + x + y).
Proof. intros a x y Ha Hx Hy. unfold shad. pose proof (div8_add3 a x y Ha Hx Hy). pose proof (Z.div_pos a 8 ltac:(lia) ltac:(lia)). lia. Qed.

Lemma fk_shad_le2 : forall a x, 0 <= a -> 0 <= x -> shad a + x / 8 <= shad (a + x).
Proof. intros a x Ha Hx. unfold shad. pose proof (div8_add a x Ha Hx). lia. Qed.

Lemma fk_shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof. intros a b H. unfold shad. apply Z.add_le_mono_r. apply Z.div_le_mono; lia. Qed.

Lemma kv_pchunk_gen : forall c i st st', 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> ~ In (c, i) D ->
  (forall n, st' = CkAlloc n \/ st' = CkQuar n -> rz_size n + n <= ClassSize c /\ 0 <= n) -> pchunk_avoid W SB c i st'.
Proof.
  intros c i st st' Hc Hn HD Hfit. pose proof (fk_slot c i st Hc Hn) as (S1 & S2 & S3 & S4). pose proof fk_prb as (P0 & _ & _ & P3 & _).
  unfold pchunk_avoid. set (AB := p_abeg SB c i) in *. set (S := ClassSize c) in *.
  assert (HAB : 0 <= AB) by (unfold rb in S1; lia).
  assert (HS0 : 0 <= S / 8) by (apply Z.div_pos; lia).
  assert (HSE : shad AB + S / 8 <= shad (AB + S)) by exact (fk_shad_le2 AB S HAB ltac:(lia)).
  assert (SHS : forall a k, shad AB <= a -> a + k <= shad (AB + S) -> disjoint_from W a k) by (intros a k H1 H2; exact (HW_shad_slot c i st a k Hc Hn HD H1 H2)).
  assert (SL : forall a k, AB <= a -> a + k <= AB + S -> disjoint_from W a k) by (intros a k H1 H2; exact (HW_slot c i st a k Hc Hn HD H1 H2)).
  clear HD. destruct st' as [|n|n|].
  - apply SHS; lia.
  - destruct (Hfit n (or_introl eq_refl)) as (F1 & F2). destruct (fl_slot_room c n Hc F2 F1) as (R1 & R2). pose proof (fl_rz_facts n) as (R3 & R4).
    pose proof (fl_ushadow_len n F2) as U. assert (Hu : 0 <= ru8 n) by (unfold ru8; pose proof (Z.div_pos (n + 7) 8 ltac:(lia) ltac:(lia)); lia).
    assert (Hr8 : 0 <= rz_size n / 8) by (apply Z.div_pos; lia).
    split; [apply SL; lia|].
    split; [intros _; apply SL; lia|].
    pose proof (fk_shad_le AB (rz_size n) (ru8 n) HAB ltac:(lia) Hu) as E1.
    pose proof (fk_shad_mono (AB + rz_size n + ru8 n) (AB + S) ltac:(lia)) as E2.
    split.
    + rewrite length_app, Nat2Z.inj_add, farun_lenZ, U by lia.
      apply SHS; lia.
    + pose proof (fk_shad_le2 (AB + rz_size n + ru8 n) (S - rz_size n - ru8 n) ltac:(lia) ltac:(lia)) as E3.
      replace (AB + rz_size n + ru8 n + (S - rz_size n - ru8 n)) with (AB + S) in E3 by ring.
      pose proof (fk_shad_mono AB (AB + rz_size n + ru8 n) ltac:(lia)) as E4.
      assert (0 <= (S - rz_size n - ru8 n) / 8) by (apply Z.div_pos; lia).
      apply SHS; lia.
  - destruct (Hfit n (or_intror eq_refl)) as (F1 & F2). destruct (fl_slot_room c n Hc F2 F1) as (R1 & R2). pose proof (fl_rz_facts n) as (R3 & R4).
    assert (Hu : 0 <= ru8 n) by (unfold ru8; pose proof (Z.div_pos (n + 7) 8 ltac:(lia) ltac:(lia)); lia).
    assert (Hr8 : 0 <= rz_size n / 8) by (apply Z.div_pos; lia). assert (Hu8 : 0 <= ru8 n / 8) by (apply Z.div_pos; lia).
    assert (Hd8 : 0 <= (S - rz_size n - ru8 n) / 8) by (apply Z.div_pos; lia).
    split; [apply SL; lia|].
    split; [intros _; apply SL; lia|].
    rewrite !length_app, !Nat2Z.inj_add, !farun_lenZ, fdrun_lenZ by lia.
    pose proof (div8_add3 (rz_size n) (ru8 n) (S - rz_size n - ru8 n) ltac:(lia) Hu ltac:(lia)) as X.
    replace (rz_size n + ru8 n + (S - rz_size n - ru8 n)) with S in X by ring.
    apply SHS; lia.
  - apply SHS; lia.
Qed.

Lemma kv_pchunk : forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> ~ In (c, i) D -> pchunk_avoid W SB c i st.
Proof.
  intros c i st Hc Hn HD. apply (kv_pchunk_gen c i st st Hc Hn HD).
  intros n Hs. pose proof HG as (_ & HR & _). destruct HR as (HR & _).
  pose proof (HR c Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & W10 & _).
  pose proof (proj1 (Forall_forall _ _) W10 _ (nth_error_In _ _ Hn)) as X. destruct Hs as [->| ->]; cbv beta iota in X; lia.
Qed.

Lemma fk_map : forall k s, nth_error (sec Σ) k = Some s ->
  64513 <= s_n s /\ 0 < s_mb s /\ s_mb s + smsz (s_n s) <= l_ACEIL L /\ (s_mb s + smsz (s_n s) <= 0x10000 \/ SEGTOP_A <= s_mb s)
  /\ apart (s_mb s) (smsz (s_n s)) (l_PRB L) 0x2000011000 /\ apart (s_mb s) (smsz (s_n s)) (l_FSB L) 0xb09000
  /\ Forall (fun g => apart (s_mb s) (smsz (s_n s)) (fst g) (snd g)) (startup_grants L)
  /\ 6144 + ru8 (s_n s) <= smsz (s_n s) /\ s_n s <= ru8 (s_n s)
  /\ (forall k' s', nth_error (sec Σ) k' = Some s' -> k' <> k -> apart (s_mb s) (smsz (s_n s)) (s_mb s') (smsz (s_n s'))).
Proof.
  intros k s Hk. pose proof HG as (_ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & HSP & _).
  pose proof (proj1 (Forall_forall _ _) HSF s (nth_error_In _ _ Hk)) as (Hn & (G1 & G2 & G3 & G4 & G5) & Hp & Hf & HGs).
  assert (Hroom : 6144 + ru8 (s_n s) <= smsz (s_n s)).
  { unfold smsz, pg_up, needed, rounded, ru8. rewrite (rz_size_big (s_n s)) by lia. rewrite Z.max_l by lia. rewrite Z.max_l by lia.
    assert (8 * ((s_n s + 7) / 8) + 2048 + 2048 <= (8 * ((s_n s + 7) / 8) + 2048 + 2048 + 4095) / 4096 * 4096); [|lia].
    pose proof (Z.mod_pos_bound (8 * ((s_n s + 7) / 8) + 2048 + 2048 + 4095) 4096 ltac:(lia)).
    pose proof (Z.div_mod (8 * ((s_n s + 7) / 8) + 2048 + 2048 + 4095) 4096 ltac:(lia)). lia. }
  assert (Hu : s_n s <= ru8 (s_n s)) by (unfold ru8; pose proof (Z.div_mod (s_n s + 7) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (s_n s + 7) 8 ltac:(lia)); lia).
  split; [lia|]. split; [exact G1|]. split; [exact G3|]. split; [exact G5|]. split; [exact Hp|]. split; [exact Hf|]. split; [exact HGs|].
  split; [exact Hroom|]. split; [exact Hu|]. intros k' s' Hk' Hne. exact (HSP k k' s s' Hk Hk' (fun E => Hne (eq_sym E))).
Qed.

Lemma kv_schunk : forall k s, nth_error (sec Σ) k = Some s -> ~ In k DS -> schunk_avoid W s.
Proof.
  intros k s Hk HD. pose proof (fk_map k s Hk) as (Hn & G1 & G3 & G5 & Hp & _ & _ & Hroom & Hu & HSP). pose proof fk_aceil as (_ & X).
  assert (HDS : forall k' s', nth_error (sec Σ) k' = Some s' -> In k' DS -> s_mb s + smsz (s_n s) <= s_mb s' \/ s_mb s' + smsz (s_n s') <= s_mb s).
  { intros k' s' Hk' Hin. assert (k' <> k) by (intros ->; exact (HD Hin)). pose proof (HSP k' s' Hk' H) as Ha. unfold apart in Ha. lia. }
  assert (Hoff : s_mb s + smsz (s_n s) <= l_PRB L \/ l_PRB L + 0x2000011000 <= s_mb s) by (unfold apart in Hp; lia).
  assert (SH : forall a n, shad (s_mb s) <= a -> a + n <= shad (s_mb s + smsz (s_n s)) -> disjoint_from W a n).
  { intros a n H1 H2. apply (HW_shad_app (s_mb s) (s_mb s + smsz (s_n s))); [lia | lia | exact Hoff | exact HDS | exact H1 | exact H2]. }
  assert (Hu8 : 0 <= ru8 (s_n s)) by lia.
  unfold schunk_avoid.
  split; [apply (HW_secmap k s); [exact Hk | exact HD | lia | lia]|].
  split; [apply (HW_secmap k s); [exact Hk | exact HD | lia | lia]|].
  split; [apply (HW_secmap k s); [exact Hk | exact HD | lia | destruct (s_quar s); lia]|].
  pose proof (fk_shad_le2 (s_mb s) 6144 ltac:(lia) ltac:(lia)) as E1. change (6144 / 8) with 768 in E1.
  pose proof (fk_shad_le2 (s_mb s + 6144) (ru8 (s_n s)) ltac:(lia) Hu8) as E2.
  pose proof (fk_shad_le2 (s_mb s + 6144 + ru8 (s_n s)) (smsz (s_n s) - 6144 - ru8 (s_n s)) ltac:(lia) ltac:(lia)) as E3.
  replace (s_mb s + 6144 + ru8 (s_n s) + (smsz (s_n s) - 6144 - ru8 (s_n s))) with (s_mb s + smsz (s_n s)) in E3 by ring.
  assert (0 <= (smsz (s_n s) - 6144 - ru8 (s_n s)) / 8) by (apply Z.div_pos; lia). assert (0 <= ru8 (s_n s) / 8) by (apply Z.div_pos; lia).
  pose proof (fk_shad_mono (s_mb s + 6144 + ru8 (s_n s)) (s_mb s + smsz (s_n s)) ltac:(lia)) as E4.
  pose proof (fk_shad_mono (s_mb s) (s_mb s + 6144) ltac:(lia)) as E5.
  pose proof (fk_shad_mono (s_mb s + 6144) (s_mb s + 6144 + ru8 (s_n s)) ltac:(lia)) as E6.
  replace (s_mb s + 4096 + 2048) with (s_mb s + 6144) by ring.
  split; [change ((4096 + 2048) / 8) with 768; apply SH; [lia | rewrite Z.max_r by lia; lia]|].
  split.
  - apply SH; [lia|]. destruct (s_quar s); [rewrite fdrun_lenZ by (apply Z.div_pos; lia) | rewrite (fl_ushadow_len (s_n s)) by lia]; lia.
  - apply SH; [lia | ]. replace (smsz (s_n s) - 4096 - 2048 - ru8 (s_n s)) with (smsz (s_n s) - 6144 - ru8 (s_n s)) by ring.
    rewrite Z.max_r by (apply Z.div_pos; lia). lia.
Qed.

Lemma kv_sec : Forall (fun r => disjoint_from IZ (fst r) (snd r)) sec_lits -> sec_avoid W Σ.
Proof.
  intros HZ. split.
  - apply Forall_forall. intros r Hr. apply HW_img; [| | exact (proj1 (Forall_forall _ _) HZ r Hr)];
      unfold sec_lits in Hr; repeat (destruct Hr as [<-|Hr]; [cbn [fst snd]; unfold i_sec_chunks, i_sec_nres, i_sec_mutex, i_sec_page,
      i_sec_range, i_sec_sorted, i_sec_bylog, i_gstat_alloc, INST, g_instance, SEGTOP_A; lia|]); destruct Hr.
  - pose proof HG as (_ & _ & HS & _). destruct HS as (_ & Hn & _).
    apply (HW_grant 1 (l_PAB L) 0x800000); [reflexivity | lia | lia | lia].
Qed.

Lemma kv_quar : disjoint_from TZ (qcacheT T) 32 -> Forall (fun r => disjoint_from IZ (fst r) (snd r)) [(i_q_global, 32); (i_q_cmutex, 4)] ->
  (forall i, nth_error (r_st (pr Σ 24)) i = Some CkBatch -> ~ In (24, i) D) ->
  Forall (fun b => exists i, nth_error (r_st (pr Σ 24)) i = Some CkBatch /\ fst b = p_abeg (l_SB (lay Σ)) 24 i) (ql Σ ++ qg Σ) ->
  quar_avoid W Σ.
Proof.
  intros HZ HI HB HBt. split; [apply HW_T; [unfold qcacheT; lia | unfold qcacheT; lia | exact HZ]|].
  split.
  - apply Forall_forall. intros r Hr. apply HW_img; [| | exact (proj1 (Forall_forall _ _) HI r Hr)];
      destruct Hr as [<-|[<-|[]]]; cbn [fst snd]; unfold i_q_global, i_q_cmutex, INST, g_instance, SEGTOP_A; lia.
  - 
    apply Forall_forall. intros b Hb. destruct (proj1 (Forall_forall _ _) HBt b Hb) as (i & Hi & E). rewrite E.
    pose proof (fk_slot 24 i CkBatch ltac:(lia) Hi) as (S1 & S2 & S3 & S4). change (ClassSize 24) with 8192 in *.
    apply (HW_slot 24 i CkBatch); [lia | exact Hi | exact (HB i Hi) | lia | change (ClassSize 24) with 8192; lia].
Qed.

Lemma kv_dep : Forall (fun r => disjoint_from IZ (fst r) (snd r)) DEP_LITS ->
  (forall i b gn a n, nth_error (startup_grants L) i = Some (b, gn) -> (i = 6 \/ i = 7)%nat -> b <= a -> a + n <= b + gn -> disjoint_from W a n) ->
  dep_avoid W L.
Proof using HW_img.
  (* plain proof. The replayed term carried 1.3.1's startup_grants (DNB's grant
     0x101fc0; 1.4 has 0x100000, exactly the 2 ^ 20 dep_avoid names). The four depot literals are image ranges
     (HW_img); DNB and SSB are grants 6 and 7 (the premise). *)
  intros HZ HGR. unfold dep_avoid. split; [| split].
  - unfold dsjl. apply Forall_forall. intros r Hr. pose proof (proj1 (Forall_forall _ _) HZ r Hr) as Dr.
    assert (B : 0x10000 <= fst r /\ fst r + snd r <= SEGTOP_A)
      by (unfold SEGTOP_A; cbn [In] in Hr; repeat (destruct Hr as [<- | Hr]; [cbn [fst snd]; lia |]); destruct Hr).
    apply HW_img; [lia | lia | exact Dr].
  - exact (HGR 6%nat (l_DNB L) 0x100000 (l_DNB L) (2 ^ 20) eq_refl (or_introl eq_refl) ltac:(lia) ltac:(lia)).
  - exact (HGR 7%nat (l_SSB L) 0x800000 (l_SSB L) (2 ^ 23) eq_refl (or_intror eq_refl) ltac:(lia) ltac:(lia)).
Qed.

Lemma kv_ia : Forall (fun r => disjoint_from IZ (fst r) (snd r)) ia_lits -> dsjl W ia_lits.
Proof using HW_img.
  (* plain proof. Every ia_lits row is an image range, so HW_img carries IZ's
     disjointness to W. *)
  intros HZ. unfold dsjl. apply Forall_forall. intros r Hr. pose proof (proj1 (Forall_forall _ _) HZ r Hr) as Dr.
  assert (B : 0x10000 <= fst r /\ fst r + snd r <= SEGTOP_A)
    by (unfold SEGTOP_A, ia_lits in *; cbn [In] in Hr;
        repeat (destruct Hr as [<- | Hr]; [cbn [fst snd]; unfold g_ia_word, IAP; lia |]); destruct Hr).
  apply HW_img; [lia | lia | exact Dr].
Qed.

Lemma fk_fsb : forall a n, l_FSB L <= a -> a + n <= l_FSB L + 0xb09000 -> disjoint_from W a n.
Proof. intros a n H1 H2. exact (HW_grant 5 (l_FSB L) 0xb09000 a n eq_refl ltac:(lia) H1 H2). Qed.

Lemma fk_fsb_off : l_FSB L + 0xb09000 <= l_PRB L \/ l_PRB L + 0x2000011000 <= l_FSB L.
Proof. pose proof (g_apart Σ HG 0 5 _ _ ltac:(lia) eq_refl eq_refl) as X. cbn [fst snd] in X. unfold apart in X. lia. Qed.

Lemma fk_fsb_maps : forall k s, nth_error (sec Σ) k = Some s -> l_FSB L + 0xb09000 <= s_mb s \/ s_mb s + smsz (s_n s) <= l_FSB L.
Proof. intros k s Hk. pose proof (fk_map k s Hk) as (_ & _ & _ & _ & _ & Hf & _). unfold apart in Hf. lia. Qed.

Lemma kv_fs_cls : forall k, (k = 0 \/ k = 2 \/ k = 1)%nat -> fs_cls_avoid W (l_FSB L) (Z.of_nat k) (fs_of Σ k).
Proof.
  (* plain proof. The replayed term carried 1.3.1's startup_grants (DNB's grant
     0x101fc0; 1.4 has 0x100000). The hint word, the flag bytes and every frame lie in FSB's grant (fk_fsb); a frame's
     shadow lies in FSB's shadow, which HW_shad_app clears (fk_fsb_off, fk_fsb_maps). *)
  intros k Hk.
  pose proof (g_grant Σ HG (l_FSB L) 0xb09000 ltac:(cbn [startup_grants In]; do 5 right; left; reflexivity))
    as (G0 & _ & G2 & _ & _).
  pose proof fk_aceil as (X1 & X2).
  pose proof fk_fsb_off as OFF.
  pose proof HG as (_ & _ & _ & FW). destruct FW as (W0 & W2 & W1 & _).
  assert (HL : Z.of_nat (length (fss_flags (fs_of Σ k))) = NF (Z.of_nat k)).
  { destruct Hk as [-> | [-> | ->]]; cbn [fs_of];
      [exact (proj1 (proj1 W0)) | exact (proj1 (proj1 W2)) | exact (proj1 (proj1 W1))]. }
  unfold fs_cls_avoid. rewrite HL. clear HL W0 W2 W1.
  destruct Hk as [-> | [-> | ->]];
    try change (Z.of_nat 0) with 0; try change (Z.of_nat 2) with 2; try change (Z.of_nat 1) with 1;
    unfold fl_base, frame_addr;
    rewrite ?NF_0, ?NF_2, ?NF_4, ?fsz_0, ?fsz_2, ?fsz_4;
    try change (flags_off 0) with 0; try change (flags_off 2) with 24576; try change (flags_off 1) with 16384;
    (split; [apply fk_fsb; lia |]); (split; [apply fk_fsb; lia |]);
    intros p Hp _; (split; [apply fk_fsb; lia |]);
    (apply (HW_shad_app (l_FSB L) (l_FSB L + 0xb09000)); [lia | lia | lia | | apply fk_shad_mono; lia | ]);
    lazymatch goal with
    | |- shad ?a + ?x / 8 <= shad ?h =>
        pose proof (fk_shad_le2 a x ltac:(lia) ltac:(lia)) as E1; pose proof (fk_shad_mono (a + x) h ltac:(lia)) as E2; lia
    | |- _ => intros k' s' Hk' _; exact (fk_fsb_maps k' s' Hk')
    end.
Qed.

Lemma kv_fs : Forall (fun r => disjoint_from IZ (fst r) (snd r)) fs_lits -> disjoint_from TZ (T + 48) 16 -> fs_avoid W Σ.
Proof.
  (* plain proof. The replayed term carried 1.3.1's startup_grants (DNB's grant
     0x101fc0; 1.4 has 0x100000). Each part of fs_avoid: FSB's constant cell and every frame's last word lie in FSB's
     grant (fk_fsb), the three classes are kv_fs_cls, the fs_lits rows are image ranges (HW_img), DTV + 24 is in
     grant 4 (HW_grant), T + 48 is the TZ premise (HW_T). *)
  intros HZ HTZ. unfold fs_avoid. cbv zeta.
  split; [apply fk_fsb; lia |].
  split; [exact (kv_fs_cls 0%nat (or_introl eq_refl)) |].
  split; [exact (kv_fs_cls 2%nat (or_intror (or_introl eq_refl))) |].
  split; [exact (kv_fs_cls 1%nat (or_intror (or_intror eq_refl))) |].
  split.
  { unfold dsjl. apply Forall_forall. intros r Hr. pose proof (proj1 (Forall_forall _ _) HZ r Hr) as Dr.
    assert (B : 0x10000 <= fst r /\ fst r + snd r <= SEGTOP_A)
      by (unfold SEGTOP_A, fs_lits in *; cbn [In] in Hr;
          repeat (destruct Hr as [<- | Hr];
                  [cbn [fst snd]; unfold tpA, g_real_tls_get_addr, g_dtv_ptr, g_dtv1, g_got_common_flags,
                     g_intercept_tls_get_addr, g_got_verbosity, g_current_verbosity, g_tls_index, g_got_dtls_off,
                     g_tls_dtls; lia |]); destruct Hr).
    apply HW_img; [lia | lia | exact Dr]. }
  split; [apply (HW_grant 4%nat (l_DTV L) 4096); [reflexivity | lia | lia | lia] |].
  split; [apply HW_T; [lia | lia | exact HTZ] |].
  pose proof HG as (_ & _ & _ & FW). destruct FW as (_ & _ & _ & FR & _).
  apply Forall_forall. intros fk Hfk. pose proof (proj1 (Forall_forall _ _) FR fk Hfk) as (Hc & p & Hp & Ea & _).
  rewrite Ea. unfold frame_addr, fs_size.
  destruct Hc as [Hc | [Hc | Hc]]; rewrite Hc in Hp |- *;
    try change (Z.of_nat 0) with 0 in Hp; try change (Z.of_nat 2) with 2 in Hp; try change (Z.of_nat 1) with 1 in Hp;
    try change (Z.of_nat 0) with 0; try change (Z.of_nat 2) with 2; try change (Z.of_nat 1) with 1;
    rewrite ?NF_0, ?NF_2, ?NF_4 in Hp; rewrite ?fsz_0, ?fsz_2, ?fsz_4;
    try change (Z.shiftl 64 0) with 64; try change (Z.shiftl 64 2) with 256; try change (Z.shiftl 64 1) with 128;
    apply fk_fsb; lia.
Qed.

Lemma kv_shadow : shadow_avoid W L.
Proof.
  pose proof fk_aceil as (X1 & X2). pose proof fk_prb as (P0 & P1 & P2 & _).
  split.
  - pose proof (fk_shad_le2 (l_ACEIL L) (2 ^ 47 - l_ACEIL L) ltac:(unfold SHB in *; lia) ltac:(lia)) as E.
    replace (l_ACEIL L + (2 ^ 47 - l_ACEIL L)) with (2 ^ 47) in E by ring.
    assert (0 <= (2 ^ 47 - l_ACEIL L) / 8) by (apply Z.div_pos; lia).
    apply (HW_shad_app (l_ACEIL L) (2 ^ 47)); [unfold SHB in *; lia | lia | lia | | lia | rewrite Z.max_r by (apply Z.div_pos; lia); lia].
    intros k s Hk _. pose proof (fk_map k s Hk) as (_ & _ & G3 & _). lia.
  - apply Forall_forall. intros r Hr.
    assert (Hlh : 0x10000 <= fst r /\ fst r < snd r /\ snd r <= 0x6265f8) by (unfold CS_ACC in Hr; repeat (destruct Hr as [Hr|Hr]; [subst r; cbn; lia|]); destruct Hr).
    apply (HW_shad_app 0x10000 SEGTOP_A); [lia | unfold SEGTOP_A; lia | unfold SEGTOP_A in *; lia | | apply fk_shad_mono; lia | ].
    + intros k s Hk _. pose proof (fk_map k s Hk) as (Hn & G1 & _ & G5 & _ & _ & _ & Hroom & Hu & _). unfold SEGTOP_A in *. lia.
    + assert ((snd r - 1) / 8 < 806400) by (apply Z.div_lt_upper_bound; lia).
      assert (shad (snd r - 1) + 1 <= shad SEGTOP_A) by (unfold shad, SEGTOP_A; change (0x627000 / 8) with 806400; lia). lia.
Qed.

Lemma kv_consts : Forall (fun r => disjoint_from IZ (fst r) (snd r - fst r)) CONSTS_LITS -> disjoint_from TZ T 0x30 ->
  forall x, in_rngs (consts_rngs L) x -> x <> T + 0xc60 -> outside W x.
Proof.
  intros HZ HTZ x Hx Hne. unfold in_rngs in Hx. apply Exists_exists in Hx as (r & Hr & Hrx). cbv beta in Hrx.
  destruct (consts_rngs_kind L r Hr) as [Hl|[(H1 & H2)|[Er|(H1 & H2)]]].
  - pose proof (proj1 (Forall_forall _ _) HZ r Hl) as Dr.
    assert (Hrng : 0x10000 <= fst r /\ snd r <= SEGTOP_A) by (unfold CONSTS_LITS in Hl; repeat (destruct Hl as [<-|Hl]; [cbn; unfold SEGTOP_A; lia|]); destruct Hl).
    apply (disjoint_outside W (fst r) (snd r - fst r)); [apply HW_img; [lia | lia | exact Dr] | lia].
  - apply (disjoint_outside W x 1); [apply HW_T; [lia | lia | exact (dsj_sub TZ T 0x30 x 1 HTZ ltac:(lia) ltac:(lia))] | lia].
  - rewrite Er in Hrx. cbn [fst snd] in Hrx. lia.
  - apply (disjoint_outside W x 1); [|lia].
    apply (HW_grant 3 (l_TCX L) 0x10000); [reflexivity | lia | lia | lia].
Qed.

Hypothesis HW_stack : forall a n, usp <= a -> a + n <= USTACK_TOP -> disjoint_from W a n.

Lemma kv_client : Forall (fun r => disjoint_from IZ (fst r) (snd r - fst r)) CLIENT_STATIC ->
  forall (L' : list (Z * Z)), (forall p n, In (p, n) L' ->
      (exists c i, 1 <= c <= 31 /\ nth_error (r_st (pr Σ c)) i = Some (CkAlloc n) /\ p = p_ubeg SB c i n /\ ~ In (c, i) D)
      \/ (exists k s, nth_error (sec Σ) k = Some s /\ s_quar s = false /\ s_n s = n /\ p = s_ubeg s /\ ~ In k DS)) ->
  forall x, aclient L' (frames Σ) usp x -> outside W x.
Proof using HG HW_img HW_grant HW_slot HW_shad_app HW_secmap HW_stack.
  (* plain proof. The replayed term carried 1.3.1's startup_grants (DNB's grant
     0x101fc0; 1.4 has 0x100000). Proof using pins the abstraction RT_refill applies (Σ W D DS IZ usp HG HW_img
     HW_grant HW_slot HW_shad_app HW_secmap HW_stack). One case per aclient disjunct: the stack (HW_stack), a client
     static range (HW_img), a live chunk in a slot (HW_slot, reg_wf's chunk bound) or in a secondary map (HW_secmap,
     fk_map's room), a fake frame (in FSB's grant, fk_fsb), a fake frame's shadow (HW_shad_app over FSB). *)
  intros HZ L' HL' x Hx.
  pose proof (g_grant Σ HG (l_FSB L) 0xb09000 ltac:(cbn [startup_grants In]; do 5 right; left; reflexivity))
    as (G0 & _ & G2 & _ & _).
  pose proof fk_aceil as (X1 & X2).
  pose proof fk_fsb_off as OFF.
  assert (FB : forall f k, In (f, k) (frames Σ) -> l_FSB L <= f /\ f + fs_size k <= l_FSB L + 0xb09000 /\ 8 <= fs_size k).
  { intros f k Hin. pose proof HG as (_ & _ & _ & FW). destruct FW as (_ & _ & _ & FR & _).
    pose proof (proj1 (Forall_forall _ _) FR (f, k) Hin) as (Hc & p & Hp & Ea & _). cbn [fst snd] in Hc, Hp, Ea.
    rewrite Ea. unfold frame_addr, fs_size.
    destruct Hc as [Hc | [Hc | Hc]]; subst k;
      try change (Z.of_nat 0) with 0 in Hp; try change (Z.of_nat 2) with 2 in Hp; try change (Z.of_nat 1) with 1 in Hp;
      try change (Z.of_nat 0) with 0; try change (Z.of_nat 2) with 2; try change (Z.of_nat 1) with 1;
      rewrite ?NF_0, ?NF_2, ?NF_4 in Hp; rewrite ?fsz_0, ?fsz_2, ?fsz_4;
      try change (Z.shiftl 64 0) with 64; try change (Z.shiftl 64 2) with 256; try change (Z.shiftl 64 1) with 128;
      lia. }
  unfold aclient in Hx. destruct Hx as [Hs | [Hcs | [Hl | [Hf | Hfs]]]].
  - apply (disjoint_outside W x 1); [apply HW_stack; lia | lia].
  - destruct Hcs as ((lo & hi & Hin & Hr) & _).
    pose proof (proj1 (Forall_forall _ _) HZ (lo, hi) Hin) as Dr. cbn [fst snd] in Dr.
    assert (B : 0x10000 <= lo /\ hi <= SEGTOP_A)
      by (unfold SEGTOP_A; unfold CLIENT_STATIC in Hin; cbn [In] in Hin;
          repeat (destruct Hin as [Hin | Hin]; [injection Hin as <- <-; lia |]); destruct Hin).
    apply (disjoint_outside W lo (hi - lo)); [apply HW_img; [lia | lia | exact Dr] | lia].
  - destruct Hl as (p & n & Hin & Hr).
    destruct (HL' p n Hin) as [(c & i & Hc & Hi & Ep & HD) | (k & s & Hk & _ & En & Ep & HDS)].
    + pose proof HG as (_ & (RW & _) & _). pose proof (RW c Hc) as RWc. unfold reg_wf in RWc.
      destruct RWc as (_ & _ & _ & _ & _ & _ & _ & _ & _ & FA & _).
      pose proof (proj1 (Forall_forall _ _) FA (CkAlloc n) (nth_error_In _ _ Hi)) as (Hn1 & Hrz & _).
      assert (R0 : 0 <= rz_size n) by (unfold rz_size; pose proof (Z.pow_nonneg 2 (rz_log n) ltac:(lia)); lia).
      subst p. unfold p_ubeg in Hr |- *.
      apply (disjoint_outside W (p_abeg SB c i + rz_size n) n); [| lia].
      apply (HW_slot c i (CkAlloc n)); [exact Hc | exact Hi | exact HD | lia | lia].
    + pose proof (fk_map k s Hk) as (_ & _ & _ & _ & _ & _ & _ & Hroom & Hru & _).
      subst p n. unfold s_ubeg in Hr |- *.
      apply (disjoint_outside W (s_mb s + 4096 + 2048) (s_n s)); [| lia].
      apply (HW_secmap k s); [exact Hk | exact HDS | lia | lia].
  - destruct Hf as (f & k & Hin & Hr). pose proof (FB f k Hin) as (F1 & F2 & F3).
    apply (disjoint_outside W x 1); [apply fk_fsb; lia | lia].
  - destruct Hfs as (f & k & Hin & Hr). pose proof (FB f k Hin) as (F1 & F2 & F3).
    apply (disjoint_outside W x 1); [| lia].
    pose proof (fk_shad_mono (l_FSB L) f F1) as M1.
    pose proof (fk_shad_mono (f + fs_size k) (l_FSB L + 0xb09000) F2) as M2.
    apply (HW_shad_app (l_FSB L) (l_FSB L + 0xb09000)); [lia | lia | lia | | lia | lia].
    intros k' s' Hk' _. exact (fk_fsb_maps k' s' Hk').
Qed.

End FKit.
