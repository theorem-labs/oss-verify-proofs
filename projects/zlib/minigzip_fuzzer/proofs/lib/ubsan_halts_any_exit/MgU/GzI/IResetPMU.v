(** * MgU.GzI.IResetPMU — inflateReset at the FULL relation on gzio's plain image (       , gzio H1d D1p; R0's [ireset_spec]
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
    [MgU/GzI/IResetPMU, zlib 1.4:        2026-11-12.  GzI/IResetP (union u5's 1.4 text) ported to minigzip's UBSan
     image MU by                       , the rules of        's                      (psegs -> usegs, MU's
     pcs and addresses, the image bound 0x42000, the MU stream relation GzI/IInstRU / IInstRUi for
     IInstRS / IInstRSi); hand edits for UBSan's checks are marked (* MU: *).]
      at raw arguments, ahead of        's IReal move; restated for zlib 1.4 by unit-d, 2026-11-07, gzio item A2)

    [ireset_rawP]: inflateReset(strm) as a [call_contract] over GzI/IInstRS's [zriSU]. From the stream's public cells
    ([zs_head]) and [zriSU m S z s As W], the reset's machine run (GzI/GiResetWMU.gir_reset) returns Z_OK, leaves the
    public cells with the model's totals and [zriSU m' S (zrk s z) (rk_upd (rw_upd s)) As W], GzI/IResetM's model of
    [Inflate.inflateReset] (any variant with the aux fields); nothing is allocated and the caller's [Kx] is kept.
    At zlib 1.4 inflateReset makes a 32-byte frame (so the section takes GzI/GiResetWC's stack laws and
    [STK_RESET]), clears data_type, and keeps the window only when wbits = reqbits. So [ireset_rawP] takes two more
    premises: the model state's wbits is 15 (reqbits, as gzio's inflateInit2 sets it), and the window, once
    allocated, is owned (so it lies below the free stack the frame writes).
    - [reset_readout]: each cell gir_reset reads, out of [zs_head], [zsprivS] and ISLayout's 1.4 scalars (GzI/ICellB);
    - [reset_writeback]: the written ranges are exactly the frame and GiResetWCMU.gir_W, so every other byte agrees
      ([munch]): the scalars through the line's fupdW (DU/Zi/ZiResetU), the arrays and the window through
      GzI/IRepSK. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiResetWMU GiResetWCMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require IBridgeMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState Inflate.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateIeq InflateInv InflateInvCall InflateInvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require PropExec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require MemRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRepS IRepSK IInstRU IResetM IResetSm.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require ICellB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** ** cell-list plumbing *)
Lemma rwc_app : forall segs (m : mem) A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

Lemma rwc_cons : forall segs (m : mem) A c cs A', rw_cells segs m A [c] -> rw_cells segs m A' cs ->
  A' = A + Z.of_nat (csize c) -> rw_cells segs m A (c :: cs).
Proof.
  intros segs m A c cs A' H1 H2 E. subst A'. apply (proj2 (rwc_app segs m A [c] cs)). split; [exact H1|].
  cbn [cells_size]. rewrite Nat.add_0_r. exact H2.
Qed.

Lemma rwc_uncons : forall segs (m : mem) A c cs A', rw_cells segs m A (c :: cs) -> A' = A + Z.of_nat (csize c) ->
  rw_cells segs m A [c] /\ rw_cells segs m A' cs.
Proof.
  intros segs m A c cs A' H E. subst A'. apply (proj1 (rwc_app segs m A [c] cs)) in H.
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

Lemma rwc_recast : forall segs (m : mem) A cs cs', rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  cells_size cs' = cells_size cs -> rw_cells segs m A cs'.
Proof. intros segs m A cs cs' [[Wf B] Wr] Wf' Eb Es. split; [split; [exact Wf'| rewrite Eb; exact B]| rewrite Es; exact Wr]. Qed.

Lemma wr_at_sub : forall segs (m : mem) A n a k, wr_at segs m A n -> A <= a -> a + k <= A + n -> 0 <= k -> wr_at segs m a k.
Proof.
  intros segs m A n a k (H0 & H1 & H) Ha Hk Hk0. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a + i) with (A + (a - A + i)) by lia. apply H. lia.
Qed.

(** two adjacent 4-byte fields as one 8-byte cell, and back (ZiResetU's le8_split / rw_cells_join44 / split8) *)
Lemma le_bytes_add : forall n k z, Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add app Z.of_nat Z.mul]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. f_equal. rewrite IH. f_equal. f_equal.
    rewrite Z.shiftr_shiftr by lia. f_equal. lia.
Qed.

Lemma le8_split : forall v, Z_to_le_bytes 8 v = Z_to_le_bytes 4 v ++ Z_to_le_bytes 4 (v / 2^32).
Proof.
  intros v. change 8%nat with (4 + 4)%nat. rewrite le_bytes_add. change (8 * Z.of_nat 4) with 32.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma rwc_split8 : forall segs (m : mem) A v, rw_cells segs m A [C8 (wz v)] ->
  rw_cells segs m A [C4 (wz v); C4 (wz (v / 2^32))].
Proof.
  intros segs m A v H. eapply rwc_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite ICellB.le8_Z_to_bv, !ICellB.le4_Z_to_bv. symmetry. apply le8_split.
Qed.

Lemma rwc_join44 : forall segs (m : mem) A a b, rw_cells segs m A [C4 (wz a); C4 (wz b)] ->
  rw_cells segs m A [C8 (wz (a mod 2^32 + 2^32 * (b mod 2^32)))].
Proof.
  intros segs m A a b H. eapply rwc_recast; [exact H| cbn; repeat split; reflexivity| |cbn; reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. rewrite ICellB.le8_Z_to_bv, !ICellB.le4_Z_to_bv, le8_split.
  pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)). pose proof (Z.mod_pos_bound b (2^32) ltac:(lia)).
  f_equal.
  - rewrite <- (Z_to_le_bytes_mod 4 (a mod 2^32 + 2^32 * (b mod 2^32)) 32) by (cbn; lia).
    rewrite <- (Z_to_le_bytes_mod 4 a 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.mod_add by lia. apply Z.mod_mod. lia.
  - rewrite <- (Z_to_le_bytes_mod 4 b 32) by (cbn; lia). f_equal.
    rewrite (Z.mul_comm (2^32)), Z.div_add by lia. rewrite Z.div_small by lia. lia.
Qed.

Lemma le4_eq_mod : forall a b, a mod 2^32 = b mod 2^32 -> Z_to_le_bytes 4 a = Z_to_le_bytes 4 b.
Proof.
  intros a b E. rewrite <- (Z_to_le_bytes_mod 4 a 32), <- (Z_to_le_bytes_mod 4 b 32) by (cbn; lia). rewrite E. reflexivity.
Qed.

(** a byte list read as a number and back (GzI/GiCalls' copies of P.Printf_lib's two lemmas) *)
Lemma rs_bytes_le_to_Z_range : forall bs : list byte, (0 <= bytes_le_to_Z bs < 2^(8 * Z.of_nat (length bs)))%Z.
Proof.
  induction bs as [|b bs IH]; cbn [bytes_le_to_Z length]; [cbn; lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  assert (Hs : (0 <= Z.shiftl (bytes_le_to_Z bs) 8)%Z) by (apply Z.shiftl_nonneg; lia).
  split. { apply Z.lor_nonneg. lia. }
  pose proof (Z.add_lor_land (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as E.
  pose proof (Z.land_nonneg (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) as L.
  rewrite Z.shiftl_mul_pow2 in * by lia.
  replace (2 ^ (8 * Z.of_nat (S (length bs))))%Z with (2^8 * 2 ^ (8 * Z.of_nat (length bs)))%Z.
  2:{ rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  nia.
Qed.

Lemma rs_Z_to_le_bytes_to_Z : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb. change (2^Z.of_N 8)%Z with (2^8)%Z in Hb.
  pose proof (rs_bytes_le_to_Z_range bs) as HR.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?z) with (z mod 2^8)%Z.
    rewrite <- Z.land_ones by lia. rewrite Z.land_lor_distr_l.
    replace (Z.land (Z.shiftl (bytes_le_to_Z bs) 8) (Z.ones 8)) with 0%Z.
    2:{ symmetry. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
        destruct (Z.ltb_spec0 i 8).
        - rewrite Z.shiftl_spec_low by lia. reflexivity.
        - rewrite Z.ones_spec_high by lia. apply andb_false_r. }
    rewrite Z.lor_0_r, Z.land_ones by lia. apply Z.mod_small. lia.
  - rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
    rewrite (Z.shiftr_div_pow2 _ 8), Z.div_small by lia.
    rewrite Z.lor_0_l. exact IH.
Qed.

Lemma rs_le4_bytes : forall bs : list byte, length bs = 4%nat -> le4 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold le4, le_bytes_to_word.
  pose proof (rs_bytes_le_to_Z_range bs) as HR. rewrite HL in HR. change (2 ^ (8 * Z.of_nat 4)) with (2^32) in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply rs_Z_to_le_bytes_to_Z.
Qed.

(** the z_stream's data_type word, which 1.4's inflateReset clears: the private part's [CB 8] at 88 as data_type's
    C4 and the pad's [CB 4], and back *)
Lemma cb8_split : forall segs (m : mem) A (j : list byte), rw_cells segs m A [CB 8 j] ->
  rw_cells segs m A [C4 (le_bytes_to_word (firstn 4 j))] /\ rw_cells segs m (A + 4) [CB 4 (skipn 4 j)].
Proof.
  intros segs m A j H.
  assert (L : length j = 8%nat) by (destruct H as [[[L _] _] _]; exact L).
  assert (L1 : length (firstn 4 j) = 4%nat) by (rewrite length_firstn; lia).
  assert (L2 : length (skipn 4 j) = 4%nat) by (rewrite skipn_length; lia).
  assert (H2 : rw_cells segs m A [C4 (le_bytes_to_word (firstn 4 j)); CB 4 (skipn 4 j)]).
  { eapply rwc_recast; [exact H| cbn [cells_wf cell_wf]; split; [exact I| split; [exact L2| exact I]]| |cbn; reflexivity].
    cbn [cells_bytes cbytes]. rewrite rs_le4_bytes by exact L1. rewrite !app_nil_r. apply firstn_skipn. }
  exact (rwc_uncons segs m A _ _ (A + 4) H2 ltac:(cbn; lia)).
Qed.

Lemma cb8_join : forall segs (m : mem) A (v : word) (b : list byte), rw_cells segs m A [C4 v] ->
  rw_cells segs m (A + 4) [CB 4 b] -> rw_cells segs m A [CB 8 (le4 v ++ b)].
Proof.
  intros segs m A v b H1 H2.
  assert (L : length b = 4%nat) by (destruct H2 as [[[L _] _] _]; exact L).
  assert (H : rw_cells segs m A [C4 v; CB 4 b]) by (apply (rwc_cons segs m A _ _ (A + 4)); [exact H1| exact H2| cbn; lia]).
  eapply rwc_recast; [exact H| | |cbn; reflexivity].
  - cbn [cells_wf cell_wf]. split; [| exact I]. rewrite length_app, length_le4, L. reflexivity.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
Qed.

(** an E1 cell whose bytes agree pointwise *)
Lemma cell_agreeZ : forall segs (m m' : mem) a w v, MemRel.cell segs m a w v ->
  (forall x, a <= x < a + Z.of_nat w -> m' (wa x) = m (wa x)) -> 0 <= a -> a + Z.of_nat w <= 2^64 ->
  MemRel.cell segs m' a w v.
Proof.
  intros segs m m' a w v C AG A0 A1.
  apply (MemRel.cell_agree_out segs (fr_on a (Z.of_nat w)) m m' a w v); [| apply disj_on; lia| lia| lia| exact C].
  apply agree_on_out; [lia| lia|]. intros x Hx. pose proof (AG _ Hx) as E. unfold wa in E.
  rewrite Z_to_bv_bv_unsigned in E. exact E.
Qed.

(** ** the scalars after writes to a list of ranges (ZiResetU's fupdW, over any segment list) *)
Fixpoint fupdW (segs : list Segment) (Wr : list (Z * Z)) (m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: t, v' :: t' =>
      ((v' = v /\ disjoint_from Wr (A + o) (Z.of_nat w)) \/ MemRel.cell segs m' (A + o) w v') /\ fupdW segs Wr m' A L' t t'
  | _, _, _ => False
  end.

Lemma fields_fupdW : forall segs (m m' : mem) Wr A L vs vs' size,
  MemRel.fields segs m A L vs -> MemRel.layout_within L size = true ->
  (forall x, A <= x < A + size -> outside Wr x -> m' (wa x) = m (wa x)) ->
  fupdW segs Wr m' A L vs vs' -> 0 <= A -> A + size <= 2^64 -> MemRel.fields segs m' A L vs'.
Proof.
  intros segs m m' Wr A L. induction L as [|[o w] L IH]; intros vs vs' size HF HL AG HU A0 A1.
  - destruct vs; [|destruct HF]. destruct vs'; [exact I| destruct HU].
  - destruct vs as [|v vs]; [destruct HF|]. destruct vs' as [|v' vs']; [destruct HU|].
    destruct HF as [C HF]. destruct HU as [HU1 HU].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs vs' size HF HL' AG HU A0 A1)].
    destruct HU1 as [[-> D] | C']; [| exact C'].
    apply (cell_agreeZ segs m m' _ w _ C); [intros x Hx; apply AG; [lia| eapply disjoint_outside; [exact D| exact Hx]]| lia | lia].
Qed.

Ltac fupdW_go Cs :=
  repeat match goal with
  | |- True => exact I
  | |- _ /\ _ => split
  | |- _ \/ _ =>
      first [left; split; [reflexivity| cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ];
                            repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia]
            | right; Cs]
  end.

Section Plain.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(** 1.4's adjacent 4-byte pairs the reset reads as one word: havedict / flags (24), wsize / whave (72), sane / back
    (7160) *)
Definition hd_fl (s : inflate_state) : Z := is_havedict s mod 2^32 + 2^32 * (is_flags s mod 2^32).
Definition ws_hv (s : inflate_state) : Z := is_wsize s mod 2^32 + 2^32 * (is_whave s mod 2^32).
Definition sn_bk (s : inflate_state) : Z := is_sane s mod 2^32 + 2^32 * (is_back s mod 2^32).

Lemma rw8 : forall (m : mem) As a v, MemRel.cell usegs m a 8 v -> wr_at usegs m As 7176 -> As <= a -> a + 8 <= As + 7176 ->
  rw_cells usegs m a [C8 (wz v)].
Proof. intros m As a v C W H1 H2. apply ICellB.rw_C8_of_cell; [exact C| eapply wr_at_sub; [exact W| lia| lia| lia]]. Qed.

Lemma rw4 : forall (m : mem) As a v, MemRel.cell usegs m a 4 v -> wr_at usegs m As 7176 -> As <= a -> a + 4 <= As + 7176 ->
  rw_cells usegs m a [C4 (wz v)].
Proof. intros m As a v C W H1 H2. apply ICellB.rw_C4_of_cell; [exact C| eapply wr_at_sub; [exact W| lia| lia| lia]]. Qed.

(** *** the read-out: what gir_reset reads, from the public cells and the relation's exact part *)
Lemma reset_readout : forall (m : mem) S ni ai no ao p1 p2 z t As W,
  rw_cells usegs m S (zs_head ni ai (zs_total_in z) no ao (zs_total_out z) p1 p2) ->
  srepS_at usegs LF_U DF_U MgU.P.Z_drep.Z_ZCALLOC MgU.P.Z_drep.Z_ZCFREE placedU msgokU m S z t As W ->
  is_wbits t = 15 ->
  exists msgp vdt,
  rw_cells usegs m (S + 16) [C8 (wz (zs_total_in z))]
  /\ rw_cells usegs m (S + 40) [C8 (wz (zs_total_out z)); C8 (wz msgp); C8 (wz As); C8 (wz MgU.P.Z_drep.Z_ZCALLOC);
                                C8 (wz MgU.P.Z_drep.Z_ZCFREE)]
  /\ rw_cells usegs m (S + 88) [C4 vdt]
  /\ rw_cells usegs m (S + 96) [C8 (wz (zs_adler z))]
  /\ rw_cells usegs m As (gir_head_pre S (is_mode t) (is_wrap t) 6 (wz (is_last t)) (wz (hd_fl t)) (wz (is_dmax t)))
  /\ rw_cells usegs m (As + 48) (gir_mid_pre 15 (wz (is_total t)) (wz (is_head t)) (wz (ws_hv t)) (wz (is_wnext t)))
  /\ rw_cells usegs m (As + 96) [C8 (wz (is_hold t)); C4 (wz (is_bits t))]
  /\ rw_cells usegs m (As + 120) [C8 (wz (ISLayout.codeptr_addr LF_U DF_U As (is_lencode t)));
                                  C8 (wz (ISLayout.codeptr_addr LF_U DF_U As (is_distcode t)))]
  /\ rw_cells usegs m (As + 160) [C8 (wz (As + 1384 + 4 * is_next t))]
  /\ rw_cells usegs m (As + 7160) [C8 (wz (sn_bk t))].
Proof.
  intros m S ni ai no ao p1 p2 z t As W ZH SA WB.
  unfold srepS_at, zsprivS, isk_wrS, ISLayout.isl_scalars, IS_SIZE_S in SA.
  destruct SA as (((msgp & jdt & jrs & MO & ZC) & ZR) & HH & HW & HM & SC & CL & CW & CC & CWn & RG & (WS & WW & WP)
                  & AP & IV).
  change ISLayout.isl_SIZE with 7176 in WS. pose proof WS as (WS0 & WS1 & _).
  unfold zs_head in ZH.
  destruct (rwc_uncons _ _ _ _ _ (S + 8) ZH ltac:(cbn; lia)) as (Zni & ZH8).
  destruct (rwc_uncons _ _ _ _ _ (S + 12) ZH8 ltac:(cbn; lia)) as (Zai & ZH12).
  destruct (rwc_uncons _ _ _ _ _ (S + 16) ZH12 ltac:(cbn; lia)) as (Zp1 & ZH16).
  destruct (rwc_uncons _ _ _ _ _ (S + 24) ZH16 ltac:(cbn; lia)) as (ZT & ZH24).
  destruct (rwc_uncons _ _ _ _ _ (S + 32) ZH24 ltac:(cbn; lia)) as (Zno & ZH32).
  destruct (rwc_uncons _ _ _ _ _ (S + 36) ZH32 ltac:(cbn; lia)) as (Zao & ZH36).
  destruct (rwc_uncons _ _ _ _ _ (S + 40) ZH36 ltac:(cbn; lia)) as (Zp2 & ZTO).
  destruct (rwc_uncons _ _ _ _ _ (S + 56) ZC ltac:(cbn; lia)) as (Cmsg & ZC56).
  destruct (rwc_uncons _ _ _ _ _ (S + 64) ZC56 ltac:(cbn; lia)) as (Cst & ZC64).
  destruct (rwc_uncons _ _ _ _ _ (S + 72) ZC64 ltac:(cbn; lia)) as (Cza & ZC72).
  destruct (rwc_uncons _ _ _ _ _ (S + 80) ZC72 ltac:(cbn; lia)) as (Czf & ZC80).
  destruct (rwc_uncons _ _ _ _ _ (S + 88) ZC80 ltac:(cbn; lia)) as (Cop & ZC88).
  destruct (rwc_uncons _ _ _ _ _ (S + 96) ZC88 ltac:(cbn; lia)) as (Cjdt & ZC96).
  destruct (rwc_uncons _ _ _ _ _ (S + 104) ZC96 ltac:(cbn; lia)) as (Cad & Cjrs).
  destruct (cb8_split _ _ _ _ Cjdt) as (Cdt & _).
  exists msgp, (le_bytes_to_word (firstn 4 jdt)).
  (* ISLayout's 1.4 fields: (index, offset, width); reqwrap (32) and reqbits (33) are the layout's constants 6, 15 *)
  pose proof (MemRel.fields_nth usegs m As _ _ 0 0 8%nat _ SC eq_refl eq_refl) as F0.
  pose proof (MemRel.fields_nth usegs m As _ _ 1 8 4%nat _ SC eq_refl eq_refl) as F8.
  pose proof (MemRel.fields_nth usegs m As _ _ 2 12 4%nat _ SC eq_refl eq_refl) as F12.
  pose proof (MemRel.fields_nth usegs m As _ _ 3 16 4%nat _ SC eq_refl eq_refl) as F16.
  pose proof (MemRel.fields_nth usegs m As _ _ 32 20 4%nat _ SC eq_refl eq_refl) as F20.
  pose proof (MemRel.fields_nth usegs m As _ _ 4 24 4%nat _ SC eq_refl eq_refl) as F24.
  pose proof (MemRel.fields_nth usegs m As _ _ 5 28 4%nat _ SC eq_refl eq_refl) as F28.
  pose proof (MemRel.fields_nth usegs m As _ _ 6 32 4%nat _ SC eq_refl eq_refl) as F32.
  pose proof (MemRel.fields_nth usegs m As _ _ 8 48 8%nat _ SC eq_refl eq_refl) as F48.
  pose proof (MemRel.fields_nth usegs m As _ _ 9 56 8%nat _ SC eq_refl eq_refl) as F56.
  pose proof (MemRel.fields_nth usegs m As _ _ 33 64 4%nat _ SC eq_refl eq_refl) as F64.
  pose proof (MemRel.fields_nth usegs m As _ _ 10 68 4%nat _ SC eq_refl eq_refl) as F68.
  pose proof (MemRel.fields_nth usegs m As _ _ 11 72 4%nat _ SC eq_refl eq_refl) as F72.
  pose proof (MemRel.fields_nth usegs m As _ _ 12 76 4%nat _ SC eq_refl eq_refl) as F76.
  pose proof (MemRel.fields_nth usegs m As _ _ 13 80 4%nat _ SC eq_refl eq_refl) as F80.
  pose proof (MemRel.fields_nth usegs m As _ _ 15 96 8%nat _ SC eq_refl eq_refl) as F96.
  pose proof (MemRel.fields_nth usegs m As _ _ 16 104 4%nat _ SC eq_refl eq_refl) as F104.
  pose proof (MemRel.fields_nth usegs m As _ _ 20 120 8%nat _ SC eq_refl eq_refl) as F120.
  pose proof (MemRel.fields_nth usegs m As _ _ 21 128 8%nat _ SC eq_refl eq_refl) as F128.
  pose proof (MemRel.fields_nth usegs m As _ _ 28 160 8%nat _ SC eq_refl eq_refl) as F160.
  pose proof (MemRel.fields_nth usegs m As _ _ 29 7160 4%nat _ SC eq_refl eq_refl) as F7160.
  pose proof (MemRel.fields_nth usegs m As _ _ 30 7164 4%nat _ SC eq_refl eq_refl) as F7164.
  cbn [ISLayout.q_strm] in F0. rewrite Z.add_0_r in F0.
  rewrite WB in F68.
  pose proof (rw8 m As _ _ F0 WS ltac:(lia) ltac:(lia)) as R0.
  pose proof (rw4 m As _ _ F8 WS ltac:(lia) ltac:(lia)) as R8.
  pose proof (rw4 m As _ _ F12 WS ltac:(lia) ltac:(lia)) as R12.
  pose proof (rw4 m As _ _ F16 WS ltac:(lia) ltac:(lia)) as R16.
  pose proof (rw4 m As _ _ F20 WS ltac:(lia) ltac:(lia)) as R20.
  pose proof (rw4 m As _ _ F24 WS ltac:(lia) ltac:(lia)) as R24.
  pose proof (rw4 m As _ _ F28 WS ltac:(lia) ltac:(lia)) as R28.
  pose proof (rw4 m As _ _ F32 WS ltac:(lia) ltac:(lia)) as R32.
  pose proof (rw8 m As _ _ F48 WS ltac:(lia) ltac:(lia)) as R48.
  pose proof (rw8 m As _ _ F56 WS ltac:(lia) ltac:(lia)) as R56.
  pose proof (rw4 m As _ _ F64 WS ltac:(lia) ltac:(lia)) as R64.
  pose proof (rw4 m As _ _ F68 WS ltac:(lia) ltac:(lia)) as R68.
  pose proof (rw4 m As _ _ F72 WS ltac:(lia) ltac:(lia)) as R72.
  pose proof (rw4 m As _ _ F76 WS ltac:(lia) ltac:(lia)) as R76.
  pose proof (rw4 m As _ _ F80 WS ltac:(lia) ltac:(lia)) as R80.
  pose proof (rw8 m As _ _ F96 WS ltac:(lia) ltac:(lia)) as R96.
  pose proof (rw4 m As _ _ F104 WS ltac:(lia) ltac:(lia)) as R104.
  pose proof (rw8 m As _ _ F120 WS ltac:(lia) ltac:(lia)) as R120.
  pose proof (rw8 m As _ _ F128 WS ltac:(lia) ltac:(lia)) as R128.
  pose proof (rw8 m As _ _ F160 WS ltac:(lia) ltac:(lia)) as R160.
  pose proof (rw4 m As _ _ F7160 WS ltac:(lia) ltac:(lia)) as R7160.
  pose proof (rw4 m As _ _ F7164 WS ltac:(lia) ltac:(lia)) as R7164.
  split; [exact ZT|].
  split.
  { apply (rwc_cons usegs m (S + 40) _ _ (S + 48)); [exact ZTO| | cbn; lia].
    apply (rwc_cons usegs m (S + 48) _ _ (S + 56)); [exact Cmsg| | cbn; lia].
    apply (rwc_cons usegs m (S + 56) _ _ (S + 64)); [exact Cst| | cbn; lia].
    apply (rwc_cons usegs m (S + 64) _ _ (S + 72)); [exact Cza| exact Czf| cbn; lia]. }
  split; [exact Cdt|].
  split; [exact Cad|].
  split.
  { unfold gir_head_pre.
    apply (rwc_cons usegs m As _ _ (As + 8)); [exact R0| | cbn; lia].
    apply (rwc_cons usegs m (As + 8) _ _ (As + 12)); [exact R8| | cbn; lia].
    apply (rwc_cons usegs m (As + 12) _ _ (As + 16)); [exact R12| | cbn; lia].
    apply (rwc_cons usegs m (As + 16) _ _ (As + 20)); [exact R16| | cbn; lia].
    apply (rwc_cons usegs m (As + 20) _ _ (As + 24)); [exact R20| | cbn; lia].
    apply (rwc_cons usegs m (As + 24) _ _ (As + 32)); [| exact R32| cbn; lia].
    unfold hd_fl. apply rwc_join44.
    apply (rwc_cons usegs m (As + 24) _ _ (As + 28)); [exact R24| exact R28| cbn; lia]. }
  split.
  { unfold gir_mid_pre.
    apply (rwc_cons usegs m (As + 48) _ _ (As + 56)); [exact R48| | cbn; lia].
    apply (rwc_cons usegs m (As + 56) _ _ (As + 64)); [exact R56| | cbn; lia].
    apply (rwc_cons usegs m (As + 64) _ _ (As + 68)); [exact R64| | cbn; lia].
    apply (rwc_cons usegs m (As + 68) _ _ (As + 72)); [exact R68| | cbn; lia].
    apply (rwc_cons usegs m (As + 72) _ _ (As + 80)); [| exact R80| cbn; lia].
    unfold ws_hv. apply rwc_join44.
    apply (rwc_cons usegs m (As + 72) _ _ (As + 76)); [exact R72| exact R76| cbn; lia]. }
  split; [apply (rwc_cons usegs m (As + 96) _ _ (As + 104)); [exact R96| exact R104| cbn; lia]|].
  split; [apply (rwc_cons usegs m (As + 120) _ _ (As + 128)); [exact R120| exact R128| cbn; lia]|].
  split; [exact R160|].
  unfold sn_bk. apply rwc_join44.
  apply (rwc_cons usegs m (As + 7160) _ _ (As + 7164)); [exact R7160| exact R7164| cbn; lia].
Qed.

(** *** the write-back: gir_reset's written cells, and every other byte as it was *)
Ltac disj_go := unfold gir_W; cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia.

Lemma reset_writeback : forall (m m' : mem) S ni ai no ao p1 p2 z t As W lo hi,
  rw_cells usegs m S (zs_head ni ai (zs_total_in z) no ao (zs_total_out z) p1 p2) ->
  srepS_at usegs LF_U DF_U MgU.P.Z_drep.Z_ZCALLOC MgU.P.Z_drep.Z_ZCFREE placedU msgokU m S z t As W ->
  munch ((lo, hi) :: gir_W S As) m m' -> wmono usegs m m' ->
  S + 112 <= lo -> As + 7176 <= lo -> (W <> 0 -> W + arr_len (is_window t) <= lo) ->
  rw_cells usegs m' (S + 16) [C8 (wz 0)] ->
  rw_cells usegs m' (S + 40) [C8 (wz 0); C8 (wz 0); C8 (wz As); C8 (wz MgU.P.Z_drep.Z_ZCALLOC); C8 (wz MgU.P.Z_drep.Z_ZCFREE)] ->
  rw_cells usegs m' (S + 88) [C4 (wz 0)] ->
  rw_cells usegs m' (S + 96) [C8 (wz (Z.land (is_wrap t) 1))] ->
  rw_cells usegs m' As (gir_head_post S 6) ->
  rw_cells usegs m' (As + 48) (gir_mid_post 15) ->
  rw_cells usegs m' (As + 96) [C8 (wz 0); C4 (wz 0)] ->
  rw_cells usegs m' (As + 120) [C8 (wz (As + 1384)); C8 (wz (As + 1384))] ->
  rw_cells usegs m' (As + 160) [C8 (wz (As + 1384))] ->
  rw_cells usegs m' (As + 7160) [C8 (wz 18446744069414584321)] ->
  (exists p1' p2', rw_cells usegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
  /\ srepS_at usegs LF_U DF_U MgU.P.Z_drep.Z_ZCALLOC MgU.P.Z_drep.Z_ZCFREE placedU msgokU m' S (zrk t z) (rk_upd (rw_upd t)) As W.
Proof.
  intros m m' S ni ai no ao p1 p2 z t As W lo hi ZH SA MU WM LOS LOA LOW P16 P40 P88 P96 PA PM P96b P120 P160 P7160.
  unfold srepS_at, zsprivS, isk_wrS, ISLayout.isl_scalars, IS_SIZE_S in SA.
  destruct SA as (((msgp & jdt & jrs & MO & ZC) & ZR) & HH & HW & HM & SC & CL & CW & CC & CWn & RG & (WS & WW & WP)
                  & AP & IV).
  change ISLayout.isl_SIZE with 7176 in WS. pose proof WS as (WS0 & WS1 & _).
  pose proof IV as (I8 & IPl & IHi & PPl & P8 & PHi & IW0 & IW & _).
  unfold placedU in IPl, PPl. unfold IS_SIZE_S, ISLayout.isl_SIZE in IHi.
  pose proof AP as (AP1 & AP2). unfold IS_SIZE_S, ISLayout.isl_SIZE in AP1, AP2.
  rewrite HW in P96.
  (* the public cells and the private part, piece by piece *)
  unfold zs_head in ZH.
  destruct (rwc_uncons _ _ _ _ _ (S + 8) ZH ltac:(cbn; lia)) as (Zni & ZH8).
  destruct (rwc_uncons _ _ _ _ _ (S + 12) ZH8 ltac:(cbn; lia)) as (Zai & ZH12).
  destruct (rwc_uncons _ _ _ _ _ (S + 16) ZH12 ltac:(cbn; lia)) as (Zp1 & ZH16).
  destruct (rwc_uncons _ _ _ _ _ (S + 24) ZH16 ltac:(cbn; lia)) as (_ & ZH24).
  destruct (rwc_uncons _ _ _ _ _ (S + 32) ZH24 ltac:(cbn; lia)) as (Zno & ZH32).
  destruct (rwc_uncons _ _ _ _ _ (S + 36) ZH32 ltac:(cbn; lia)) as (Zao & ZH36).
  destruct (rwc_uncons _ _ _ _ _ (S + 40) ZH36 ltac:(cbn; lia)) as (Zp2 & _).
  destruct (rwc_uncons _ _ _ _ _ (S + 56) ZC ltac:(cbn; lia)) as (_ & ZC56).
  destruct (rwc_uncons _ _ _ _ _ (S + 64) ZC56 ltac:(cbn; lia)) as (_ & ZC64).
  destruct (rwc_uncons _ _ _ _ _ (S + 72) ZC64 ltac:(cbn; lia)) as (_ & ZC72).
  destruct (rwc_uncons _ _ _ _ _ (S + 80) ZC72 ltac:(cbn; lia)) as (_ & ZC80).
  destruct (rwc_uncons _ _ _ _ _ (S + 88) ZC80 ltac:(cbn; lia)) as (Cop & ZC88).
  destruct (rwc_uncons _ _ _ _ _ (S + 96) ZC88 ltac:(cbn; lia)) as (Cjdt & ZC96).
  destruct (rwc_uncons _ _ _ _ _ (S + 104) ZC96 ltac:(cbn; lia)) as (_ & Cjrs).
  destruct (cb8_split _ _ _ _ Cjdt) as (_ & Cpad).
  destruct (rwc_uncons _ _ _ _ _ (S + 48) P40 ltac:(cbn; lia)) as (P40a & P48).
  destruct (rwc_uncons _ _ _ _ _ (S + 56) P48 ltac:(cbn; lia)) as (Pm & P56).
  destruct (rwc_uncons _ _ _ _ _ (S + 64) P56 ltac:(cbn; lia)) as (Pst & P64).
  destruct (rwc_uncons _ _ _ _ _ (S + 72) P64 ltac:(cbn; lia)) as (Pza & Pzf).
  assert (TR : forall A cs, rw_cells usegs m A cs ->
                 disjoint_from ((lo, hi) :: gir_W S As) A (Z.of_nat (cells_size cs)) -> rw_cells usegs m' A cs)
    by (intros A0 cs H D; eapply rw_cells_transport; [exact H| exact MU| exact WM| exact D]).
  assert (EZ : zrk t z = zs_set_adler 0 (zs_set_msg MSG_NULL (zs_set_total_in 0 (zs_set_total_out 0 z))))
    by (unfold zrk; rewrite HW; reflexivity).
  split.
  { exists p1, p2. unfold zs_head.
    apply (rwc_cons usegs m' S _ _ (S + 8)); [exact (TR _ _ Zni ltac:(disj_go))| | cbn; lia].
    apply (rwc_cons usegs m' (S + 8) _ _ (S + 12)); [exact (TR _ _ Zai ltac:(disj_go))| | cbn; lia].
    apply (rwc_cons usegs m' (S + 12) _ _ (S + 16)); [exact (TR _ _ Zp1 ltac:(disj_go))| | cbn; lia].
    apply (rwc_cons usegs m' (S + 16) _ _ (S + 24)); [exact P16| | cbn; lia].
    apply (rwc_cons usegs m' (S + 24) _ _ (S + 32)); [exact (TR _ _ Zno ltac:(disj_go))| | cbn; lia].
    apply (rwc_cons usegs m' (S + 32) _ _ (S + 36)); [exact (TR _ _ Zao ltac:(disj_go))| | cbn; lia].
    apply (rwc_cons usegs m' (S + 36) _ _ (S + 40)); [exact (TR _ _ Zp2 ltac:(disj_go))| exact P40a| cbn; lia]. }
  unfold srepS_at, zsprivS, isk_wrS, ISLayout.isl_scalars.
  rewrite EZ. cbn [zs_msg zs_data_type zs_adler zs_set_adler zs_set_msg zs_set_total_in zs_set_total_out].
  split.
  { split; [| unfold zrngS; cbn [zs_adler zs_total_in zs_total_out zs_set_adler zs_set_msg zs_set_total_in
                                     zs_set_total_out]; lia].
    (* 1.4: data_type (88) cleared, its pad (92) kept *)
    exists 0, (le4 (wz 0) ++ skipn 4 jdt), jrs. split; [left; split; reflexivity|].
    apply (rwc_cons usegs m' (S + 48) _ _ (S + 56)); [exact Pm| | cbn; lia].
    apply (rwc_cons usegs m' (S + 56) _ _ (S + 64)); [exact Pst| | cbn; lia].
    apply (rwc_cons usegs m' (S + 64) _ _ (S + 72)); [exact Pza| | cbn; lia].
    apply (rwc_cons usegs m' (S + 72) _ _ (S + 80)); [exact Pzf| | cbn; lia].
    apply (rwc_cons usegs m' (S + 80) _ _ (S + 88)); [exact (TR _ _ Cop ltac:(disj_go))| | cbn; lia].
    apply (rwc_cons usegs m' (S + 88) _ _ (S + 96));
      [exact (cb8_join _ _ _ _ _ P88 (TR _ _ Cpad ltac:(disj_go)))| | cbn; lia].
    apply (rwc_cons usegs m' (S + 96) _ _ (S + 104)); [exact P96| exact (TR _ _ Cjrs ltac:(disj_go))| cbn; lia]. }
  destruct (state_facts_reset t HW) as (HH' & HW' & HM').
  split; [exact HH'|]. split; [exact HW'|]. split; [exact HM'|].
  (* the scalars, over ISLayout's 1.4 fields *)
  split.
  { unfold gir_head_post in PA. unfold gir_mid_post in PM.
    destruct (rwc_uncons _ _ _ _ _ (As + 8) PA ltac:(cbn; lia)) as (_ & PA8).
    destruct (rwc_uncons _ _ _ _ _ (As + 16) PA8 ltac:(cbn; lia)) as (Q8 & PA16).
    destruct (rwc_uncons _ _ _ _ _ (As + 20) PA16 ltac:(cbn; lia)) as (Q16 & PA20).
    destruct (rwc_uncons _ _ _ _ _ (As + 24) PA20 ltac:(cbn; lia)) as (Q20 & PA24).
    destruct (rwc_uncons _ _ _ _ _ (As + 32) PA24 ltac:(cbn; lia)) as (Q24 & Q32).
    destruct (rwc_uncons _ _ _ _ _ (As + 12) (rwc_split8 _ _ _ _ Q8) ltac:(cbn; lia)) as (Q8a & Q12).
    destruct (rwc_uncons _ _ _ _ _ (As + 28) (rwc_split8 _ _ _ _ Q24) ltac:(cbn; lia)) as (Q24a & Q28).
    destruct (rwc_uncons _ _ _ _ _ (As + 56) PM ltac:(cbn; lia)) as (Q48 & PM56).
    destruct (rwc_uncons _ _ _ _ _ (As + 64) PM56 ltac:(cbn; lia)) as (Q56 & PM64).
    destruct (rwc_uncons _ _ _ _ _ (As + 68) PM64 ltac:(cbn; lia)) as (_ & PM68).
    destruct (rwc_uncons _ _ _ _ _ (As + 72) PM68 ltac:(cbn; lia)) as (_ & PM72).
    destruct (rwc_uncons _ _ _ _ _ (As + 80) PM72 ltac:(cbn; lia)) as (Q72 & Q80).
    destruct (rwc_uncons _ _ _ _ _ (As + 76) (rwc_split8 _ _ _ _ Q72) ltac:(cbn; lia)) as (Q72a & Q76).
    destruct (rwc_uncons _ _ _ _ _ (As + 104) P96b ltac:(cbn; lia)) as (Q96 & Q104).
    destruct (rwc_uncons _ _ _ _ _ (As + 128) P120 ltac:(cbn; lia)) as (Q120 & Q128).
    destruct (rwc_uncons _ _ _ _ _ (As + 7164) (rwc_split8 _ _ _ _ P7160) ltac:(cbn; lia)) as (Q7160 & Q7164).
    pose proof (ICellB.cell_C4w usegs _ _ _ Q8a) as C8.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ 0 (ICellB.cell_C4w usegs _ _ _ Q12) eq_refl) as C12.
    assert (C16 : MemRel.cell usegs m' (As + 16) 4 (is_wrap t)) by (rewrite HW; exact (ICellB.cell_C4w usegs _ _ _ Q16)).
    pose proof (ICellB.cell_C4w usegs _ _ _ Q20) as C20.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ 0 (ICellB.cell_C4w usegs _ _ _ Q24a)
                  (le4_eq_mod 18446744069414584320 0 eq_refl)) as C24.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ (-1) (ICellB.cell_C4w usegs _ _ _ Q28)
                  (le4_eq_mod (18446744069414584320 / 2^32) (-1) eq_refl)) as C28.
    pose proof (ICellB.cell_C4w usegs _ _ _ Q32) as C32.
    pose proof (ICellB.cell_C8w usegs _ _ _ Q48) as C48.
    pose proof (ICellB.cell_C8w usegs _ _ _ Q56) as C56.
    pose proof (ICellB.cell_C4w usegs _ _ _ Q72a) as C72.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ 0 (ICellB.cell_C4w usegs _ _ _ Q76) eq_refl) as C76.
    pose proof (ICellB.cell_C4w usegs _ _ _ Q80) as C80.
    pose proof (ICellB.cell_C8w usegs _ _ _ Q96) as C96.
    pose proof (ICellB.cell_C4w usegs _ _ _ Q104) as C104.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ (As + 1384 + 4 * 0) (ICellB.cell_C8w usegs _ _ _ Q120)
                  ltac:(f_equal; lia)) as C120.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ (As + 1384 + 4 * 0) (ICellB.cell_C8w usegs _ _ _ Q128)
                  ltac:(f_equal; lia)) as C128.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ (As + 1384 + 4 * 0) (ICellB.cell_C8w usegs _ _ _ P160)
                  ltac:(f_equal; lia)) as C160.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ 1 (ICellB.cell_C4w usegs _ _ _ Q7160)
                  (le4_eq_mod 18446744069414584321 1 eq_refl)) as C7160.
    pose proof (ICellB.cell_bytes_eq usegs _ _ _ _ (-1) (ICellB.cell_C4w usegs _ _ _ Q7164)
                  (le4_eq_mod (18446744069414584321 / 2^32) (-1) eq_refl)) as C7164.
    apply (fields_fupdW usegs m m' (gir_W S As) As _ _ _ 7176 SC ISLayout.isl_layout_within);
      [| | exact WS0| exact WS1].
    - intros x Hx Ho. apply MU. rewrite wa_unsigned by lia. split; [lia| exact Ho].
    - unfold ISLayout.isl_layout, ISLayout.isl_vals, gir_W. cbn [fupdW].
      fupdW_go ltac:(first [exact C8| exact C12| exact C16| exact C20| exact C24| exact C28| exact C32| exact C48
                            | exact C56| exact C72| exact C76| exact C80| exact C96| exact C104| exact C120
                            | exact C128| exact C160| exact C7160| exact C7164]). }
  (* the arrays and the window, untouched: off gir_W and below the frame *)
  assert (AGA : forall A n, disjoint_from ((lo, hi) :: gir_W S As) A n -> GzCall.agree_on m m' A n)
    by (intros A0 n D; exact (agree_of_munch _ m m' A0 n MU D)).
  split; [exact (cells_agree_on usegs m m' (As + 168) 640 (As + 168) 2 2%nat 320 _ (AGA (As + 168) 640 ltac:(disj_go))
                                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CL)|].
  split; [exact (cells_agree_on usegs m m' (As + 808) 576 (As + 808) 2 2%nat 288 _ (AGA (As + 808) 576 ltac:(disj_go))
                                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CW)|].
  split; [exact (cells_agree_on usegs m m' (As + 1384) 5776 (As + 1384) 4 4%nat 1444 _
                                (AGA (As + 1384) 5776 ltac:(disj_go))
                                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) CC)|].
  split.
  { intros NZ. destruct (IW NZ) as (WB & WL & WPl & WHi). destruct (AP2 NZ) as (D1 & D2).
    pose proof (LOW NZ) as WLO.
    assert (LW : 0 <= arr_len (is_window t)) by (rewrite WL; apply Z.pow_nonneg; lia).
    pose proof (WW NZ) as (W0 & W1 & _).
    exact (cells_agree_on usegs m m' W (arr_len (is_window t)) W 1 1%nat (arr_len (is_window t)) _
                          (AGA W (arr_len (is_window t)) ltac:(disj_go)) W0 LW
                          ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (CWn NZ)). }
  split; [exact (isk_rangesS_reset t RG)|].
  split.
  { split; [| split].
    - exact (wr_at_transport usegs m m' _ _ WS WM).
    - intros NZ. exact (wr_at_transport usegs m m' _ _ (WW NZ) WM).
    - exact (wr_at_transport usegs m m' _ _ WP WM). }
  split; [exact AP| exact (isk_invS_reset placedU t As W S IV)].
Qed.

Lemma check_of_ui : forall s, InflateInvCall.UI s -> inflateStateCheck s = false.
Proof.
  intros s ((SR & _) & _). destruct SR as (M & _). unfold inflateStateCheck. apply Bool.orb_false_iff.
  split; apply Z.ltb_ge; lia.
Qed.

End Plain.

(** ** the call contract *)
Section ResetCall.
Context {St ptr DS IS Cl : Type}.
Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable reset_stack : Z.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_own : law_own_write usegs addr env frame.
(** 1.4: inflateReset's frame (GzI/GiResetWC's laws) *)
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_lo : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_sp : law_sp_bound env.
Hypothesis STK_RESET : 32 <= reset_stack.

(** R0's [ireset_spec] at raw arguments: the stream [S] with public cells [zs_head], the model stream [z] and state
    [s], the block [As], the window [W]; the reset is [Inflate.inflateReset] at any variant with the aux fields
    ([zrk] / [rk_upd (rw_upd s)], GzI/IResetM.r_model). At 1.4 the state's wbits is reqbits (15), and the window, once
    allocated, is owned. *)
Lemma ireset_rawP : forall {A : Type} (x : A) (O : list (ptr * Z)) (S ni ai no ao : Z) (z : zstrm) (s : inflate_state)
    (As W : Z) (p1 p2 : list byte) (Kx : list (Z * Z)),
  disj_all [(S, S + ZSTREAM_SIZE); (As, As + IS_SIZE_S)] Kx ->
  owned_in addr O [(S, S + ZSTREAM_SIZE); (As, As + IS_SIZE_S)] -> 0 < S ->
  S mod 8 = 0 -> As mod 8 = 0 -> (* MU: UBSan's two alignment traps *)
  is_wbits s = 15 -> (W <> 0 -> owned_in addr O [(W, W + arr_len (is_window s))]) ->
  call_contract usegs env frame GI_INFLATERESET reset_stack O (gret gops x) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m S (zs_head ni ai (zs_total_in z) no ao (zs_total_out z) p1 p2) /\ zriSU m S z s As W
       /\ a0 = wz S /\ kx_off addr O sp Kx)
    (fun r _ m' a0' =>
       r = x /\ a0' = gzw Z_OK
       /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai (zs_total_in (zrk s z)) no ao (zs_total_out (zrk s z)) p1' p2'))
       /\ zriSU m' S (zrk s z) (rk_upd (rw_upd s)) As W).
Proof.
  unfold call_contract.
  intros A x O S ni ai no ao z s As W p1 p2 Kx DJ0 OWN0 SP0 S8 A8 WB OWW.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c st lo
         ENV (ZH & ZR & -> & KO) LOSP SP16 FRM.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI. pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB.
  unfold zriSU, srepS in ZR. destruct ZR as (SM & t & SQ & SA).
  pose proof SA as (_ & HH & HW & HM & _ & _ & _ & _ & _ & RG & _ & AP & IV).
  pose proof IV as (_ & IPl & IHi & PPl & _ & PHi & _).
  unfold placedU in IPl, PPl. unfold IS_SIZE_S, ISLayout.isl_SIZE in IHi.
  pose proof AP as (AP1 & _). unfold IS_SIZE_S, ISLayout.isl_SIZE in AP1.
  pose proof RG as (MR & _). unfold HEAD, SYNC in MR.
  unfold ZSTREAM_SIZE, IS_SIZE_S, ISLayout.isl_SIZE in DJ0, OWN0.
  assert (P4763 : 2 ^ 47 < 2 ^ 63) by (vm_compute; reflexivity).
  (* the twin's wbits and window length are the model state's *)
  pose proof SQ as (EC & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EWL & _).
  assert (WBt : is_wbits t = 15) by (unfold InflateIeq.icoreq in EC; injection EC; intros; congruence).
  (* the stream, the block and the window are owned, so they lie below the free stack the frame writes *)
  assert (OWS : owned_in addr O [(S, S + 112)]).
  { unfold owned_in in *. inversion OWN0 as [|? ? HS _]; subst. apply Forall_cons; [exact HS| apply Forall_nil]. }
  assert (OWA : owned_in addr O [(As, As + 7176)]).
  { unfold owned_in in *. inversion OWN0 as [|? ? _ OWN1]; subst. inversion OWN1 as [|? ? HA _]; subst.
    apply Forall_cons; [exact HA| apply Forall_nil]. }
  destruct (IBridgeMU.ib_owned_bounds addr env L_heap L_img _ _ _ _ _ _ _ _ _ ENV OWS) as [_ SLO].
  destruct (IBridgeMU.ib_owned_bounds addr env L_heap L_img _ _ _ _ _ _ _ _ _ ENV OWA) as [_ ALO].
  assert (WLO : W <> 0 -> W + arr_len (is_window t) <= lo).
  { intros NZ. rewrite EWL. exact (proj2 (IBridgeMU.ib_owned_bounds addr env L_heap L_img _ _ _ _ _ _ _ _ _ ENV (OWW NZ))). }
  destruct (reset_readout m S ni ai no ao p1 p2 z t As W ZH SA WBt)
    as (msgp & vdt & ZT & ZQ & ZD & ZA & GA & GM & G96 & G120 & G160 & GT).
  assert (OWN : owned_in addr O (gir_W S As)).
  { unfold owned_in in *.
    inversion OWN0 as [|? ? (lo1 & hi1 & In1 & L1 & H1) OWN1]; subst.
    inversion OWN1 as [|? ? (lo2 & hi2 & In2 & L2 & H2) _]; subst. cbn [fst snd] in L1, H1, L2, H2. unfold gir_W.
    repeat (apply Forall_cons; [first [exists lo1, hi1; split; [exact In1| cbn [fst snd]; lia]
                                      | exists lo2, hi2; split; [exact In2| cbn [fst snd]; lia]]|]).
    apply Forall_nil. }
  assert (DJ : disj_all (gir_W S As) Kx).
  { unfold disj_all in *. eapply Forall_impl; [| exact DJ0]. intros [a b] D. cbn [fst snd disjoint_from] in D |- *.
    unfold gir_W. cbn [disjoint_from]. destruct D as (D1 & D2 & _).
    repeat match goal with |- _ /\ _ => split | |- True => exact I end; lia. }
  rewrite gret_mret. apply implM_ret.
  eapply evt_mono; [exact (gir_reset S As (is_mode t) (is_wrap t) 6 15 MgU.P.Z_drep.Z_ZCALLOC MgU.P.Z_drep.Z_ZCFREE lo
                             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                             ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                             t3 t4 t5 t6 F fc m STK ltac:(lia) LOI ZT ZQ ZD ZA GA GM G96 G120 G160 GT SP0 SLO
                             ltac:(lia) ltac:(lia) ALO AP1 ltac:(unfold MgU.P.Z_drep.Z_ZCALLOC; lia)
                             ltac:(unfold MgU.P.Z_drep.Z_ZCFREE; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) S8 A8 MI)|]. (* MU: S8 A8 *)
  intros ms' (y0 & y1 & y2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & y3 & y4 & y5 & y6 & m' & -> & MU & WM & MI' & STK'
              & P16 & P40 & P88 & _ & P96 & PA & PM & P96b & P120 & P160 & P7160).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU]. intros q [H1 Hq]. pose proof (IBridgeMU.ib_outside_owned addr O _ q OWN Hq) as HO.
    unfold gir_W in HO. cbn [outside] in HO |- *. tauto. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUo WM MI') as [ENV' FR'].
  assert (DJs : disj_all [(lo, bv_unsigned sp)] Kx) by exact (IBridgeMU.ib_kx_stack addr env L_sep _ _ _ _ _ _ _ Kx ENV KO).
  unfold gz_post. exists y0, y1, y2, (wz 0), c1, c2, c3, c4, c5, c6, c7, y3, y4, y5, y6, F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|]. split; [exact ENV'|]. split; [exact FR'|].
  split; [exact (GzCall.disj_all_keeps usegs _ Kx m m' MU WM (IBridgeMU.ib_disj_cons _ _ _ DJs DJ))|].
  cbv beta.
  assert (P96' : rw_cells usegs m' (S + 96) [C8 (wz (Z.land (is_wrap t) 1))]) by (rewrite HW; apply P96; discriminate).
  destruct (reset_writeback m m' S ni ai no ao p1 p2 z t As W lo (bv_unsigned sp) ZH SA MU WM SLO ALO WLO
              P16 P40 P88 P96' PA PM P96b P120 P160 P7160) as ((p1' & p2' & ZH') & SA').
  assert (EW : is_wrap s = is_wrap t) by (unfold InflateIeq.icoreq in EC; injection EC; intros; congruence).
  assert (Ez : zrk s z = zrk t z) by (unfold zrk; rewrite EW; reflexivity).
  split; [reflexivity|]. split; [reflexivity|].
  rewrite Ez. split.
  { exists p1', p2'. replace (zs_total_in (zrk t z)) with 0 by (unfold zrk; rewrite HW; reflexivity).
    replace (zs_total_out (zrk t z)) with 0 by (unfold zrk; rewrite HW; reflexivity). exact ZH'. }
  pose proof (check_of_smodS s SM) as CK.
  unfold zriSU, srepS. split; [exact (smodS_reset ivar_ref s z eq_refl CK SM)|].
  exists (rk_upd (rw_upd t)). split; [exact (seq_reset s t SQ)| exact SA'].
Qed.

End ResetCall.
