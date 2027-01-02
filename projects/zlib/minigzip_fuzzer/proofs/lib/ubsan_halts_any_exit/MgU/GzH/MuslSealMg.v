(** * GzH.MuslSealMg —    's tmp-path seal in minigzip_fuzzer's image (   's 0003 candidate, sha256 23009b59..;
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
           , minigzip S1, 2026-11-03).

    minigzip links [-Wl,--wrap=open,--wrap=unlink,--wrap=remove] with materials/src/wrap_tmppath.c: every open()
    (gz_open's included) goes to [__wrap_open], which calls [seal_path] ("     <one component>" becomes the bare
    component) and then musl's open.  This file holds the musl pieces seal_path calls, then seal_path and
    __wrap_open:
    - [strncmp_spec]: musl's strncmp (0x2e0b8, a byte loop, no frame) on two NUL-terminated strings;
    - [strchrnul_spec] (0x2df10: byte head to alignment, word loop with the has-zero and has-c tests, byte
      tail) and [strchr_spec] (0x2ded4) for 1 <= c < 256; both read aligned words past the NUL ([PAD]);
    - [seal_spec]: seal_path (0x2509c) returns [p + seal_off p], the start of [seal p];
    - [wrap_open_spec]: __wrap_open (0x25110) is [MgU.GzH.MuslSys.open_spec]'s tree on [seal path].
    Data reads at this image's addresses: "     " at 0x1321e ([tmp_bytes], checked against the image), and
    strchrnul's two word constants at 0x10988 / 0x10998 (read by the walk's own steps). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ITree.Exc.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition strncmp_entry := (symaddr (Symbols.Ubsan.s___lock + 0x190)%Z)%Z.

(** musl's strncmp(l, r, n) on byte lists, as its loop reads them:
    [if (!n--) return 0; for (; *l && *r && n && *l == *r; l++, r++, n--); return *l - *r;]
    [n] counts the characters still allowed at the current one (the C [n] before its decrement). *)
Fixpoint ncmp (l r : list byte) (n : nat) {struct n} : Z :=
  match n, l, r with
  | O, _, _ => 0
  | S n', c :: l', d :: r' =>
      if (bv_unsigned c =? 0)%Z || (bv_unsigned d =? 0)%Z || negb (bv_unsigned c =? bv_unsigned d)%Z || (n' =? 0)%nat
      then (bv_unsigned c - bv_unsigned d)%Z
      else ncmp l' r' n'
  | S _, _, _ => 0
  end.

(* release build (mgz-w r5): strncmp is not in the release image (only seal_path called it); its walk is removed. *)

(* ------------------------------------------------------------------------- *)
(* __strchrnul (0x2df10) and strchr (0x2ded4)                                *)
(* ------------------------------------------------------------------------- *)

Definition strchrnul_entry := (symaddr Symbols.Ubsan.s___strchrnul)%Z.
Definition strchr_entry := (symaddr Symbols.Ubsan.s_strchr)%Z.

(** the index of the first byte [c] in [s], or [length s] *)
Fixpoint findc (s : list byte) (c : Z) : nat :=
  match s with [] => O | b :: s' => if (bv_unsigned b =? c)%Z then O else S (findc s' c) end.

Lemma findc_le : forall s c, (findc s c <= length s)%nat.
Proof. induction s as [|b s IH]; intros c; cbn; [lia|]. destruct (bv_unsigned b =? c)%Z; [lia|]. specialize (IH c). lia. Qed.

Lemma findc_before : forall s c i b, (i < findc s c)%nat -> nth_error s i = Some b -> bv_unsigned b <> c.
Proof.
  induction s as [|b0 s IH]; intros c i b Hi Hn; cbn in Hi; [lia|].
  destruct (bv_unsigned b0 =? c)%Z eqn:E; [lia|]. destruct i as [|i]; cbn in Hn.
  - injection Hn as <-. apply Z.eqb_neq. exact E.
  - apply (IH c i b); [lia | exact Hn].
Qed.

Lemma findc_at : forall s c, (findc s c < length s)%nat -> exists b, nth_error s (findc s c) = Some b /\ bv_unsigned b = c.
Proof.
  induction s as [|b0 s IH]; intros c H; cbn in *; [lia|].
  destruct (bv_unsigned b0 =? c)%Z eqn:E.
  - exists b0. split; [reflexivity | apply Z.eqb_eq; exact E].
  - apply IH. lia.
Qed.

(** xor of a little-endian word with [c] in every byte is the bytewise xor *)
Lemma lxor_lt256 : forall a b, (0 <= a < 256)%Z -> (0 <= b < 256)%Z -> (0 <= Z.lxor a b < 256)%Z.
Proof.
  intros a b Ha Hb. assert (E : Z.lxor a b = (Z.lxor a b) mod 2 ^ 8).
  { apply Z.bits_inj'. intros i Hi. destruct (Z.lt_ge_cases i 8).
    - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.lxor_spec.
      rewrite (testbit_high_false a 8 i), (testbit_high_false b 8 i) by (cbn; lia). reflexivity. }
  rewrite E. apply Z.mod_pos_bound. cbn. lia.
Qed.

Lemma lxor_split : forall x y x' y', (0 <= x < 256)%Z -> (0 <= x' < 256)%Z ->
  Z.lxor (x + 256 * y) (x' + 256 * y') = (Z.lxor x x' + 256 * Z.lxor y y')%Z.
Proof.
  intros x y x' y' Hx Hx'. pose proof (lxor_lt256 x x' Hx Hx') as Hl.
  apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, !testbit_split by lia.
  destruct (i <? 8)%Z; rewrite ?Z.lxor_spec; reflexivity.
Qed.

Lemma lxor_le_val_ones : forall bs c, bytes_ok bs -> (0 <= c < 256)%Z ->
  Z.lxor (le_val bs) (c * ones (length bs)) = le_val (map (fun b => Z.lxor b c) bs).
Proof.
  induction bs as [|b bs IH]; intros c Hok Hc; cbn [le_val ones length map].
  - rewrite Z.mul_0_r. reflexivity.
  - inversion Hok; subst.
    replace (c * (1 + 256 * ones (length bs)))%Z with (c + 256 * (c * ones (length bs)))%Z by ring.
    rewrite lxor_split by lia. rewrite IH by assumption. reflexivity.
Qed.

Lemma bytes_ok_lxor : forall bs c, bytes_ok bs -> (0 <= c < 256)%Z -> bytes_ok (map (fun b => Z.lxor b c) bs).
Proof.
  intros bs c Hok Hc. unfold bytes_ok in *. apply Forall_map. eapply Forall_impl; [|exact Hok].
  intros b Hb. apply lxor_lt256; assumption.
Qed.

Lemma In0_lxor : forall bs c, In 0%Z (map (fun b => Z.lxor b c) bs) <-> In c bs.
Proof.
  intros bs c. rewrite in_map_iff. split.
  - intros (b & Hb & Hin). apply (proj1 (Z.lxor_eq_0_iff b c)) in Hb. rewrite <- Hb. exact Hin.
  - intros Hin. exists c. split; [apply Z.lxor_nilpotent | exact Hin].
Qed.

(** the post of __strchrnul's body: at its epilogue 0x2dfe0 with the result in a0, c in a1 *)
Section ChrBody.
  Variables (ra sp1 gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (mm : word -> option byte) (str slack : list byte) (A c : Z).
  Hypothesis MI : mem_inv usegs mm.
  Hypothesis STR : bytes_at usegs mm A (str ++ Z_to_bv 8 0 :: slack).
  Hypothesis NONUL : ~ In (Z_to_bv 8 0) str.
  Hypothesis PAD : ((- (A + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z.
  Hypothesis HC : (1 <= c < 256)%Z.

  Notation full := (str ++ Z_to_bv 8 0 :: slack).
  Notation len := (Z.of_nat (length str)).
  Notation pos := (findc str c).
  Notation ST pc x10 x11 x12 x13 x14 x15 x16 x17 :=
    (MS (mkR ra sp1 gp tp t0 t1 t2 s0 s1 x10 x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom usegs)).
  Definition R28 : machine_state -> Prop :=
    fun ms' => exists x12 x13 x14 x15 x16 x17,
      ms' = ST (symaddr (Symbols.Ubsan.s_strchrnul + 0xd0)%Z) (Z_to_bv 64 (A + Z.of_nat pos)) (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17.

  Lemma cfull_length : length full = (length str + S (length slack))%nat.
  Proof. rewrite length_app. cbn. lia. Qed.

  Lemma cA_bound : (0 <= A /\ A + len + 1 + Z.of_nat (length slack) <= 2^64)%Z.
  Proof. pose proof (bytes_at_bound _ _ _ _ STR) as B. rewrite cfull_length in B. lia. Qed.

  (** before [pos]: a byte neither NUL nor [c] *)
  Lemma full_before : forall i, (i < pos)%nat ->
    exists b, nth_error full i = Some b /\ bv_unsigned b <> 0%Z /\ bv_unsigned b <> c.
  Proof.
    intros i Hi. pose proof (findc_le str c) as HL.
    destruct (nth_error str i) as [b|] eqn:E; [| apply nth_error_None in E; lia].
    exists b. split; [rewrite nth_error_app1 by lia; exact E|]. split.
    - intros Hb. apply NONUL. replace (Z_to_bv 8 0) with b; [eapply nth_error_In; eauto|]. apply bv_eq. rewrite Hb. reflexivity.
    - exact (findc_before str c i b Hi E).
  Qed.

  (** at [pos]: [c], or the NUL when [c] is absent *)
  Lemma full_at_pos : exists b, nth_error full pos = Some b /\ (bv_unsigned b = 0%Z \/ bv_unsigned b = c).
  Proof.
    pose proof (findc_le str c) as HL. destruct (Nat.eq_dec pos (length str)) as [E|NE].
    - exists (Z_to_bv 8 0). split; [|left; reflexivity].
      rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
    - destruct (findc_at str c ltac:(lia)) as (b & Hb & Hbc). exists b. split; [|right; exact Hbc].
      rewrite nth_error_app1 by lia. exact Hb.
  Qed.

  Lemma pos_le_len : (Z.of_nat pos <= len)%Z.
  Proof. pose proof (findc_le str c). lia. Qed.

  (** a byte at index [t <= pos] of the string that is NUL or [c] sits at [pos] *)
  Lemma stop_is_pos : forall t b, (t <= pos)%nat -> nth_error full t = Some b ->
    (bv_unsigned b = 0%Z \/ bv_unsigned b = c) -> t = pos.
  Proof.
    intros t b Ht Hn Hb. destruct (Nat.eq_dec t pos) as [|NE]; [assumption|].
    destruct (full_before t ltac:(lia)) as (b' & Hb' & H0 & Hc). rewrite Hn in Hb'. injection Hb' as <-. lia.
  Qed.

  (** the tail loop 0x2dfd0: a0 = A + t - 1 *)
  Lemma chr_tail : forall (k t : nat) (x12 x13 x14 x15 x16 x17 : word),
    (pos - t = k)%nat -> (t <= pos)%nat ->
    evt usegs R28 (ST (symaddr (Symbols.Ubsan.s_strchrnul + 0xc0)%Z) (Z_to_bv 64 (A + Z.of_nat t - 1)) (Z_to_bv 64 c) x12 x13 x14 x15 x16 x17).
  Proof.
    induction k as [|k IH]; intros t x12 x13 x14 x15 x16 x17 Hk Ht; pose proof cA_bound as AB; pose proof pos_le_len.
    - assert (Et : t = pos) by lia. subst t.
      destruct full_at_pos as (b & Hb & Hbz).
      pose proof (u8ro_read usegs mm A full (Z.of_nat pos) b _ STR ltac:(rewrite Nat2Z.id; exact Hb) ltac:(lia)
                    ltac:(f_equal; lia)) as RD.
      do 3 zstep. if_cases K; zify_cond K.
      + replace (A + Z.of_nat pos - 1 + 1)%Z with (A + Z.of_nat pos)%Z by lia. apply evt_done. do 6 eexists. reflexivity.
      + zstep. if_cases K2; zify_cond K2.
        * exfalso. lia.
        * replace (A + Z.of_nat pos - 1 + 1)%Z with (A + Z.of_nat pos)%Z by lia. apply evt_done. do 6 eexists. reflexivity.
    - destruct (full_before t ltac:(lia)) as (b & Hb & Hbz & Hbc).
      pose proof (u8ro_read usegs mm A full (Z.of_nat t) b _ STR ltac:(rewrite Nat2Z.id; exact Hb) ltac:(lia)
                    ltac:(f_equal; lia)) as RD.
      do 3 zstep. if_cases K; zify_cond K.
      + exfalso. lia.
      + zstep. if_cases K2; zify_cond K2.
        * replace (A + Z.of_nat t - 1 + 1)%Z with (A + Z.of_nat (S t) - 1)%Z by lia.
          apply (IH (S t)); lia.
        * exfalso. lia.
  Qed.

  (** the aligned word at index [j] *)
  Definition chk (j : Z) : list byte := firstn 8 (skipn (Z.to_nat j) full).
  Notation CMAGIC := 72340172838076672%Z.
  Notation HIGHS := 9259542123273814144%Z.

  Lemma chk_readable : forall j, (0 <= j <= len)%Z -> ((A + j) mod 8 = 0)%Z -> (Z.to_nat j + 8 <= length full)%nat.
  Proof. intros j Hj Hal. pose proof cA_bound. rewrite cfull_length. Z.div_mod_to_equations. lia. Qed.

  Lemma chk_length : forall j, (Z.to_nat j + 8 <= length full)%nat -> length (chk j) = 8%nat.
  Proof. intros j HW. unfold chk. rewrite length_firstn, length_skipn. lia. Qed.

  Lemma chk_in : forall j i b, (0 <= j)%Z -> (Z.to_nat j + 8 <= length full)%nat -> (Z.to_nat j <= i < Z.to_nat j + 8)%nat ->
    nth_error full i = Some b -> In b (chk j).
  Proof.
    intros j i b Hj HW Hi Hn. unfold chk.
    apply nth_error_In with (n := (i - Z.to_nat j)%nat).
    rewrite nth_error_firstn. replace (Nat.ltb _ _) with true by (symmetry; apply Nat.ltb_lt; lia).
    rewrite nth_error_skipn. rewrite <- Hn. f_equal. lia.
  Qed.

  Lemma chk_nz_len : forall j, (0 <= j <= len)%Z -> (Z.to_nat j + 8 <= length full)%nat ->
    ~ In 0%Z (map bv_unsigned (chk j)) -> (j + 8 <= len)%Z.
  Proof.
    intros j Hj HW N0. destruct (Z.lt_ge_cases len (j + 8)) as [Lt|]; [|assumption]. exfalso. apply N0.
    change 0%Z with (bv_unsigned (Z_to_bv 8 0)). apply in_map.
    apply (chk_in j (length str) (Z_to_bv 8 0)); [lia|exact HW|lia|].
    rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  Qed.

  Lemma chk_skip : forall j, (0 <= j)%Z -> (Z.to_nat j + 8 <= length full)%nat -> (Z.to_nat j <= pos)%nat ->
    ~ In 0%Z (map bv_unsigned (chk j)) -> ~ In c (map bv_unsigned (chk j)) -> (Z.to_nat j + 8 <= pos)%nat.
  Proof.
    intros j Hj HW Hp N0 Nc. destruct (Nat.lt_ge_cases pos (Z.to_nat j + 8)) as [Lt|]; [|assumption].
    exfalso. destruct full_at_pos as (b & Hb & [H0|Hc']).
    - apply N0. rewrite <- H0. apply in_map. apply (chk_in j pos b); [lia|exact HW|lia|exact Hb].
    - apply Nc. rewrite <- Hc'. apply in_map. apply (chk_in j pos b); [lia|exact HW|lia|exact Hb].
  Qed.

  Lemma chk_xor : forall j, (Z.to_nat j + 8 <= length full)%nat ->
    Z.lxor (le_val (map bv_unsigned (chk j))) (c * ONES64b) = le_val (map (fun b => Z.lxor b c) (map bv_unsigned (chk j))).
  Proof.
    intros j HW. pose proof (lxor_le_val_ones (map bv_unsigned (chk j)) c (bytes_ok_map _) ltac:(lia)) as XW.
    rewrite length_map, (chk_length j HW), ones_8 in XW. exact XW.
  Qed.

  (** the word loop 0x2df78: a0 = A + j aligned, a4 = the word at j (no NUL in it), a5 = c in every byte *)
  Lemma chr_words : forall (k : nat) (j : Z) (a4 a5 a6 a7 : word),
    (pos - Z.to_nat j = k)%nat -> (0 <= j)%Z -> (Z.to_nat j <= pos)%nat -> ((A + j) mod 8 = 0)%Z ->
    ~ In 0%Z (map bv_unsigned (chk j)) ->
    bv_unsigned a4 = le_val (map bv_unsigned (chk j)) -> bv_unsigned a5 = (c * ONES64b)%Z ->
    evt usegs R28 (ST (symaddr (Symbols.Ubsan.s_strchrnul + 0x68)%Z) (Z_to_bv 64 (A + j)) (Z_to_bv 64 c) (Z_to_bv 64 CMAGIC) (Z_to_bv 64 HIGHS) a4 a5 a6 a7).
  Proof.
    induction k as [k IH] using lt_wf_ind; intros j a4 a5 a6 a7 Hk Hj Hp Hal N0 H4 H5.
    pose proof cA_bound as AB. pose proof pos_le_len as PL.
    assert (HW : (Z.to_nat j + 8 <= length full)%nat) by (apply chk_readable; lia).
    pose proof (chk_nz_len j ltac:(lia) HW N0) as J8.
    pose proof (chk_length j HW) as CL.
    do 5 zstep. rewrite H4, H5, (chk_xor j HW).
    if_cases K; zify_cond K.
    - (* c (or nothing) in this word: the byte tail from j *)
      do 2 zstep.
      replace (Z_to_bv 64 (A + j + -1)) with (Z_to_bv 64 (A + Z.of_nat (Z.to_nat j) - 1)) by (f_equal; lia).
      apply (chr_tail (pos - Z.to_nat j) (Z.to_nat j)); lia.
    - apply (haszero64_clang _ (bytes_ok_lxor _ c (bytes_ok_map (chk j)) ltac:(lia))
               ltac:(rewrite !length_map; exact CL)) in K.
      rewrite In0_lxor in K.
      pose proof (chk_skip j Hj HW Hp N0 K) as J8p.
      assert (HW8 : (Z.to_nat (j + 8) + 8 <= length full)%nat).
      { apply chk_readable; [lia|]. Z.div_mod_to_equations. lia. }
      pose proof (bytes_at_read usegs mm A full (j + 8) 8 STR ltac:(lia) HW8) as RD.
      replace (A + (j + 8))%Z with (A + j + 8)%Z in RD by lia. fold (chk (j + 8)) in RD.
      pose proof (chk_length (j + 8) HW8) as CL8.
      do 7 zstep. rewrite (load8_le_val (chk (j + 8)) CL8).
      if_cases K2; zify_cond K2.
      + apply (haszero64_clang _ (bytes_ok_map (chk (j + 8))) ltac:(rewrite length_map; exact CL8)) in K2.
        replace (Z_to_bv 64 (A + j + 8)) with (Z_to_bv 64 (A + (j + 8))) by (f_equal; lia).
        apply (IH (pos - Z.to_nat (j + 8))%nat); try lia.
        all: first [ exact K2 | exact H5 | (rewrite load8_le_val by exact CL8; reflexivity)
                   | (Z.div_mod_to_equations; lia) ].
      + do 2 zstep.
        replace (Z_to_bv 64 (A + j + 7)) with (Z_to_bv 64 (A + Z.of_nat (Z.to_nat j + 8) - 1)) by (f_equal; lia).
        apply (chr_tail (pos - (Z.to_nat j + 8)) (Z.to_nat j + 8)); lia.
  Qed.

  (** the word entry 0x2df4c: a0 = A + j aligned *)
  Lemma chr_wentry : forall (j : Z) (a2 a3 a4 a5 a6 a7 : word),
    (0 <= j)%Z -> (Z.to_nat j <= pos)%nat -> ((A + j) mod 8 = 0)%Z ->
    evt usegs R28 (ST (symaddr (Symbols.Ubsan.s_strchrnul + 0x3c)%Z) (Z_to_bv 64 (A + j)) (Z_to_bv 64 c) a2 a3 a4 a5 a6 a7).
  Proof.
    intros j a2 a3 a4 a5 a6 a7 Hj Hp Hal.
    pose proof cA_bound as AB. pose proof pos_le_len as PL.
    assert (HW : (Z.to_nat j + 8 <= length full)%nat) by (apply chk_readable; lia).
    pose proof (bytes_at_read usegs mm A full j 8 STR Hj HW) as RD. fold (chk j) in RD.
    pose proof (chk_length j HW) as CL.
    do 9 zstep. rewrite (load8_le_val (chk j) CL).
    if_cases K; zify_cond K.
    - do 2 zstep.
      replace (Z_to_bv 64 (A + j + -1)) with (Z_to_bv 64 (A + Z.of_nat (Z.to_nat j) - 1)) by (f_equal; lia).
      apply (chr_tail (pos - Z.to_nat j) (Z.to_nat j)); lia.
    - apply (haszero64_clang _ (bytes_ok_map (chk j)) ltac:(rewrite length_map; exact CL)) in K.
      do 2 zstep.
      apply (chr_words (pos - Z.to_nat j) j); try lia.
      all: first [ exact K | (rewrite load8_le_val by exact CL; reflexivity)
                 | (rewrite Z_to_bv_unsigned, bv_wrap_small; unfold ONES64b;
                    [lia | change (bv_modulus 64) with (2^64)%Z; lia]) ].
  Qed.

  (** the byte head 0x2df30: a0 = A + i, a2 = A + i + 1 *)
  Lemma chr_head : forall (k i : nat) (a3 a4 a5 a6 a7 : word),
    (pos - i = k)%nat -> (i <= pos)%nat ->
    evt usegs R28 (ST (symaddr (Symbols.Ubsan.s_strchrnul + 0x20)%Z) (Z_to_bv 64 (A + Z.of_nat i)) (Z_to_bv 64 c) (Z_to_bv 64 (A + Z.of_nat i + 1))
                     a3 a4 a5 a6 a7).
  Proof.
    induction k as [|k IH]; intros i a3 a4 a5 a6 a7 Hk Hi; pose proof cA_bound as AB; pose proof pos_le_len as PL.
    - assert (Ei : i = pos) by lia. rewrite Ei. clear Ei Hk Hi.
      destruct full_at_pos as (b & Hb & Hbz).
      pose proof (u8ro_read usegs mm A full (Z.of_nat pos) b _ STR ltac:(rewrite Nat2Z.id; exact Hb) ltac:(lia)
                    ltac:(f_equal; lia)) as RD.
      do 2 zstep. if_cases K; zify_cond K.
      + apply evt_done. do 6 eexists. reflexivity.
      + zstep. if_cases K2; zify_cond K2.
        * apply evt_done. do 6 eexists. reflexivity.
        * exfalso. lia.
    - destruct (full_before i ltac:(lia)) as (b & Hb & Hbz & Hbc).
      pose proof (u8ro_read usegs mm A full (Z.of_nat i) b _ STR ltac:(rewrite Nat2Z.id; exact Hb) ltac:(lia)
                    ltac:(f_equal; lia)) as RD.
      do 2 zstep. if_cases K; zify_cond K; [exfalso; lia|].
      zstep. if_cases K2; zify_cond K2; [exfalso; lia|].
      do 4 zstep. if_cases K3; zify_cond K3.
      + replace (Z_to_bv 64 (A + Z.of_nat i + 2)) with (Z_to_bv 64 (A + Z.of_nat (S i) + 1)) by (f_equal; lia).
        replace (Z_to_bv 64 (A + Z.of_nat i + 1)) with (Z_to_bv 64 (A + Z.of_nat (S i))) by (f_equal; lia).
        apply (IH (S i)); lia.
      + replace (Z_to_bv 64 (A + Z.of_nat i + 1)) with (Z_to_bv 64 (A + Z.of_nat (S i))) by (f_equal; lia).
        apply (chr_wentry (Z.of_nat (S i))); [lia | rewrite Nat2Z.id; lia |].
        revert K3. zb_masks. intros K3. Z.div_mod_to_equations. lia.
  Qed.

  (** the body entry 0x2df24 (past the prologue and the [c = 0] test) *)
  Lemma chr_entry : forall (a2 a3 a4 a5 a6 a7 : word),
    evt usegs R28 (ST (symaddr (Symbols.Ubsan.s_strchrnul + 0x14)%Z) (Z_to_bv 64 A) (Z_to_bv 64 c) a2 a3 a4 a5 a6 a7).
  Proof.
    intros a2 a3 a4 a5 a6 a7. pose proof cA_bound as AB. pose proof pos_le_len as PL.
    do 2 zstep. if_cases K; zify_cond K.
    - replace (Z_to_bv 64 A) with (Z_to_bv 64 (A + 0)) by (f_equal; lia).
      apply chr_wentry; [lia | lia |]. revert K. zb_masks. intros K. rewrite Z.add_0_r. Z.div_mod_to_equations. lia.
    - zstep.
      replace (Z_to_bv 64 (A + 1)) with (Z_to_bv 64 (A + Z.of_nat 0 + 1)) by (f_equal; lia).
      replace (Z_to_bv 64 A) with (Z_to_bv 64 (A + Z.of_nat 0)) by (f_equal; lia).
      apply (chr_head pos 0%nat); lia.
  Qed.
End ChrBody.

Definition strchrnul_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo r : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp).

(** __strchrnul(s, c) for 1 <= c < 256: [s + findc str c], the first [c] or the NUL.  [PAD]: the aligned word
    holding the NUL is readable (the word loop's overread); [SEP]: the string is clear of the 16-byte frame. *)
Lemma strchrnul_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str slack : list byte) (A c lo : Z),
  stk usegs m lo (bv_unsigned sp) ->
  bytes_at usegs m A (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (A + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  bv_unsigned a1 = c -> (1 <= c < 256)%Z ->
  (lo <= bv_unsigned sp - 16)%Z ->
  (A + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= bv_unsigned sp - 16 \/ bv_unsigned sp <= A)%Z ->
  mem_inv usegs m ->
  evt usegs (strchrnul_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (A + Z.of_nat (findc str c)) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 strchrnul_entry) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros ST STR NONUL PAD Ha1 HC LO SEP MI.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  unfold strchrnul_entry.
  carve_frame 16%nat ST.
  assert (EC : Z.land (bv_unsigned a1) 255 = c).
  { rewrite Ha1. change 255%Z with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  do 4 zstep. rewrite EC.
  zstep. if_cases K; zify_cond K.
  { exfalso. lia. }
  eapply evt_cut.
  { eapply chr_entry with (A := A) (c := c) (str := str) (slack := slack); try eassumption; lia. }
  intros ms' (x12 & x13 & x14 & x15 & x16 & x17 & ->).
  do 3 zstep. release_frame FR ST (bv_unsigned sp). zstep. finish.
Qed.

(** strchr's result: the first [c] in [str], or NULL *)
Definition strchr_res (A : Z) (str : list byte) (c : Z) : Z :=
  if (findc str c <? length str)%nat then (A + Z.of_nat (findc str c))%Z else 0%Z.

Definition strchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo r : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp).

(** strchr(s, c) for 1 <= c < 256 (0x2ded4): __strchrnul, then NULL unless the byte found is [c]. *)
Lemma strchr_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str slack : list byte) (A c lo : Z),
  stk usegs m lo (bv_unsigned sp) ->
  bytes_at usegs m A (str ++ Z_to_bv 8 0 :: slack) ->
  ~ In (Z_to_bv 8 0) str ->
  ((- (A + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack))%Z ->
  bv_unsigned a1 = c -> (1 <= c < 256)%Z ->
  (lo <= bv_unsigned sp - 32)%Z ->
  (A + Z.of_nat (length str) + 1 + Z.of_nat (length slack) <= bv_unsigned sp - 32 \/ bv_unsigned sp <= A)%Z ->
  mem_inv usegs m ->
  evt usegs (strchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo (strchr_res A str c) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 strchr_entry) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros ST STR NONUL PAD Ha1 HC LO SEP MI.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (bytes_at_bound _ _ _ _ STR) as AB. rewrite length_app in AB. cbn [length] in AB.
  unfold strchr_entry. carve_frame 16%nat ST.
  do 5 zstep.
  call_sp strchrnul_spec; [ exact ST | eassumption | exact NONUL | exact PAD | exact Ha1 | exact HC | lia | lia
                          | assumption | ].
  try clear ST. rename POST into ST.
  assert (EC : Z.land (bv_unsigned a1) 255 = c).
  { rewrite Ha1. change 255%Z with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof (findc_le str c) as FL.
  unfold strchr_res. destruct (Nat.ltb_spec (findc str c) (length str)) as [LT|GE].
  - destruct (findc_at str c LT) as (b & Hb & Hbc).
    pose proof (u8ro_read usegs _ A (str ++ Z_to_bv 8 0 :: slack) (Z.of_nat (findc str c)) b _ ltac:(eassumption)
                  ltac:(rewrite Nat2Z.id, nth_error_app1 by lia; exact Hb) ltac:(lia) ltac:(f_equal; lia)) as RD.
    do 6 zstep. rewrite EC, Hbc, Z.lxor_nilpotent.
    replace (Z.land ((Z.b2z (0 <? 0) + -1) mod 18446744073709551616) (A + Z.of_nat (findc str c)))
      with (A + Z.of_nat (findc str c))%Z.
    2:{ change ((Z.b2z (0 <? 0) + -1) mod 18446744073709551616)%Z with (Z.ones 64).
        rewrite Z.land_comm, Z.land_ones by lia. symmetry. apply Z.mod_small. lia. }
    do 3 zstep. release_frame FR ST (bv_unsigned sp). zstep. finish.
  - assert (Ep : findc str c = length str) by lia.
    pose proof (u8ro_read usegs _ A (str ++ Z_to_bv 8 0 :: slack) (Z.of_nat (findc str c)) (Z_to_bv 8 0) _
                  ltac:(eassumption) ltac:(rewrite Nat2Z.id, Ep, nth_error_app2, Nat.sub_diag by lia; reflexivity)
                  ltac:(lia) ltac:(f_equal; lia)) as RD.
    do 6 zstep. rewrite EC, Z.lxor_0_l.
    replace (0 <? c)%Z with true by (symmetry; apply Z.ltb_lt; lia).
    replace (Z.land ((Z.b2z true + -1) mod 18446744073709551616) (A + Z.of_nat (findc str c))) with 0%Z
      by reflexivity.
    do 3 zstep. release_frame FR ST (bv_unsigned sp). zstep. finish.
Qed.

(* ------------------------------------------------------------------------- *)
(* the seal: seal_path (0x2509c)                                             *)
(* ------------------------------------------------------------------------- *)

Definition seal_entry := (symaddr (Symbols.Ubsan.s___init_libc + 0xc8)%Z)%Z.

(** the "     " literal seal_path compares against (rodata 0x1321e, "     " and its NUL) *)
Definition tmp_rom := (symaddr Symbols.Ubsan.s_static_init_tls_msg)%Z.
Definition TMPP : list byte := map (Z_to_bv 8) [47; 116; 109; 112; 47]%Z.


Local Ltac byte_neq H := apply (f_equal (@bv_unsigned 8)) in H; vm_compute in H; discriminate.

Lemma TMPP_nonul : ~ In (Z_to_bv 8 0) TMPP.
Proof. unfold TMPP. cbn [map In]. intros H. repeat destruct H as [H|H]; try contradiction; byte_neq H. Qed.

(**    's seal on a path's bytes (wrap_tmppath.c): "     <c>" with <c> non-empty and slash-free is <c>;
    every other path is itself. *)
Definition is_tmp (p : list byte) : bool :=
  match p with
  | b0 :: b1 :: b2 :: b3 :: b4 :: _ =>
      (bv_unsigned b0 =? 47) && (bv_unsigned b1 =? 116) && (bv_unsigned b2 =? 109) && (bv_unsigned b3 =? 112)
      && (bv_unsigned b4 =? 47)
  | _ => false
  end%Z.
Definition has_slash (s : list byte) : bool := existsb (fun b => bv_unsigned b =? 47)%Z s.
(* release build (mgz-w r10, class (i)): the release harness has no     wrapper, so no path is sealed. *)
Definition sealb (p : list byte) : bool := false.
Definition seal_off (p : list byte) : Z := if sealb p then 5%Z else 0%Z.
Definition seal (p : list byte) : list byte := if sealb p then skipn 5 p else p.

Lemma seal_skipn : forall p, seal p = skipn (Z.to_nat (seal_off p)) p.
Proof. intros p. unfold seal, seal_off. destruct (sealb p); reflexivity. Qed.

Lemma is_tmp_length : forall p, is_tmp p = true -> (5 <= length p)%nat.
Proof. intros p H. destruct p as [|b0 [|b1 [|b2 [|b3 [|b4 p']]]]]; cbn in *; try discriminate; lia. Qed.

Lemma u8lit : forall k, (0 <= k < 256)%Z -> bv_unsigned (Z_to_bv 8 k) = k.
Proof. intros k Hk. rewrite Z_to_bv_unsigned. apply bv_wrap_small. change (bv_modulus 8) with 256%Z. lia. Qed.

Lemma ncmp_step : forall c d l r n, ncmp (c :: l) (d :: r) (S n) =
  if ((bv_unsigned c =? 0) || (bv_unsigned d =? 0) || negb (bv_unsigned c =? bv_unsigned d) || (n =? 0)%nat)%Z
  then (bv_unsigned c - bv_unsigned d)%Z else ncmp l r n.
Proof. reflexivity. Qed.

Lemma byte_nz : forall (p : list byte) b, ~ In (Z_to_bv 8 0) p -> In b p -> bv_unsigned b <> 0%Z.
Proof.
  intros p b N I Hb. apply N. replace (Z_to_bv 8 0) with b; [exact I|]. apply bv_eq. rewrite Hb. reflexivity.
Qed.

(** strncmp(p, "     ", 5) is 0 exactly on the "     " prefix *)
Lemma ncmp_tmp : forall p, ~ In (Z_to_bv 8 0) p ->
  (ncmp (p ++ [Z_to_bv 8 0]) (TMPP ++ [Z_to_bv 8 0]) 5 =? 0)%Z = is_tmp p.
Proof.
  intros p N. unfold TMPP. cbn [map app].
  destruct p as [|b0 [|b1 [|b2 [|b3 [|b4 p']]]]]; cbn [app]; rewrite ?ncmp_step; rewrite ?u8lit by lia;
    cbn [is_tmp];
    repeat match goal with b : byte |- _ =>
      lazymatch goal with
      | H : bv_unsigned b <> 0%Z |- _ => fail
      | _ => assert (bv_unsigned b <> 0%Z) by (apply (byte_nz _ b N); cbn; tauto)
      end end;
    change (bv_unsigned (Z_to_bv 8 0)) with 0%Z; clear N;
    repeat (cbn in *;
            match goal with |- context [(?x =? ?y)%Z] =>
              lazymatch x with context [if _ then _ else _] => fail | _ => destruct (Z.eqb_spec x y) end
            end);
    cbn in *; try reflexivity; try lia.
Qed.

Lemma ncmp_range : forall l r n, (-255 <= ncmp l r n <= 255)%Z.
Proof.
  intros l r n. revert l r. induction n as [|n IH]; intros l r; cbn [ncmp]; [lia|].
  destruct l as [|c l]; [lia|]. destruct r as [|d r]; [lia|].
  pose proof (bv_unsigned_in_range 8 c) as Hc. pose proof (bv_unsigned_in_range 8 d) as Hd.
  unfold bv_modulus in Hc, Hd. change (2 ^ Z.of_N 8)%Z with 256%Z in Hc, Hd.
  destruct (_ || _ || _ || _); [lia | apply IH].
Qed.

Lemma findc_has : forall s c, (findc s c <? length s)%nat = existsb (fun b => bv_unsigned b =? c)%Z s.
Proof.
  induction s as [|b s IH]; intros c; cbn [findc length existsb]; [reflexivity|].
  destruct (bv_unsigned b =? c)%Z; [reflexivity|]. rewrite <- IH. reflexivity.
Qed.

Lemma bytes_at_prefix_mg : forall m A xs ys, bytes_at usegs m A (xs ++ ys) -> bytes_at usegs m A xs.
Proof. intros m A xs ys H. exact (proj1 (proj1 (bytes_at_app usegs m A xs ys) H)). Qed.

(* release build (mgz-w r5): seal_path is not in the release image; its walk (seal_post, seal_spec) is removed. *)

Lemma seal_facts : forall p, (0 <= seal_off p)%Z /\ (Z.to_nat (seal_off p) <= length p)%nat.
Proof.
  intros p. unfold seal_off, sealb. cbn. split; lia.
Qed.

Lemma seal_length : forall p, Z.of_nat (length (seal p)) = (Z.of_nat (length p) - seal_off p)%Z.
Proof. intros p. rewrite seal_skipn, length_skipn. pose proof (seal_facts p). lia. Qed.

Lemma seal_nonul : forall p, ~ In (Z_to_bv 8 0) p -> ~ In (Z_to_bv 8 0) (seal p).
Proof.
  intros p N I. apply N. rewrite seal_skipn in I. rewrite <- (firstn_skipn (Z.to_nat (seal_off p)) p).
  apply in_or_app. right. exact I.
Qed.

Lemma seal_bytes_at : forall m P p slack, bytes_at usegs m P (p ++ Z_to_bv 8 0 :: slack) ->
  bytes_at usegs m (P + seal_off p) (seal p ++ [Z_to_bv 8 0]).
Proof.
  intros m P p slack H. rewrite seal_skipn. pose proof (seal_facts p) as [S0 S1].
  rewrite <- (firstn_skipn (Z.to_nat (seal_off p)) p), <- app_assoc in H.
  apply bytes_at_app in H as [_ H]. rewrite length_firstn in H.
  replace (Z.of_nat (Nat.min (Z.to_nat (seal_off p)) (length p))) with (seal_off p) in H by lia.
  apply (bytes_at_prefix_mg _ _ _ slack). rewrite <- app_assoc. exact H.
Qed.

(** an [impl] whose leaves each run on to a second post *)
Lemma impl_post_evt : forall {node : Type} segs (atn : node -> machine_state -> Prop) {R} (t : itree node R)
    (Q Q' : R -> machine_state -> Prop) ms,
  impl segs atn t Q ms -> (forall r ms', Q r ms' -> evt segs (Q' r) ms') -> impl segs atn t Q' ms.
Proof.
  intros node segs atn R t. induction t as [r|n k IH|k IH]; intros Q Q' ms H HQ; cbn in *.
  - eapply evt_cut; [exact H|]. exact (HQ r).
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; eauto.
  - destruct H as [bs H]. exists bs. eapply IH; eauto.
Qed.

(* release build (mgz-w r5): __wrap_open is not in the release image; its walk is removed. *)
