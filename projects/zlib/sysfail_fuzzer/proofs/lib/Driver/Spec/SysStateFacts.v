(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope Z_scope.

 
Definition entry_of (s : sysS) (k : Z) : Z := fst (tick s k).
Definition ticked (s : sysS) (k : Z) : sysS := snd (tick s k).

Lemma tick_split : forall s k, tick s k = (entry_of s k, ticked s k).
Proof. reflexivity. Qed.

 
Lemma ticked_absent : forall s k, s_absent (ticked s k) = s_absent s.
Proof. reflexivity. Qed.
Lemma ticked_size : forall s k, s_size (ticked s k) = s_size s.
Proof. reflexivity. Qed.
Lemma ticked_bytes : forall s k, s_bytes (ticked s k) = s_bytes s.
Proof. reflexivity. Qed.
Lemma ticked_fds : forall s k, s_fds (ticked s k) = s_fds s.
Proof. reflexivity. Qed.
Lemma desc_of_ticked : forall s k fd, desc_of (ticked s k) fd = desc_of s fd.
Proof. intros. unfold desc_of, fd_slot. rewrite ticked_fds. reflexivity. Qed.

Lemma rw_overflows_false : forall off n, 0 <= off -> 0 <= n -> off + n < 2 ^ 63 -> rw_overflows off n = false.
Proof.
  intros off n H1 H2 H3. unfold rw_overflows, s64, m64.
  rewrite (Z.mod_small off) by lia. rewrite (Z.mod_small n) by lia. rewrite (Z.mod_small (off + n)) by lia.
  replace (off + n <? 2 ^ 63) with true by (symmetry; apply Z.ltb_lt; lia).
  apply Z.ltb_ge. lia.
Qed.

 
Lemma sys_write_class :
  forall s e fd src n d,
    desc_of s fd = Some d -> d_acc d <> O_RDONLY -> 1 <= n <= 2 ^ 30 ->
    0 <= d_off d -> d_off d + n < 2 ^ 63 ->
    0 <= s_size s ->
    (if negb (Z.land (d_status d) O_APPEND =? 0) then s_size s else d_off d) + n < 2 ^ 63 - 1 ->
    let pos := if negb (Z.land (d_status d) O_APPEND =? 0) then s_size s else d_off d in
    let s1 := ticked s K_WRITE in
    let en := entry_of s K_WRITE in
    let fin k := (k, e, set_slot (if pos + k >? s_size (file_copy_in s1 pos src k)
                                  then with_size (file_copy_in s1 pos src k) (pos + k)
                                  else file_copy_in s1 pos src k) (fd - FD_BASE) (set_off d (pos + k))) in
    sys_write s e fd src n false =
      (let cls := entry_class K_WRITE en in
       if cls =? 1 then fin (if n >=? 2 then short_count n (entry_arg K_WRITE en) else n)
       else if cls =? 2 then (-1, ENOSPC, s1)
       else if cls =? 3 then (-1, EIO, s1)
       else if cls =? 4 then (-1, EINTR, s1)
       else if (cls =? 5) && nonblock d then (-1, EAGAIN, s1)
       else fin n).
Proof.
  intros s e fd src n d D ACC N O1 O2 SZ P. cbv zeta.
  unfold sys_write. rewrite tick_split. cbv beta iota zeta.
  rewrite desc_of_ticked, D. cbv beta iota.
  rewrite ticked_size.
  replace (d_acc d =? O_RDONLY) with false by (symmetry; apply Z.eqb_neq; exact ACC).
  replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold SSIZE_MAX; lia).
  rewrite rw_overflows_false by lia.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (n <? MAX_RW_COUNT) with true by (symmetry; apply Z.ltb_lt; unfold MAX_RW_COUNT; lia).
  replace (m64 (d_off d)) with (d_off d) by (unfold m64; rewrite Z.mod_small; lia).
  destruct (negb (Z.land (d_status d) O_APPEND =? 0)) eqn:AP.
  - replace (s_size s >=? INT64_MAX) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; unfold INT64_MAX; lia).
    replace (n >? INT64_MAX - s_size s) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT64_MAX; lia).
    reflexivity.
  - replace (d_off d >=? INT64_MAX) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; unfold INT64_MAX; lia).
    replace (n >? INT64_MAX - d_off d) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT64_MAX; lia).
    reflexivity.
Qed.

 
Lemma sys_read_class :
  forall s e fd n d,
    desc_of s fd = Some d -> d_acc d <> O_WRONLY -> 1 <= n <= 2 ^ 30 ->
    0 <= d_off d -> d_off d + n < 2 ^ 63 ->
    let s1 := ticked s K_READ in
    let en := entry_of s K_READ in
    let m := zmin (if d_off d <? s_size s then s_size s - d_off d else 0) n in
    let fin k := (k, e, file_copy_out s1 (d_off d) k, set_slot s1 (fd - FD_BASE) (set_off d (d_off d + k))) in
    sys_read s e fd n false =
      (let cls := entry_class K_READ en in
       if cls =? 1 then fin (if m >=? 2 then short_count m (entry_arg K_READ en) else m)
       else if cls =? 2 then (0, e, [], s1)
       else if cls =? 3 then (-1, EIO, [], s1)
       else if cls =? 4 then (-1, EINTR, [], s1)
       else if (cls =? 5) && nonblock d then (-1, EAGAIN, [], s1)
       else fin m).
Proof.
  intros s e fd n d D ACC N O1 O2. cbv zeta.
  unfold sys_read. rewrite tick_split. cbv beta iota zeta.
  rewrite desc_of_ticked, D. cbv beta iota.
  rewrite ticked_size.
  replace (d_acc d =? O_WRONLY) with false by (symmetry; apply Z.eqb_neq; exact ACC).
  replace (n >? SSIZE_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold SSIZE_MAX; lia).
  rewrite rw_overflows_false by lia.
  replace (0 <=? d_off d) with true by (symmetry; apply Z.leb_le; lia).
  rewrite Bool.andb_true_l.
  set (m0 := if d_off d <? s_size s then s_size s - d_off d else 0).
  assert (M0 : 0 <= m0) by (subst m0; destruct (d_off d <? s_size s) eqn:L; [apply Z.ltb_lt in L |]; lia).
  unfold zmin.
  rewrite Bool.andb_false_l. cbv beta iota.
  destruct (m0 >? n) eqn:MN; destruct (m0 <? n) eqn:MN2; cbv beta iota.
  - rewrite Z.gtb_ltb in MN. apply Z.ltb_lt in MN. apply Z.ltb_lt in MN2. lia.
  - replace (n >? MAX_RW_COUNT) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia).
    reflexivity.
  - rewrite Z.gtb_ltb in MN. apply Z.ltb_ge in MN. apply Z.ltb_lt in MN2.
    replace (m0 >? MAX_RW_COUNT) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia).
    reflexivity.
  - rewrite Z.gtb_ltb in MN. apply Z.ltb_ge in MN. apply Z.ltb_ge in MN2.
    assert (E : m0 = n) by lia. rewrite E.
    replace (n >? MAX_RW_COUNT) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold MAX_RW_COUNT; lia).
    reflexivity.
Qed.

 
Lemma s64_add_m64 : forall b off, 0 <= b < 2 ^ 64 -> - 2 ^ 63 <= off < 2 ^ 63 -> 0 <= b + off < 2 ^ 63 ->
  s64 (b + m64 off) = b + off.
Proof.
  intros b off Hb Ho Hs. unfold s64, m64.
  rewrite Zplus_mod_idemp_r. rewrite Z.mod_small by lia.
  replace (b + off <? 2 ^ 63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

 
Lemma sys_lseek_class :
  forall s e fd off whence d nw,
    desc_of s fd = Some d ->
    (whence = SEEK_SET /\ nw = off \/ whence = SEEK_CUR /\ nw = d_off d + off \/ whence = SEEK_END /\ nw = s_size s + off) ->
    0 <= d_off d < 2 ^ 63 -> 0 <= s_size s < 2 ^ 63 -> 0 <= nw < 2 ^ 63 -> - 2 ^ 63 <= off < 2 ^ 63 ->
    let s1 := ticked s K_LSEEK in
    let cls := entry_class K_LSEEK (entry_of s K_LSEEK) in
    sys_lseek s e fd off whence =
      (if cls =? 1 then (-1, ESPIPE, s1)
       else if cls =? 2 then (-1, EINVAL, s1)
       else (nw, e, set_slot s1 (fd - FD_BASE) (set_off d nw))).
Proof.
  intros s e fd off whence d nw D W O1 SZ NW OFF. cbv zeta.
  unfold sys_lseek. rewrite tick_split. cbv beta iota zeta.
  rewrite desc_of_ticked, D. cbv beta iota.
  rewrite ticked_size.
  destruct W as [[-> ->] | [[-> ->] | [-> ->]]].
  - rewrite Z.eqb_refl. cbv beta iota.
    rewrite s64_add_m64 by lia. rewrite Z.add_0_l.
    replace (off <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - replace (SEEK_CUR =? SEEK_SET) with false by reflexivity. rewrite Z.eqb_refl. cbv beta iota.
    replace (m64 (d_off d)) with (d_off d) by (unfold m64; rewrite Z.mod_small; lia).
    rewrite s64_add_m64 by lia.
    replace (d_off d + off <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - replace (SEEK_END =? SEEK_SET) with false by reflexivity.
    replace (SEEK_END =? SEEK_CUR) with false by reflexivity. rewrite Z.eqb_refl. cbv beta iota.
    rewrite s64_add_m64 by lia.
    replace (s_size s + off <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

 
Lemma sysm_reset_zero : sysm_reset sys_zero = sys_zero.
Proof. reflexivity. Qed.
