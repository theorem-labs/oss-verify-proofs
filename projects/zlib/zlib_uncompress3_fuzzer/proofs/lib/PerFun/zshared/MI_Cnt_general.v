(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: the proof of stc_ok_b_true gives the computed value to the kernel once, by a VM
   cast at Qed, instead of computing it twice. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Cnt.v, SHA-256
   ce77b22e4b8bce868f1e6635d60fe6447f8677f4b76c34be185f22e96a94b8c5; items without data of
   asan_agrees_alloc_forced_only/Spec/MI_Cnt.v; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/MI_Cnt_general.v, SHA-256
   11c465ff7aa60a3e5d4f70e7a22545593eaa72a7f0108668fecc31f9727b816d; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from MI_CntAnd2More.MI_Cnt (MI_Cnt). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module MI_Cnt.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  MallocAnd3More.Malloc
  MallocAnd3More.MI_Arith.
Unset Lia Cache.
Unset Nia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Definition zrange (lo n : Z) : list Z := map (fun i => lo + Z.of_nat i) (seq 0 (Z.to_nat n)).
Lemma in_zrange lo n x : 0 <= n -> (In x (zrange lo n) <-> lo <= x < lo + n).
Proof.
  intros Hn. unfold zrange. rewrite in_map_iff. split.
  - intros (i & <- & Hi). apply in_seq in Hi. lia.
  - intros H. exists (Z.to_nat (x - lo)). split; [lia|]. apply in_seq. lia.
Qed.
Lemma forallb_zrange f lo n x : forallb f (zrange lo n) = true -> 0 <= n -> lo <= x < lo + n -> f x = true.
Proof. intros H Hn Hx. rewrite forallb_forall in H. apply H. apply in_zrange; assumption. Qed.
Definition stc_k (k : Z) : Z :=
  if k <? 10 then k else
  let n := k + 1 in
  let i := (28 - clz32 n) * 4 + 8 in
  let i := if size_class (i + 1) <? n then i + 2 else i in
  if size_class i <? n then i + 1 else i.
Definition stc_f (k : Z) : bool := let sc := stc_k k in (0 <=? sc) && (sc <? 48) && (k + 1 <=? size_class sc).
Lemma stc_ok_b_true : forallb stc_f (zrange 0 8191) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma lor1_even sc : 0 <= sc -> Z.even sc = true -> Z.lor sc 1 = sc + 1.
Proof.
  intros H He. assert (HE : Z.Even sc) by (apply Z.even_spec; exact He). destruct HE as [m ->].
  apply Z.bits_inj'. intros i Hi. rewrite Z.lor_spec.
  destruct (Z.eq_dec i 0) as [->|NZ].
  - rewrite !Z.bit0_odd. replace (2 * m + 1) with (Z.succ (2 * m)) by lia. rewrite Z.odd_succ, He. change (Z.odd 1) with true. apply orb_true_r.
  - assert (T1 : forall k, 0 <= k -> Z.testbit 1 (Z.succ k) = false).
    { intros k Hk. change (Z.testbit 1) with (Z.testbit (2 * 0 + 1)). rewrite Z.testbit_odd_succ by exact Hk. apply Z.testbit_0_l. }
    replace i with (Z.succ (i - 1)) by lia. rewrite Z.testbit_even_succ, Z.testbit_odd_succ, T1 by lia.
    apply orb_false_r.
Qed.
Fixpoint he_list (f : nat) (c : Z) : list Z :=
  match f with
  | O => [c]
  | S f' => c :: (if Z.even c then he_list f' (Z.shiftr c 1) else [])
  end.
Lemma halve_even_in f : forall c u, In (halve_even f c u) (he_list f c).
Proof.
  induction f as [|f IH]; intros c u; cbn [halve_even he_list]; [left; reflexivity|].
  destruct (Z.even c); cbn [andb]; [| left; reflexivity].
  destruct (u <? 4 * c); [right; apply IH| left; reflexivity].
Qed.
Definition bump (size c : Z) : Z := if (c =? 1) && (size * c + UNIT <=? PGSZ / 2) then 2 else c.
Definition adj (sc size cnt : Z) : Z :=
  if (Z.land sc 3 =? 1) && (8 * PGSZ <? size * cnt) then 2
  else if (Z.land sc 3 =? 2) && (4 * PGSZ <? size * cnt) then 3
  else if (Z.land sc 3 =? 0) && (8 * PGSZ <? size * cnt) then 3
  else if (Z.land sc 3 =? 0) && (2 * PGSZ <? size * cnt) then 5
  else cnt.
Lemma round_up_pg_spec x : x <= round_up_pg x < x + 4096 /\ round_up_pg x mod 4096 = 0.
Proof.
  unfold round_up_pg, PGSZ. change (4096 - 1) with (Z.pred (2 ^ 12)). rewrite <- Z.ones_equiv, Z.land_ones by lia.
  change (2 ^ 12) with 4096.
  pose proof (Z.mod_pos_bound (- x) 4096 ltac:(lia)) as B. pose proof (Z.div_mod (- x) 4096 ltac:(lia)) as D.
  split; [lia|]. replace (x + - x mod 4096) with ((- ((- x) / 4096)) * 4096) by lia. apply Z.mod_mul. lia.
Qed.
Lemma round_up_pg_pages x : 0 < x -> exists q, round_up_pg x = q * 4096 /\ 1 <= q /\ (q - 1) * 4096 < x <= q * 4096.
Proof.
  intros Hx. destruct (round_up_pg_spec x) as [A B].
  exists (round_up_pg x / 4096). pose proof (Z.div_mod (round_up_pg x) 4096 ltac:(lia)). rewrite B in H. nia.
Qed.
Lemma clamp_ai size cnt : 1 <= cnt ->
  let ai := (4096 - UNIT) / size - 1 in
  let ai := if cnt - 1 <? ai then cnt - 1 else ai in
  let ai := if ai <? 0 then 0 else ai in
  0 <= ai <= cnt - 1.
Proof.
  intros Hc. cbn zeta. destruct (Z.ltb_spec (cnt - 1) ((4096 - UNIT) / size - 1)).
  - destruct (Z.ltb_spec (cnt - 1) 0); lia.
  - destruct (Z.ltb_spec ((4096 - UNIT) / size - 1) 0); lia.
Qed.
Lemma created_masks ai last :
  0 <= ai <= last -> last <= 31 ->
  let avail := mask_upto ai in
  let freed := mask_upto last - avail in
  0 <= avail /\ 0 <= freed
  /\ (forall i, 0 <= i -> Z.testbit avail i = true -> i <= ai)
  /\ (forall i, 0 <= i -> Z.testbit freed i = true -> i <= last)
  /\ (forall i, 0 <= i -> Z.testbit avail i = true -> Z.testbit freed i = true -> False)
  /\ (forall i, ai < i <= last -> Z.testbit freed i = true)
  /\ (forall i, 0 <= i <= ai -> Z.testbit avail i = true)
  /\ freed = Z.ldiff (mask_upto last) (mask_upto ai).
Proof.
  intros Hai Hl. cbn zeta.
  assert (EF : mask_upto last - mask_upto ai = Z.ldiff (mask_upto last) (mask_upto ai)).
  { apply Z.sub_nocarry_ldiff. apply Z.bits_inj'. intros i Hi. rewrite Z.ldiff_spec, Z.bits_0, !testbit_mask_upto by lia.
    destruct (Z.leb_spec i ai); destruct (Z.leb_spec i last); cbn; try reflexivity. lia. }
  rewrite EF. pose proof (mask_upto_nonneg ai ltac:(lia)). pose proof (mask_upto_nonneg last ltac:(lia)).
  split; [assumption|]. split; [apply Z.ldiff_nonneg; left; assumption|].
  split; [intros i Hi Hb; rewrite testbit_mask_upto in Hb by lia; apply Z.leb_le in Hb; exact Hb|].
  split; [intros i Hi Hb; rewrite Z.ldiff_spec, !testbit_mask_upto in Hb by lia; destruct (Z.leb_spec i last); [lia| discriminate]|].
  split; [intros i Hi Ha Hb; rewrite Z.ldiff_spec, Ha in Hb; rewrite andb_false_r in Hb; discriminate|].
  split; [intros i Hi; rewrite Z.ldiff_spec, !testbit_mask_upto by lia; destruct (Z.leb_spec i last); destruct (Z.leb_spec i ai); cbn; try reflexivity; lia|].
  split; [intros i Hi; rewrite testbit_mask_upto by lia; apply Z.leb_le; lia| reflexivity].
Qed.
End MI_Cnt.
