(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItCovPre.v, SHA-256
   13cc6fbd14ae9f7d288cdb243edf3da53985d73634613b6db3481eb29016d9e5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItCovMath.v, SHA-256
   289a21e96caaed74552928adae872d508307d14700941158629bf52b10850a64; 2 files joined in one, each a module with its old
   name; only the library's path. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItCovMathAndItCovPre.v,
   SHA-256 b698e9fd174a1d6542e588c0604e8f0fc964ed2cd4332bf44f7462c6bd0972c2,
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItableModel.v, SHA-256
   a116b39e2473d87a576a6039c8ec50b4bdffb4b0eaea8daea50440a1396682c4, and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ModelRelAndInflateGarbBase.v,
   SHA-256 d4617dfb7a9e78b9cac14467ac48991be1879e7cc50ca7ec95d1c97ecd182241; 4 modules of those files joined in this
   one; lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItCovMathAnd3More.v,
   SHA-256 a8e9fb87fb6afd10d0f51eb6e644f673a373e6a14bc3417a5b2af5b63937849c and
   projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/zspec/zmodel/ItableModel.v, SHA-256
   831f1dd0fef2b28c199f8d3b04e7d09a25bc23e049bcf5073d05cfcdc689e779; with the module paths of this target; the tests
   it_safe_tests and inflate_table_tests at the end of the module ItableModel come from the second file. *)
(* 4 modules, each named after the file that it was; other files name them ItCovMathAnd3More.<module>: ModelRel,
   ItableModel, ItCovPre, ItCovMath. *)
From Stdlib Require ZArith.ZArith Lists.List Bool.Bool micromega.Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require Prog
  ZIface
  InflateState Inftrees ItCovBits.

Module ModelRel.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma forZ_unfold : forall {A} lo hi (body : Z -> A -> A) a,
  forZ lo hi body a = if lo <? hi then forZ (lo + 1) hi body (body lo a) else a.
Proof.
  intros A lo hi body a. unfold forZ.
  destruct (Z.ltb_spec lo hi).
  - rewrite loopZ_step by lia. rewrite (proj2 (Z.ltb_lt lo hi)) by lia.
    replace (hi - lo - 1) with (hi - (lo + 1)) by lia. reflexivity.
  - rewrite loopZ_le0 by lia. reflexivity.
Qed.

Lemma forZ_rel : forall {A1 A2} (RA : Z -> A1 -> A2 -> Prop)
    lo hi (body1 : Z -> A1 -> A1) (body2 : Z -> A2 -> A2) a1 a2,
  (forall i a b, lo <= i < hi -> RA i a b -> RA (i + 1) (body1 i a) (body2 i b)) ->
  RA lo a1 a2 ->
  lo <= hi ->
  RA hi (forZ lo hi body1 a1) (forZ lo hi body2 a2).
Proof.
  intros A1 A2 RA lo hi body1 body2 a1 a2 Hb Ha Hle.
  remember (Z.to_nat (hi - lo)) as n eqn:Hn.
  revert lo a1 a2 Hb Ha Hle Hn. induction n as [|n IH]; intros lo a1 a2 Hb Ha Hle Hn.
  - assert (lo = hi) by lia. subst lo.
    rewrite (forZ_unfold hi hi body1), (forZ_unfold hi hi body2).
    rewrite (proj2 (Z.ltb_ge hi hi)) by lia. exact Ha.
  - rewrite (forZ_unfold lo hi body1), (forZ_unfold lo hi body2). rewrite (proj2 (Z.ltb_lt lo hi)) by lia.
    apply IH; [| apply Hb; [lia | exact Ha] | lia | lia].
    intros i x y Hi Hr. apply Hb; [lia | exact Hr].
Qed.

Lemma forZ_ind : forall {A} (P : Z -> A -> Prop) lo hi (body : Z -> A -> A) a,
  (forall i x, lo <= i < hi -> P i x -> P (i + 1) (body i x)) ->
  P lo a -> lo <= hi -> P hi (forZ lo hi body a).
Proof.
  intros A P lo hi body a Hb Ha Hle.
  apply (proj1 (B := forZ lo hi body a = forZ lo hi body a)).
  apply (forZ_rel (fun i x y => P i x /\ x = y) lo hi body body a a); [|split; [exact Ha|reflexivity]|exact Hle].
  intros i x y Hi [Hp He]. subst y. split; [apply Hb; assumption | reflexivity].
Qed.
End ModelRel.

Module ItableModel.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ModelRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Definition itm_count (lens : arr) (lens_ofs codes : Z) : arr :=
  it_count lens lens_ofs codes (it_zero_count (arr_make 16 0)).
Definition itm_max (count : arr) : Z := it_find_max count.
Definition itm_min (count : arr) (max : Z) : Z := it_find_min count max.
Definition itm_root (bits max min : Z) : Z :=
  let root := if max <? bits then max else bits in
  if root <? min then min else root.
Definition itm_offs (count : arr) : arr := it_offs count (arr_make 16 0).
Definition itm_work (lens : arr) (lens_ofs codes : Z) (offs work : arr) : arr :=
  snd (it_sort lens lens_ofs codes (offs, work)).
Definition itm_used (root : Z) : Z := shl32 1 root.
Definition itm_ctx (ty : codetype) (lens : arr) (lens_ofs table root max : Z) : ItCtx :=
  mkItCtx ty lens lens_ofs table root max (itm_used root - 1).
Definition itm_st0 (min table root : Z) (count tbl work : arr) : ItSt :=
  mkItSt 0 0 min table root 0 4294967295 (itm_used root) 0 count tbl work.

Definition itm_reject (ty : codetype) (max : Z) (lc : option Z) : bool :=
  match lc with
  | None => true
  | Some lft => (0 <? lft) && (codetype_eqb ty CODES || negb (max =? 1))
  end.

Lemma inflate_table_phases : forall ty lens lens_ofs codes tbl table bits work,
  inflate_table ty lens lens_ofs codes tbl table bits work =
  let count := itm_count lens lens_ofs codes in
  let max := itm_max count in
  if max =? 0 then
    (0, arr_set (arr_set tbl table (code_pack 64 1 0)) (table + 1) (code_pack 64 1 0), table + 2, 1, work)
  else
  let min := itm_min count max in
  let root := itm_root bits max min in
  if itm_reject ty max (it_left_check count) then (-1, tbl, table, bits, work)
  else
  let work1 := itm_work lens lens_ofs codes (itm_offs count) work in
  if it_not_enough ty (itm_used root) then (1, tbl, table, bits, work1)
  else
  match it_loop (itm_ctx ty lens lens_ofs table root max) codes (itm_st0 min table root count tbl work1) with
  | inr st => (1, t_tbl st, table, bits, t_work st)
  | inl st =>
    let tbl' := if negb (t_huff st =? 0)
                then arr_set (t_tbl st) (t_next st + t_huff st) (code_pack 64 (t_len st - t_drop st) 0)
                else t_tbl st in
    (0, tbl', table + t_used st, root, t_work st)
  end.
Proof.
  intros ty lens lens_ofs codes tbl table bits work.
  unfold inflate_table, itm_count, itm_max, itm_min, itm_root, itm_reject, itm_work, itm_offs,
    itm_used, itm_ctx, itm_st0. cbv zeta.
  destruct (it_find_max _ =? 0); [reflexivity|].
  destruct (it_left_check _) as [lft|]; [|reflexivity].
  destruct ((0 <? lft) && _); [reflexivity|].
  destruct (it_sort lens lens_ofs codes _) as [o w]. cbn [snd]. reflexivity.
Qed.


Definition it_ext_len (ty : codetype) (WN : Z) : Z :=
  match ty with CODES => WN | LENS => 31 | DISTS => 32 end.

Definition it_sort_ok (lens : arr) (lens_ofs codes : Z) (offs : arr) (WN : Z) : bool :=
  snd (forZ 0 codes (fun sym st =>
    let '(offs, ok) := st in
    let l := arr_get lens (lens_ofs + sym) in
    if negb (l =? 0) then
      let o := arr_get offs l in
      (arr_set offs l (wrap16 (o + 1)), ok && ((0 <=? o) && (o <? WN)))
    else (offs, ok)) (offs, true)).

Definition it_trip_ok (x : ItCtx) (WN LN TN : Z) (st : ItSt) : bool :=
  let ty := x_ty x in
  let sym := t_sym st in let len := t_len st in let drop := t_drop st in
  let curr := t_curr st in let huff := t_huff st in let next := t_next st in
  (0 <=? sym) && (sym <? WN) &&
  (1 <=? len) && (len <=? 15) && (0 <=? drop) && (drop <=? len) &&
  (len - drop <=? curr) && (curr <=? 15) && (0 <=? huff) && (huff <? 65536) &&
  (0 <=? next) && (0 <=? t_used st) && (t_used st <? 65536) && (0 <=? t_min st) && (t_min st <? 65536) &&
  (let w := arr_get (t_work st) sym in
   (0 <=? w) && (w <? 65536) &&
   (if w + 1 <? it_match ty then true
    else if it_match ty <=? w then w - it_match ty <? it_ext_len ty WN
    else true)) &&
  (next + Z.shiftr huff drop + Z.shiftl 1 curr - Z.shiftl 1 (len - drop) <? TN) &&
  (let c := wrap16 (arr_get (t_count st) len - 1) in
   if (c =? 0) && negb (len =? x_max x) then
     let w' := arr_get (t_work st) (sym + 1) in
     let li := x_lens_ofs x + w' in
     (sym + 1 <? WN) && (0 <=? w') && (0 <=? li) && (li <? LN) &&
     (let len' := arr_get (x_lens x) li in (1 <=? len') && (len' <=? 15))
   else true) &&
  match it_step x st with
  | ItCont st' =>
      if negb (t_low st' =? t_low st) || negb (t_next st' =? t_next st)
      then (0 <=? x_table x + t_low st') && (x_table x + t_low st' <? TN)
           && (1 <=? t_curr st') && (t_curr st' <=? 15) && (t_next st <=? t_next st')
      else true
  | _ => true
  end.

Fixpoint it_loop_ok (k : nat) (x : ItCtx) (WN LN TN : Z) (st : ItSt) : bool :=
  match k with
  | O => false
  | S k' =>
      it_trip_ok x WN LN TN st &&
      match it_step x st with
      | ItCont st' => it_loop_ok k' x WN LN TN st'
      | ItBreak st' => if negb (t_huff st' =? 0)
                       then (0 <=? t_next st' + t_huff st') && (t_next st' + t_huff st' <? TN)
                       else true
      | ItFail _ => true
      end
  end.

Definition it_safe (ty : codetype) (lens : arr) (lens_ofs codes : Z)
           (tbl : arr) (table bits : Z) (work : arr) : bool :=
  let WN := arr_len work in let LN := arr_len lens in let TN := arr_len tbl in
  let count := itm_count lens lens_ofs codes in
  let max := itm_max count in
  (0 <=? codes) && (codes <=? WN) && (WN <=? 65536) &&
  if max =? 0 then (0 <=? table) && (table + 2 <=? TN)
  else
  let min := itm_min count max in
  let root := itm_root bits max min in
  if itm_reject ty max (it_left_check count) then true
  else
  it_sort_ok lens lens_ofs codes (itm_offs count) WN &&
  (if it_not_enough ty (itm_used root) then true
   else (0 <=? table) && (table + itm_used root <=? TN) &&
        it_loop_ok (Z.to_nat (codes + 1)) (itm_ctx ty lens lens_ofs table root max) WN LN TN
                   (itm_st0 min table root count tbl (itm_work lens lens_ofs codes (itm_offs count) work))).


Lemma forZ_snoc : forall {A} lo k (body : Z -> A -> A) a,
  lo <= k -> forZ lo (k + 1) body a = body k (forZ lo k body a).
Proof.
  intros A lo k body a Hk.
  remember (Z.to_nat (k - lo)) as n eqn:Hn. revert lo a Hk Hn.
  induction n as [|n IH]; intros lo a Hk Hn.
  - assert (lo = k) by lia. subst lo.
    rewrite (forZ_unfold k (k + 1)), (proj2 (Z.ltb_lt k (k + 1))) by lia.
    rewrite (forZ_unfold (k + 1) (k + 1)), (proj2 (Z.ltb_ge (k + 1) (k + 1))) by lia.
    rewrite (forZ_unfold k k), (proj2 (Z.ltb_ge k k)) by lia. reflexivity.
  - rewrite (forZ_unfold lo (k + 1)), (proj2 (Z.ltb_lt lo (k + 1))) by lia.
    rewrite (forZ_unfold lo k), (proj2 (Z.ltb_lt lo k)) by lia.
    apply IH; lia.
Qed.

Lemma forZ_nil : forall {A} lo hi (body : Z -> A -> A) a, hi <= lo -> forZ lo hi body a = a.
Proof. intros A lo hi body a H. rewrite forZ_unfold, (proj2 (Z.ltb_ge lo hi)) by lia. reflexivity. Qed.


Definition itm_count_k (lens : arr) (lens_ofs k : Z) : arr :=
  it_count lens lens_ofs k (it_zero_count (arr_make 16 0)).

Lemma it_zero_count_spec : forall i, arr_get (it_zero_count (arr_make 16 0)) i = 0.
Proof.
  intro i. unfold it_zero_count, MAXBITS.
  change (15 + 1) with 16.
  assert (H : forall n a, (forall j, arr_get a j = 0) -> forall j, arr_get (forZ (16 - Z.of_nat n) 16 (fun len cnt => arr_set cnt len 0) a) j = 0).
  { induction n as [|n IH]; intros a Ha j.
    - rewrite forZ_nil by lia. apply Ha.
    - rewrite forZ_unfold. destruct (Z.ltb_spec (16 - Z.of_nat (S n)) 16); [|apply Ha].
      replace (16 - Z.of_nat (S n) + 1) with (16 - Z.of_nat n) by lia. apply IH.
      intro j0. rewrite arr_get_set. destruct (_ && _); [reflexivity | apply Ha]. }
  change 0 with (16 - Z.of_nat 16) at 1. apply H. intro j. apply arr_get_make.
Qed.

Lemma it_zero_count_len : arr_len (it_zero_count (arr_make 16 0)) = 16.
Proof.
  unfold it_zero_count. apply (forZ_ind (fun _ a => arr_len a = 16)); [| apply arr_len_make | unfold MAXBITS; lia].
  intros i x _ Hx. rewrite arr_len_set. exact Hx.
Qed.

Lemma itm_count_k_len : forall lens lens_ofs k, arr_len (itm_count_k lens lens_ofs k) = 16.
Proof.
  intros lens lens_ofs k. unfold itm_count_k, it_count.
  destruct (Z_lt_le_dec k 0).
  - rewrite forZ_nil by lia. apply it_zero_count_len.
  - apply (forZ_ind (fun _ a => arr_len a = 16)); [| apply it_zero_count_len | lia].
    intros i x _ Hx. rewrite arr_len_set. exact Hx.
Qed.

Lemma itm_count_k_0 : forall lens lens_ofs k, k <= 0 ->
  itm_count_k lens lens_ofs k = it_zero_count (arr_make 16 0).
Proof. intros. unfold itm_count_k, it_count. apply forZ_nil. lia. Qed.

Lemma itm_count_k_step : forall lens lens_ofs k, 0 <= k ->
  itm_count_k lens lens_ofs (k + 1) =
  let cnt := itm_count_k lens lens_ofs k in
  let l := arr_get lens (lens_ofs + k) in
  arr_set cnt l (wrap16 (arr_get cnt l + 1)).
Proof. intros lens lens_ofs k Hk. unfold itm_count_k, it_count. rewrite forZ_snoc by lia. reflexivity. Qed.

Lemma itm_count_eq : forall lens lens_ofs codes, itm_count lens lens_ofs codes = itm_count_k lens lens_ofs codes.
Proof. reflexivity. Qed.


Fixpoint find_max_rec (count : arr) (n : nat) (max : Z) : Z :=
  match n with
  | O => max
  | S n' => if (1 <=? max) && (arr_get count max =? 0) then find_max_rec count n' (max - 1) else max
  end.

Lemma loopZ_find_max : forall count n max,
  0 <= max -> max < Z.of_nat n ->
  loopZ (Z.of_nat n) (fun max => if (1 <=? max) && (arr_get count max =? 0) then (true, max - 1) else (false, max)) max
  = find_max_rec count n max.
Proof.
  intros count n. induction n as [|n IH]; intros max H0 Hn; [lia|].
  rewrite loopZ_step by lia. cbn [find_max_rec].
  destruct ((1 <=? max) && (arr_get count max =? 0)) eqn:E.
  - replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
    apply andb_prop in E as [E _]. apply Z.leb_le in E. apply IH; lia.
  - reflexivity.
Qed.

Lemma itm_max_rec : forall count, itm_max count = find_max_rec count 16 15.
Proof. intro count. unfold itm_max, it_find_max, MAXBITS. apply (loopZ_find_max count 16 15); lia. Qed.

Lemma find_max_rec_spec : forall count n max,
  0 <= max -> max <= Z.of_nat n ->
  let r := find_max_rec count n max in
  0 <= r <= max /\ (r = 0 \/ arr_get count r <> 0) /\ (forall j, r < j <= max -> arr_get count j = 0).
Proof.
  intros count n. induction n as [|n IH]; intros max H0 Hn.
  - cbn. assert (max = 0) by lia. subst. split; [lia|]. split; [left; reflexivity|]. intros; lia.
  - cbn [find_max_rec]. destruct (Z.leb_spec 1 max); cbn [andb].
    + destruct (Z.eqb_spec (arr_get count max) 0).
      * destruct (IH (max - 1) ltac:(lia) ltac:(lia)) as (A & B & C). cbv zeta.
        split; [lia|]. split; [exact B|]. intros j Hj.
        destruct (Z.eq_dec j max) as [->|]; [assumption | apply C; lia].
      * cbv zeta. split; [lia|]. split; [right; assumption|]. intros; lia.
    + cbv zeta. split; [lia|]. split; [left; lia|]. intros; lia.
Qed.

Fixpoint find_min_rec (count : arr) (max : Z) (n : nat) (min : Z) : Z :=
  match n with
  | O => min
  | S n' => if (min <? max) && (arr_get count min =? 0) then find_min_rec count max n' (min + 1) else min
  end.

Lemma loopZ_find_min : forall count max n min,
  max - min < Z.of_nat n ->
  loopZ (Z.of_nat n) (fun min => if (min <? max) && (arr_get count min =? 0) then (true, min + 1) else (false, min)) min
  = find_min_rec count max n min.
Proof.
  intros count max n. induction n as [|n IH]; intros min Hn.
  - cbn [find_min_rec]. apply loopZ_le0. lia.
  - rewrite loopZ_step by lia. cbn [find_min_rec].
    destruct ((min <? max) && (arr_get count min =? 0)) eqn:E; [|reflexivity].
    replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
    apply andb_prop in E as [E _]. apply Z.ltb_lt in E. apply IH. lia.
Qed.

Lemma itm_min_rec : forall count max, max <= 15 -> itm_min count max = find_min_rec count max 16 1.
Proof. intros count max Hm. unfold itm_min, it_find_min. apply (loopZ_find_min count max 16 1). lia. Qed.

Lemma find_min_rec_spec : forall count max n min,
  min <= max -> max - min <= Z.of_nat n ->
  let r := find_min_rec count max n min in
  min <= r <= max /\ (r = max \/ arr_get count r <> 0) /\ (forall j, min <= j < r -> arr_get count j = 0).
Proof.
  intros count max n. induction n as [|n IH]; intros min H0 Hn.
  - cbn. split; [lia|]. split; [left; lia|]. intros; lia.
  - cbn [find_min_rec]. destruct (Z.ltb_spec min max); cbn [andb].
    + destruct (Z.eqb_spec (arr_get count min) 0).
      * destruct (IH (min + 1) ltac:(lia) ltac:(lia)) as (A & B & C). cbv zeta.
        split; [lia|]. split; [exact B|]. intros j Hj.
        destruct (Z.eq_dec j min) as [->|]; [assumption | apply C; lia].
      * cbv zeta. split; [lia|]. split; [right; assumption|]. intros; lia.
    + cbv zeta. split; [lia|]. split; [left; lia|]. intros; lia.
Qed.


Fixpoint left_rec (count : arr) (n : nat) (len lft : Z) : option Z :=
  match n with
  | O => Some lft
  | S n' =>
      if len <=? MAXBITS then
        let lft' := Z.shiftl lft 1 - arr_get count len in
        if lft' <? 0 then None else left_rec count n' (len + 1) lft'
      else Some lft
  end.

Lemma left_rec_S : forall count n len lft,
  left_rec count (S n) len lft =
  if len <=? MAXBITS then
    if Z.shiftl lft 1 - arr_get count len <? 0 then None
    else left_rec count n (len + 1) (Z.shiftl lft 1 - arr_get count len)
  else Some lft.
Proof. reflexivity. Qed.

Lemma iterZ_left : forall count n len lft,
  MAXBITS + 1 - len < Z.of_nat n ->
  iterZ (Z.of_nat n)
    (fun st : Z * Z => let '(len, lft) := st in
       if len <=? MAXBITS then
         let lft := Z.shiftl lft 1 in
         let lft := lft - arr_get count len in
         if lft <? 0 then inr None else inl (len + 1, lft)
       else inr (Some lft))
    (fun st => Some (snd st)) (len, lft)
  = left_rec count n len lft.
Proof.
  intros count n. induction n as [|n IH]; intros len lft Hn.
  - rewrite iterZ_le0 by lia. reflexivity.
  - rewrite iterZ_step by lia. cbn [left_rec].
    destruct (Z.leb_spec len MAXBITS); [|reflexivity].
    destruct (Z.shiftl lft 1 - arr_get count len <? 0); [reflexivity|].
    replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia. apply IH. lia.
Qed.

Lemma it_left_check_rec : forall count, it_left_check count = left_rec count 16 1 1.
Proof. intro count. unfold it_left_check. apply (iterZ_left count 16 1 1). unfold MAXBITS. lia. Qed.


Definition itm_offs_k (count : arr) (k : Z) : arr :=
  forZ 1 k (fun len o => arr_set o (len + 1) (wrap16 (arr_get o len + arr_get count len))) (arr_set (arr_make 16 0) 1 0).

Lemma itm_offs_eq : forall count, itm_offs count = itm_offs_k count MAXBITS.
Proof. reflexivity. Qed.

Lemma itm_offs_k_1 : forall count, itm_offs_k count 1 = arr_set (arr_make 16 0) 1 0.
Proof. intro. unfold itm_offs_k. apply forZ_nil. lia. Qed.

Lemma itm_offs_k_step : forall count k, 1 <= k ->
  itm_offs_k count (k + 1) =
  let o := itm_offs_k count k in arr_set o (k + 1) (wrap16 (arr_get o k + arr_get count k)).
Proof. intros count k Hk. unfold itm_offs_k. rewrite forZ_snoc by lia. reflexivity. Qed.

Lemma itm_offs_k_len : forall count k, arr_len (itm_offs_k count k) = 16.
Proof.
  intros count k. unfold itm_offs_k. destruct (Z_lt_le_dec k 1).
  - rewrite forZ_nil by lia. rewrite arr_len_set. apply arr_len_make.
  - apply (forZ_ind (fun _ a => arr_len a = 16)); [| rewrite arr_len_set; apply arr_len_make | lia].
    intros i x _ Hx. rewrite arr_len_set. exact Hx.
Qed.

Lemma itm_offs_k_range : forall count k i, 0 <= arr_get (itm_offs_k count k) i < 65536.
Proof.
  intros count k. unfold itm_offs_k.
  assert (B : forall i, 0 <= arr_get (arr_set (arr_make 16 0) 1 0) i < 65536).
  { intro i. rewrite arr_get_set. destruct (_ && _); [lia|]. rewrite arr_get_make. lia. }
  destruct (Z_lt_le_dec k 1).
  - intro i. rewrite forZ_nil by lia. apply B.
  - apply (forZ_ind (fun _ a => forall i, 0 <= arr_get a i < 65536)); [| exact B | lia].
    intros j x _ Hx i. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply Hx].
Qed.


Definition sort_body (lens : arr) (lens_ofs : Z) (sym : Z) (ow : arr * arr) : arr * arr :=
  let '(offs, work) := ow in
  let l := arr_get lens (lens_ofs + sym) in
  if negb (l =? 0) then
    let o := arr_get offs l in
    (arr_set offs l (wrap16 (o + 1)), arr_set work o (wrap16 sym))
  else (offs, work).

Definition sort_ok_body (lens : arr) (lens_ofs WN : Z) (sym : Z) (st : arr * bool) : arr * bool :=
  let '(offs, ok) := st in
  let l := arr_get lens (lens_ofs + sym) in
  if negb (l =? 0) then
    let o := arr_get offs l in
    (arr_set offs l (wrap16 (o + 1)), ok && ((0 <=? o) && (o <? WN)))
  else (offs, ok).

Definition itm_sort_k (lens : arr) (lens_ofs k : Z) (offs work : arr) : arr * arr :=
  forZ 0 k (sort_body lens lens_ofs) (offs, work).

Lemma it_sort_eq : forall lens lens_ofs codes ow,
  it_sort lens lens_ofs codes ow = forZ 0 codes (sort_body lens lens_ofs) ow.
Proof. reflexivity. Qed.

Lemma itm_work_eq : forall lens lens_ofs codes offs work,
  itm_work lens lens_ofs codes offs work = snd (itm_sort_k lens lens_ofs codes offs work).
Proof. reflexivity. Qed.

Lemma itm_sort_k_0 : forall lens lens_ofs k offs work, k <= 0 -> itm_sort_k lens lens_ofs k offs work = (offs, work).
Proof. intros. unfold itm_sort_k. apply forZ_nil. lia. Qed.

Lemma itm_sort_k_step : forall lens lens_ofs k offs work, 0 <= k ->
  itm_sort_k lens lens_ofs (k + 1) offs work = sort_body lens lens_ofs k (itm_sort_k lens lens_ofs k offs work).
Proof. intros lens lens_ofs k offs work Hk. unfold itm_sort_k. rewrite forZ_snoc by lia. reflexivity. Qed.

Definition itm_sort_ok_k (lens : arr) (lens_ofs k : Z) (offs : arr) (WN : Z) : arr * bool :=
  forZ 0 k (sort_ok_body lens lens_ofs WN) (offs, true).

Lemma it_sort_ok_eq : forall lens lens_ofs codes offs WN,
  it_sort_ok lens lens_ofs codes offs WN = snd (itm_sort_ok_k lens lens_ofs codes offs WN).
Proof. reflexivity. Qed.

Lemma itm_sort_ok_k_step : forall lens lens_ofs k offs WN, 0 <= k ->
  itm_sort_ok_k lens lens_ofs (k + 1) offs WN = sort_ok_body lens lens_ofs WN k (itm_sort_ok_k lens lens_ofs k offs WN).
Proof. intros lens lens_ofs k offs WN Hk. unfold itm_sort_ok_k. rewrite forZ_snoc by lia. reflexivity. Qed.

Lemma itm_sort_ok_k_fst : forall lens lens_ofs offs work WN k, 0 <= k ->
  fst (itm_sort_ok_k lens lens_ofs k offs WN) = fst (itm_sort_k lens lens_ofs k offs work).
Proof.
  intros lens lens_ofs offs work WN k Hk.
  remember (Z.to_nat k) as n eqn:Hn. replace k with (Z.of_nat n) by lia. clear k Hk Hn.
  induction n as [|n IH].
  - unfold itm_sort_ok_k, itm_sort_k. rewrite !forZ_nil by lia. reflexivity.
  - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
    rewrite itm_sort_ok_k_step, itm_sort_k_step by lia.
    destruct (itm_sort_ok_k lens lens_ofs (Z.of_nat n) offs WN) as [o1 b].
    destruct (itm_sort_k lens lens_ofs (Z.of_nat n) offs work) as [o2 w].
    cbn [fst] in IH. subst o2. cbn [sort_body sort_ok_body]. destruct (negb _); reflexivity.
Qed.

Lemma itm_sort_ok_k_inv : forall lens lens_ofs offs work WN k, 0 <= k ->
  snd (itm_sort_ok_k lens lens_ofs (k + 1) offs WN) = true ->
  snd (itm_sort_ok_k lens lens_ofs k offs WN) = true
  /\ (arr_get lens (lens_ofs + k) <> 0 ->
      0 <= arr_get (fst (itm_sort_k lens lens_ofs k offs work)) (arr_get lens (lens_ofs + k)) < WN).
Proof.
  intros lens lens_ofs offs work WN k Hk.
  rewrite itm_sort_ok_k_step by lia. rewrite <- (itm_sort_ok_k_fst lens lens_ofs offs work WN k Hk).
  destruct (itm_sort_ok_k lens lens_ofs k offs WN) as [o b]. cbn [fst snd sort_ok_body].
  destruct (Z.eqb_spec (arr_get lens (lens_ofs + k)) 0); cbn [negb].
  - intros Hb. split; [exact Hb | intros; lia].
  - cbn [snd]. intros Hb. apply andb_prop in Hb as [Hb Hr]. apply andb_prop in Hr as [H1 H2].
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. split; [exact Hb | intros _; lia].
Qed.

Lemma itm_sort_ok_k_le : forall lens lens_ofs offs WN k j, 0 <= j <= k ->
  snd (itm_sort_ok_k lens lens_ofs k offs WN) = true ->
  snd (itm_sort_ok_k lens lens_ofs j offs WN) = true.
Proof.
  intros lens lens_ofs offs WN k j Hj.
  remember (Z.to_nat (k - j)) as n eqn:Hn. replace k with (j + Z.of_nat n) by lia. clear k Hj Hn.
  induction n as [|n IH]; intros H.
  - replace (j + Z.of_nat 0) with j in H by lia. exact H.
  - apply IH. replace (j + Z.of_nat (S n)) with (j + Z.of_nat n + 1) in H by lia.
    destruct (Z_lt_le_dec (j + Z.of_nat n) 0).
    + unfold itm_sort_ok_k. rewrite forZ_nil by lia. reflexivity.
    + exact (proj1 (itm_sort_ok_k_inv lens lens_ofs offs offs WN (j + Z.of_nat n) ltac:(lia) H)).
Qed.

Lemma itm_sort_k_len : forall lens lens_ofs k offs work,
  arr_len (fst (itm_sort_k lens lens_ofs k offs work)) = arr_len offs
  /\ arr_len (snd (itm_sort_k lens lens_ofs k offs work)) = arr_len work.
Proof.
  intros lens lens_ofs k offs work. unfold itm_sort_k.
  destruct (Z_lt_le_dec k 0).
  - rewrite forZ_nil by lia. split; reflexivity.
  - apply (forZ_ind (fun _ ow => arr_len (fst ow) = arr_len offs /\ arr_len (snd ow) = arr_len work)); [| split; reflexivity | lia].
    intros i [o w] _ [H1 H2]. cbn [sort_body fst snd] in *.
    destruct (negb _); cbn [fst snd]; [rewrite !arr_len_set|]; split; assumption.
Qed.

Lemma itm_sort_k_offs_range : forall lens lens_ofs k count work i,
  0 <= arr_get (fst (itm_sort_k lens lens_ofs k (itm_offs count) work)) i < 65536.
Proof.
  intros lens lens_ofs k count work. unfold itm_sort_k.
  assert (B : forall i, 0 <= arr_get (itm_offs count) i < 65536).
  { intro i. rewrite itm_offs_eq. apply itm_offs_k_range. }
  destruct (Z_lt_le_dec k 0).
  - rewrite forZ_nil by lia. exact B.
  - apply (forZ_ind (fun _ ow => forall i, 0 <= arr_get (fst ow) i < 65536)); [| exact B | lia].
    intros j [o w] _ H i. cbn [sort_body fst] in *.
    destruct (negb _); cbn [fst]; [|apply H]. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply H].
Qed.

Definition it_loop_n (x : ItCtx) (n : Z) (st : ItSt) : ItSt + ItSt :=
  iterZ n (fun st => match it_step x st with
                     | ItCont st' => inl st'
                     | ItBreak st' => inr (inl st')
                     | ItFail st' => inr (inr st')
                     end) (fun st => inl st) st.

Lemma it_loop_is_n : forall x codes st, it_loop x codes st = it_loop_n x (codes + 1) st.
Proof. reflexivity. Qed.

Lemma it_loop_n_step : forall x n st, 0 < n ->
  it_loop_n x n st = match it_step x st with
                     | ItCont st' => it_loop_n x (n - 1) st'
                     | ItBreak st' => inl st'
                     | ItFail st' => inr st'
                     end.
Proof. intros x n st Hn. unfold it_loop_n at 1. rewrite iterZ_step by lia. destruct (it_step x st); reflexivity. Qed.

Lemma it_loop_ok_S : forall k x WN LN TN st,
  it_loop_ok (S k) x WN LN TN st =
  it_trip_ok x WN LN TN st &&
      match it_step x st with
      | ItCont st' => it_loop_ok k x WN LN TN st'
      | ItBreak st' => if negb (t_huff st' =? 0)
                       then (0 <=? t_next st' + t_huff st') && (t_next st' + t_huff st' <? TN)
                       else true
      | ItFail _ => true
      end.
Proof. reflexivity. Qed.

Lemma it_fill_len : forall here incr huff drop next fill tbl,
  arr_len (it_fill here incr huff drop next fill tbl) = arr_len tbl.
Proof.
  intros here incr huff drop next fill tbl. unfold it_fill.
  destruct (Z_lt_le_dec 0 fill).
  2: { rewrite loopZ_le0 by lia. reflexivity. }
  remember (Z.to_nat fill) as n eqn:Hn.
  assert (Hf : fill = Z.of_nat n) by lia. rewrite Hf at 1. clear Hn Hf.
  generalize fill at 1 as f. revert tbl.
  induction n as [|n IH]; intros tbl f.
  - rewrite loopZ_le0 by lia. reflexivity.
  - rewrite loopZ_step by lia. replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
    destruct (negb _).
    + rewrite IH. apply arr_len_set.
    + cbn [snd]. apply arr_len_set.
Qed.

Lemma itm_used_pow2 : forall root, 0 <= root <= 15 -> itm_used root = 2 ^ root.
Proof.
  intros root Hr. unfold itm_used, shl32. rewrite Z.shiftl_1_l. apply wrap32_id.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.


Section SafeInv.
Variables (ty : codetype) (lens : arr) (lens_ofs codes : Z) (tbl : arr) (table bits : Z) (work : arr).
Hypothesis Hsafe : it_safe ty lens lens_ofs codes tbl table bits work = true.
Let count := itm_count lens lens_ofs codes.
Let max := itm_max count.
Let min := itm_min count max.
Let root := itm_root bits max min.

Lemma it_safe_sort : max <> 0 -> itm_reject ty max (it_left_check count) = false ->
  it_sort_ok lens lens_ofs codes (itm_offs count) (arr_len work) = true
  /\ (it_not_enough ty (itm_used root) = false ->
      0 <= table /\ table + itm_used root <= arr_len tbl
      /\ it_loop_ok (Z.to_nat (codes + 1)) (itm_ctx ty lens lens_ofs table root max)
                    (arr_len work) (arr_len lens) (arr_len tbl)
                    (itm_st0 min table root count tbl (itm_work lens lens_ofs codes (itm_offs count) work)) = true).
Proof.
  intros Hm Hr. unfold it_safe in Hsafe. apply andb_prop in Hsafe as [_ H]. cbv zeta in H.
  fold count in H. fold max in H. replace (max =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hm).
  fold min in H. fold root in H. rewrite Hr in H. apply andb_prop in H as [H1 H2].
  split; [exact H1|]. intros Hne. rewrite Hne in H2.
  apply andb_prop in H2 as [H2 H4]. apply andb_prop in H2 as [H2 H3].
  apply Z.leb_le in H2. apply Z.leb_le in H3. split; [lia |]. split; [lia | exact H4].
Qed.
End SafeInv.


Definition test_fixed_lens : list Z :=
  repeat 8 144 ++ repeat 9 112 ++ repeat 7 24 ++ repeat 8 8.
Definition test_fixed_dist : list Z := repeat 5 32.
Definition test_codes19 : list Z := [3;3;3;3;3;3;3;3;0;0;0;0;0;0;0;0;0;0;0].
Definition test_over : list Z := [1;1;1;0;0].
Definition test_incomplete : list Z := [2;0;0;0].
Definition test_single : list Z := [0;1;0;0].
Definition test_deep : list Z := [1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;15].

Example it_safe_tests :
  it_safe LENS (arr_of_list test_fixed_lens) 0 288 (arr_make 1444 0) 0 9 (arr_make 288 0) = true
  /\ it_safe DISTS (arr_of_list (test_fixed_lens ++ test_fixed_dist)) 288 32 (arr_make 1444 0) 512 6 (arr_make 288 0) = true
  /\ it_safe CODES (arr_of_list test_codes19) 0 19 (arr_make 1444 0) 0 7 (arr_make 288 0) = true
  /\ it_safe LENS (arr_of_list test_over) 0 5 (arr_make 1444 0) 0 9 (arr_make 288 0) = true
  /\ it_safe LENS (arr_of_list test_incomplete) 0 4 (arr_make 1444 0) 0 9 (arr_make 288 0) = true
  /\ it_safe CODES (arr_of_list test_incomplete) 0 4 (arr_make 1444 0) 0 7 (arr_make 288 0) = true
  /\ it_safe LENS (arr_of_list test_single) 0 4 (arr_make 1444 0) 0 9 (arr_make 288 0) = true
  /\ it_safe DISTS (arr_of_list test_single) 0 4 (arr_make 1444 0) 700 6 (arr_make 288 0) = true
  /\ it_safe LENS (arr_of_list test_deep) 0 16 (arr_make 1444 0) 0 9 (arr_make 288 0) = true
  /\ it_safe DISTS (arr_of_list test_deep) 0 16 (arr_make 1444 0) 852 6 (arr_make 288 0) = true
  /\ it_safe LENS (arr_of_list []) 0 0 (arr_make 1444 0) 0 9 (arr_make 288 0) = true.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example inflate_table_tests :
  (let '(r, _, t, b, _) := inflate_table LENS (arr_of_list test_fixed_lens) 0 288 (arr_make 1444 0) 0 9 (arr_make 288 0) in (r, t, b)) = (0, 512, 9)
  /\ (let '(r, _, t, b, _) := inflate_table LENS (arr_of_list test_over) 0 5 (arr_make 1444 0) 0 9 (arr_make 288 0) in (r, t, b)) = (-1, 0, 9)
  /\ (let '(r, _, t, b, _) := inflate_table DISTS (arr_of_list test_deep) 0 16 (arr_make 1444 0) 852 6 (arr_make 288 0) in r) = 0.
Proof. vm_compute. repeat split; reflexivity. Qed.
End ItableModel.

Module ItCovPre.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees
  ModelRel.
Import ItableModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Fixpoint sumN (f : Z -> Z) (lo : Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => sumN f lo k + f (lo + Z.of_nat k)
  end.

Definition sumZ (f : Z -> Z) (lo hi : Z) : Z := sumN f lo (Z.to_nat (hi - lo)).

Lemma sumZ_nil : forall f lo hi, hi <= lo -> sumZ f lo hi = 0.
Proof. intros f lo hi H. unfold sumZ. replace (Z.to_nat (hi - lo)) with 0%nat by lia. reflexivity. Qed.

Lemma sumZ_snoc : forall f lo hi, lo <= hi -> sumZ f lo (hi + 1) = sumZ f lo hi + f hi.
Proof.
  intros f lo hi H. unfold sumZ. replace (Z.to_nat (hi + 1 - lo)) with (S (Z.to_nat (hi - lo))) by lia.
  cbn [sumN]. f_equal. f_equal. lia.
Qed.

Lemma sumZ_ext : forall f g lo hi, (forall j, lo <= j < hi -> f j = g j) -> sumZ f lo hi = sumZ g lo hi.
Proof.
  intros f g lo hi H. unfold sumZ.
  assert (A : forall n, Z.of_nat n <= hi - lo -> sumN f lo n = sumN g lo n).
  { induction n as [|n IH]; intros Hn; [reflexivity|]. cbn [sumN]. rewrite IH by lia. f_equal. apply H. lia. }
  destruct (Z_le_dec lo hi); [apply A; lia|]. replace (Z.to_nat (hi - lo)) with 0%nat by lia. reflexivity.
Qed.

Lemma sumZ_split : forall f lo mid hi, lo <= mid <= hi -> sumZ f lo hi = sumZ f lo mid + sumZ f mid hi.
Proof.
  intros f lo mid hi H.
  remember (Z.to_nat (hi - mid)) as n eqn:Hn.
  assert (Hhi : hi = mid + Z.of_nat n) by lia. rewrite Hhi. clear Hhi Hn.
  induction n as [|n IH].
  - rewrite Z.add_0_r. rewrite (sumZ_nil f mid mid) by lia. lia.
  - replace (mid + Z.of_nat (S n)) with (mid + Z.of_nat n + 1) by lia.
    rewrite !sumZ_snoc by lia. rewrite IH. lia.
Qed.

Lemma sumZ_nonneg : forall f lo hi, (forall j, lo <= j < hi -> 0 <= f j) -> 0 <= sumZ f lo hi.
Proof.
  intros f lo hi H. unfold sumZ.
  assert (A : forall n, Z.of_nat n <= hi - lo -> 0 <= sumN f lo n).
  { induction n as [|n IH]; intros Hn; [cbn; lia|]. cbn [sumN].
    assert (0 <= f (lo + Z.of_nat n)) by (apply H; lia). specialize (IH ltac:(lia)). lia. }
  destruct (Z_le_dec lo hi); [apply A; lia|]. replace (Z.to_nat (hi - lo)) with 0%nat by lia. cbn. lia.
Qed.

Lemma sumZ_mono : forall f g lo hi, (forall j, lo <= j < hi -> f j <= g j) -> sumZ f lo hi <= sumZ g lo hi.
Proof.
  intros f g lo hi H. unfold sumZ.
  assert (A : forall n, Z.of_nat n <= hi - lo -> sumN f lo n <= sumN g lo n).
  { induction n as [|n IH]; intros Hn; [cbn; lia|]. cbn [sumN].
    assert (f (lo + Z.of_nat n) <= g (lo + Z.of_nat n)) by (apply H; lia). specialize (IH ltac:(lia)). lia. }
  destruct (Z_le_dec lo hi); [apply A; lia|]. replace (Z.to_nat (hi - lo)) with 0%nat by lia. cbn. lia.
Qed.

Lemma sumZ_scale : forall c f lo hi, sumZ (fun j => c * f j) lo hi = c * sumZ f lo hi.
Proof.
  intros c f lo hi. unfold sumZ. induction (Z.to_nat (hi - lo)) as [|n IH]; cbn [sumN]; [lia|]. rewrite IH. lia.
Qed.

Lemma sumZ_add : forall f g lo hi, sumZ (fun j => f j + g j) lo hi = sumZ f lo hi + sumZ g lo hi.
Proof.
  intros f g lo hi. unfold sumZ. induction (Z.to_nat (hi - lo)) as [|n IH]; cbn [sumN]; [lia|]. rewrite IH. lia.
Qed.

Lemma sumZ_zero : forall lo hi, sumZ (fun _ => 0) lo hi = 0.
Proof. intros lo hi. unfold sumZ. induction (Z.to_nat (hi - lo)); cbn [sumN]; lia. Qed.

Lemma sumZ_one : forall f lo j hi, lo <= j < hi ->
  (forall i, lo <= i < hi -> i <> j -> f i = 0) -> sumZ f lo hi = f j.
Proof.
  intros f lo j hi Hj H0.
  rewrite (sumZ_split f lo j hi) by lia. rewrite (sumZ_split f j (j + 1) hi) by lia.
  rewrite (sumZ_snoc f j j) by lia. rewrite (sumZ_nil f j j) by lia.
  rewrite (sumZ_ext f (fun _ => 0) lo j) by (intros; apply H0; lia).
  rewrite (sumZ_ext f (fun _ => 0) (j + 1) hi) by (intros; apply H0; lia).
  assert (Z0 : forall a b, sumZ (fun _ => 0) a b = 0).
  { intros a b. unfold sumZ. induction (Z.to_nat (b - a)); cbn [sumN]; lia. }
  rewrite !Z0. lia.
Qed.


Section Lens.
  Variables (lens : arr) (lens_ofs codes : Z).
  Hypothesis Hcodes : 0 <= codes <= 288.
  Hypothesis Hlens : forall s, 0 <= s < codes -> 0 <= arr_get lens (lens_ofs + s) <= 15.

  Definition L (s : Z) : Z := arr_get lens (lens_ofs + s).

  Definition cntk (k l : Z) : Z := sumZ (fun s => if L s =? l then 1 else 0) 0 k.
  Definition cnt : Z -> Z := cntk codes.

  Lemma cntk_0 : forall l, cntk 0 l = 0.
  Proof. intro l. unfold cntk. apply sumZ_nil. lia. Qed.
  Lemma cntk_step : forall k l, 0 <= k -> cntk (k + 1) l = cntk k l + (if L k =? l then 1 else 0).
  Proof. intros k l Hk. unfold cntk. apply sumZ_snoc. lia. Qed.
  Lemma cntk_range : forall k l, 0 <= k -> 0 <= cntk k l <= k.
  Proof.
    intros k l Hk. remember (Z.to_nat k) as n eqn:Hn. replace k with (Z.of_nat n) by lia. clear k Hk Hn.
    induction n as [|n IH]; [rewrite cntk_0; lia|].
    replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite cntk_step by lia. destruct (L _ =? l); lia.
  Qed.
  Lemma cnt_range : forall l, 0 <= cnt l <= codes.
  Proof. intro l. unfold cnt. apply cntk_range. lia. Qed.

  Lemma count_k_spec : forall k, 0 <= k <= codes ->
    arr_len (itm_count_k lens lens_ofs k) = 16 /\
    forall l, 0 <= l <= 15 -> arr_get (itm_count_k lens lens_ofs k) l = cntk k l.
  Proof.
    intros k Hk. remember (Z.to_nat k) as n eqn:Hn.
    assert (Hk' : k = Z.of_nat n) by lia. rewrite Hk'. assert (Hn' : Z.of_nat n <= codes) by lia. clear k Hk Hn Hk'.
    induction n as [|n IH].
    - rewrite itm_count_k_0 by lia. split; [apply it_zero_count_len|].
      intros l Hl. rewrite it_zero_count_spec, cntk_0. reflexivity.
    - destruct (IH ltac:(lia)) as [IHlen IHv].
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
      rewrite itm_count_k_step by lia. cbv zeta. split; [rewrite arr_len_set; exact IHlen|].
      intros l Hl. rewrite cntk_step by lia.
      pose proof (Hlens (Z.of_nat n) ltac:(lia)) as HL. fold (L (Z.of_nat n)) in HL |- *.
      rewrite arr_get_set. unfold arr_inb. rewrite IHlen.
      destruct (Z.eq_dec l (L (Z.of_nat n))) as [->|Hne].
      + rewrite !(Z.eqb_refl (L (Z.of_nat n))). replace ((0 <=? L (Z.of_nat n)) && (L (Z.of_nat n) <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
        cbn [andb]. rewrite IHv by lia.
        pose proof (cntk_range (Z.of_nat n) (L (Z.of_nat n)) ltac:(lia)). apply wrap16_id. lia.
      + replace (L (Z.of_nat n) =? l) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb].
        rewrite IHv by lia. lia.
  Qed.

  Definition count : arr := itm_count lens lens_ofs codes.

  Lemma count_len : arr_len count = 16.
  Proof. unfold count. rewrite itm_count_eq. apply (proj1 (count_k_spec codes ltac:(lia))). Qed.
  Lemma count_spec : forall l, 0 <= l <= 15 -> arr_get count l = cnt l.
  Proof. intros l Hl. unfold count, cnt. rewrite itm_count_eq. apply (proj2 (count_k_spec codes ltac:(lia))). exact Hl. Qed.


  Definition max : Z := it_find_max count.
  Definition min : Z := it_find_min count max.

  Lemma max_spec : 0 <= max <= 15 /\ (max = 0 \/ cnt max <> 0) /\ (forall j, max < j <= 15 -> cnt j = 0).
  Proof.
    unfold max. change (it_find_max count) with (itm_max count). rewrite itm_max_rec.
    destruct (find_max_rec_spec count 16 15 ltac:(lia) ltac:(cbn; lia)) as (A & B & C).
    split; [exact A|]. split.
    - destruct B as [B|B]; [left; exact B|right]. rewrite <- count_spec by lia. exact B.
    - intros j Hj. rewrite <- count_spec by lia. apply C. lia.
  Qed.

  Lemma min_spec : 1 <= max ->
    1 <= min <= max /\ (min = max \/ cnt min <> 0) /\ (forall j, 1 <= j < min -> cnt j = 0).
  Proof.
    intros Hm. pose proof max_spec as (A & _ & _). unfold min.
    change (it_find_min count max) with (itm_min count max). rewrite itm_min_rec by lia.
    destruct (find_min_rec_spec count max 16 1 ltac:(lia) ltac:(change (Z.of_nat 16) with 16; lia)) as (A' & B & C).
    split; [exact A'|]. split.
    - destruct B as [B|B]; [left; exact B|right]. rewrite <- count_spec by lia. exact B.
    - intros j Hj. rewrite <- count_spec by lia. apply C. lia.
  Qed.


  Definition kraft (k : Z) : Z := sumZ (fun l => cnt l * 2 ^ (k - l)) 1 (k + 1).

  Lemma kraft_step : forall k, 1 <= k -> kraft (k + 1) = 2 * kraft k + cnt (k + 1).
  Proof.
    intros k Hk. unfold kraft. rewrite (sumZ_snoc _ 1 (k + 1)) by lia.
    rewrite Z.sub_diag, Z.pow_0_r, Z.mul_1_r. f_equal.
    rewrite <- sumZ_scale. apply sumZ_ext. intros j Hj.
    replace (k + 1 - j) with (Z.succ (k - j)) by lia. rewrite Z.pow_succ_r by lia. lia.
  Qed.
  Lemma kraft_1 : kraft 1 = cnt 1.
  Proof. unfold kraft. rewrite (sumZ_snoc _ 1 1), sumZ_nil by lia. rewrite Z.sub_diag, Z.pow_0_r. lia. Qed.

  Lemma left_rec_spec : forall n len lft,
    1 <= len <= 16 -> Z.of_nat n = 16 - len + 1 \/ (len = 16 /\ (0 < n)%nat) ->
    lft = 2 ^ (len - 1) - kraft (len - 1) \/ (len = 1 /\ lft = 1) ->
    0 <= lft ->
    left_rec count n len lft =
      if 2 ^ 15 <? kraft 15 then None else Some (2 ^ 15 - kraft 15).
  Proof.
    induction n as [|n IH]; intros len lft Hlen Hn Hlft Hpos; [lia|].
    rewrite left_rec_S. unfold MAXBITS.
    destruct (Z.leb_spec len 15).
    - rewrite count_spec by lia. rewrite Z.shiftl_mul_pow2, Z.pow_1_r by lia.
      assert (Hl' : lft * 2 - cnt len = 2 ^ len - kraft len).
      { destruct Hlft as [->|[-> ->]].
        - destruct (Z.eq_dec len 1) as [->|].
          + rewrite kraft_1. change (2 ^ (1 - 1)) with 1. change (2^1) with 2.
            unfold kraft. rewrite sumZ_nil by lia. lia.
          + pose proof (kraft_step (len - 1) ltac:(lia)) as E. replace (len - 1 + 1) with len in E by lia.
            assert (P : 2 ^ len = 2 * 2 ^ (len - 1)).
            { replace len with (Z.succ (len - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
            rewrite E, P. lia.
        - rewrite kraft_1. change (2 ^ 1) with 2. lia. }
      rewrite Hl'.
      destruct (Z.ltb_spec (2 ^ len - kraft len) 0).
      +
        assert (K : forall d, kraft (len + Z.of_nat d) >= 2 ^ Z.of_nat d * kraft len).
        { induction d as [|d IHd]. { rewrite Z.add_0_r. change (2 ^ Z.of_nat 0) with 1. lia. }
          replace (len + Z.of_nat (S d)) with (len + Z.of_nat d + 1) by lia. rewrite kraft_step by lia.
          replace (Z.of_nat (S d)) with (Z.succ (Z.of_nat d)) by lia. rewrite Z.pow_succ_r by lia.
          pose proof (cnt_range (len + Z.of_nat d + 1)). lia. }
        specialize (K (Z.to_nat (15 - len))). replace (len + Z.of_nat (Z.to_nat (15 - len))) with 15 in K by lia.
        rewrite Z2Nat.id in K by lia.
        assert (2 ^ 15 = 2 ^ (15 - len) * 2 ^ len) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        assert (0 < 2 ^ (15 - len)) by (apply Z.pow_pos_nonneg; lia).
        replace (2 ^ 15 <? kraft 15) with true; [reflexivity|]. symmetry. apply Z.ltb_lt. nia.
      + apply IH; try lia. left. replace (len + 1 - 1) with len by lia. reflexivity.
    - assert (len = 16) by lia. subst len. destruct Hlft as [Hl|[? _]]; [|lia].
      change (16 - 1) with 15 in Hl. subst lft.
      destruct (Z.ltb_spec (2 ^ 15) (kraft 15)); [lia|reflexivity].
  Qed.

  Lemma left_check_spec :
    it_left_check count = if 2 ^ 15 <? kraft 15 then None else Some (2 ^ 15 - kraft 15).
  Proof. rewrite it_left_check_rec. apply (left_rec_spec 16 1 1); lia. Qed.

  Lemma sum_cntk : forall k, 0 <= k <= codes -> sumZ (cntk k) 0 16 = k.
  Proof.
    intros k Hk. remember (Z.to_nat k) as n eqn:Hn.
    assert (Hk' : k = Z.of_nat n) by lia. rewrite Hk'. assert (Hn' : Z.of_nat n <= codes) by lia. clear k Hk Hn Hk'.
    induction n as [|n IH].
    - rewrite (sumZ_ext (cntk (Z.of_nat 0)) (fun _ => 0)); [apply sumZ_zero|]. intros j _. apply cntk_0.
    - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
      rewrite (sumZ_ext (cntk (Z.of_nat n + 1)) (fun l => cntk (Z.of_nat n) l + (if L (Z.of_nat n) =? l then 1 else 0)))
        by (intros j _; apply cntk_step; lia).
      rewrite sumZ_add. rewrite IH by lia.
      pose proof (Hlens (Z.of_nat n) ltac:(lia)) as HL. fold (L (Z.of_nat n)) in HL.
      enough (E : sumZ (fun l : Z => if L (Z.of_nat n) =? l then 1 else 0) 0 16 = 1) by lia.
      rewrite (sumZ_one _ 0 (L (Z.of_nat n)) 16); [| lia | intros i Hi Hne; destruct (Z.eqb_spec (L (Z.of_nat n)) i); lia].
      rewrite (Z.eqb_refl (L (Z.of_nat n))). reflexivity.
  Qed.

  Definition N : Z := sumZ cnt 1 16.

  Lemma N_eq : N = codes - cnt 0.
  Proof.
    unfold N. pose proof (sum_cntk codes ltac:(lia)) as S. unfold cnt.
    rewrite (sumZ_split (cntk codes) 0 1 16) in S by lia.
    replace (sumZ (cntk codes) 0 1) with (0 + cntk codes (0 + Z.of_nat 0)) in S by reflexivity.
    replace (0 + Z.of_nat 0) with 0 in S by lia. lia.
  Qed.
  Lemma N_range : 0 <= N <= codes.
  Proof. rewrite N_eq. pose proof (cnt_range 0). unfold N. pose proof (sumZ_nonneg cnt 1 16 ltac:(intros; pose proof (cnt_range j); lia)). lia. Qed.


  Definition coff (l : Z) : Z := sumZ cnt 1 l.

  Lemma coff_1 : coff 1 = 0.
  Proof. unfold coff. apply sumZ_nil. lia. Qed.
  Lemma coff_step : forall l, 1 <= l -> coff (l + 1) = coff l + cnt l.
  Proof. intros l Hl. unfold coff. apply sumZ_snoc. lia. Qed.
  Lemma coff_range : forall l, 1 <= l <= 16 -> 0 <= coff l <= N.
  Proof.
    intros l Hl. unfold coff, N. split.
    - apply sumZ_nonneg. intros j _. pose proof (cnt_range j). lia.
    - rewrite (sumZ_split cnt 1 l 16) by lia. pose proof (sumZ_nonneg cnt l 16 ltac:(intros; pose proof (cnt_range j); lia)). lia.
  Qed.
  Lemma coff_mono : forall l l', 1 <= l <= l' -> coff l <= coff l'.
  Proof.
    intros l l' H. unfold coff. rewrite (sumZ_split cnt 1 l l') by lia.
    pose proof (sumZ_nonneg cnt l l' ltac:(intros; pose proof (cnt_range j); lia)). lia.
  Qed.
  Lemma coff_16 : coff 16 = N.
  Proof. unfold coff, N. reflexivity. Qed.

  Definition offs : arr := itm_offs count.

  Lemma offs_spec : arr_len offs = 16 /\ forall l, 1 <= l <= 15 -> arr_get offs l = coff l.
  Proof.
    unfold offs. rewrite itm_offs_eq. unfold MAXBITS.
    assert (G : forall n, (1 <= n <= 15)%nat ->
      arr_len (itm_offs_k count (Z.of_nat n)) = 16 /\
      forall l, 1 <= l <= Z.of_nat n -> arr_get (itm_offs_k count (Z.of_nat n)) l = coff l).
    { induction n as [|n IH]; intros Hn; [lia|].
      destruct (Nat.eq_dec n 0) as [->|Hn0].
      - change (Z.of_nat 1) with 1. rewrite itm_offs_k_1. split.
        + rewrite arr_len_set. apply arr_len_make.
        + intros l Hl. assert (l = 1) by lia. subst l. rewrite arr_get_set. cbn. rewrite coff_1. reflexivity.
      - destruct (IH ltac:(lia)) as [IHlen IHv].
        replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite itm_offs_k_step by lia. cbv zeta. split.
        + rewrite arr_len_set. exact IHlen.
        + intros l Hl. rewrite arr_get_set. unfold arr_inb. rewrite IHlen.
          destruct (Z.eqb_spec (Z.of_nat n + 1) l) as [<-|Hne].
          * replace ((0 <=? Z.of_nat n + 1) && (Z.of_nat n + 1 <? 16)) with true
              by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia). cbn [andb].
            rewrite IHv by lia. rewrite count_spec by lia. rewrite coff_step by lia.
            pose proof (coff_range (Z.of_nat n + 1) ltac:(lia)) as R. rewrite coff_step in R by lia.
            pose proof N_range. pose proof (coff_range (Z.of_nat n) ltac:(lia)). apply wrap16_id. lia.
          * cbn [andb]. apply IHv. lia. }
    destruct (G 15%nat ltac:(lia)) as [A B]. split; [exact A|]. intros l Hl. apply B. lia.
  Qed.


  Definition zseq (lo : Z) (n : nat) : list Z := map (fun i => lo + Z.of_nat i) (seq 0 n).

  Lemma zseq_S : forall lo n, zseq lo (S n) = zseq lo n ++ [lo + Z.of_nat n].
  Proof. intros lo n. unfold zseq. rewrite seq_S, map_app. reflexivity. Qed.
  Lemma in_zseq : forall lo n x, In x (zseq lo n) <-> lo <= x < lo + Z.of_nat n.
  Proof.
    intros lo n x. unfold zseq. rewrite in_map_iff. split.
    - intros (i & <- & Hi). apply in_seq in Hi. lia.
    - intros H. exists (Z.to_nat (x - lo)). split; [lia|]. apply in_seq. lia.
  Qed.

  Definition blkk (k : Z) (l : Z) : list Z := filter (fun s => L s =? l) (zseq 0 (Z.to_nat k)).
  Definition blk (l : Z) : list Z := blkk codes l.

  Lemma blkk_step : forall k l, 0 <= k ->
    blkk (k + 1) l = blkk k l ++ (if L k =? l then [k] else []).
  Proof.
    intros k l Hk. unfold blkk. replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    rewrite zseq_S, filter_app. cbn [filter]. replace (0 + Z.of_nat (Z.to_nat k)) with k by lia.
    destruct (L k =? l); reflexivity.
  Qed.
  Lemma blkk_0 : forall l, blkk 0 l = [].
  Proof. intro l. reflexivity. Qed.
  Lemma blkk_length : forall k l, 0 <= k -> zlength (blkk k l) = cntk k l.
  Proof.
    intros k l Hk. remember (Z.to_nat k) as n eqn:Hn. replace k with (Z.of_nat n) by lia. clear k Hk Hn.
    induction n as [|n IH].
    - rewrite blkk_0, cntk_0. reflexivity.
    - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite blkk_step, cntk_step by lia.
      rewrite zlength_app, IH. destruct (L _ =? l); rewrite ?zlength_cons, ?zlength_nil; lia.
  Qed.
  Lemma blk_length : forall l, zlength (blk l) = cnt l.
  Proof. intro l. unfold blk, cnt. apply blkk_length. lia. Qed.
  Lemma in_blkk : forall k l x, 0 <= k -> In x (blkk k l) <-> 0 <= x < k /\ L x = l.
  Proof.
    intros k l x Hk. unfold blkk. rewrite filter_In, in_zseq. rewrite Z.eqb_eq. lia.
  Qed.

  Fixpoint Wmid (m : Z) (n : nat) : list Z :=
    match n with
    | O => []
    | S k => Wmid m k ++ blk (m + Z.of_nat n)
    end.
  Definition W : list Z := Wmid 0 15.

  Lemma Wmid_length : forall m n, 0 <= m -> zlength (Wmid m n) = sumZ cnt (m + 1) (m + Z.of_nat n + 1).
  Proof.
    intros m n Hm. induction n as [|n IH].
    - cbn [Wmid]. rewrite sumZ_nil by lia. reflexivity.
    - cbn [Wmid]. rewrite zlength_app, IH, blk_length.
      replace (m + Z.of_nat (S n) + 1) with (m + Z.of_nat n + 1 + 1) by lia. rewrite (sumZ_snoc cnt (m + 1) (m + Z.of_nat n + 1)) by lia.
      f_equal. f_equal. lia.
  Qed.

  Lemma Wmid_app : forall m a b, Wmid m (a + b) = Wmid m a ++ Wmid (m + Z.of_nat a) b.
  Proof.
    intros m a b. induction b as [|b IH].
    - cbn [Wmid]. rewrite Nat.add_0_r, app_nil_r. reflexivity.
    - rewrite Nat.add_succ_r. cbn [Wmid]. rewrite IH. rewrite <- app_assoc. f_equal. f_equal. f_equal. lia.
  Qed.

  Lemma W_block : forall l, 1 <= l <= 15 ->
    exists P S, W = P ++ blk l ++ S /\ zlength P = coff l.
  Proof.
    intros l Hl. unfold W.
    replace 15%nat with (Z.to_nat (l - 1) + (1 + Z.to_nat (15 - l)))%nat by lia.
    rewrite Wmid_app. rewrite (Wmid_app (0 + Z.of_nat (Z.to_nat (l - 1))) 1).
    exists (Wmid 0 (Z.to_nat (l - 1))), (Wmid (0 + Z.of_nat (Z.to_nat (l - 1)) + Z.of_nat 1) (Z.to_nat (15 - l))).
    split.
    - cbn [Wmid]. cbn [app]. replace (0 + Z.of_nat (Z.to_nat (l - 1)) + Z.of_nat 1) with l by lia.
      reflexivity.
    - rewrite Wmid_length by lia. unfold coff. f_equal; lia.
  Qed.

  Lemma znth_app_r : forall (P Q : list Z) i, zlength P <= i -> znth 0 (P ++ Q) i = znth 0 Q (i - zlength P).
  Proof.
    intros P Q i Hi. unfold znth, zlength in *. pose proof (Zle_0_nat (length P)).
    destruct (Z.ltb_spec i 0); [lia|]. destruct (Z.ltb_spec (i - Z.of_nat (length P)) 0); [lia|].
    rewrite app_nth2 by lia. f_equal. lia.
  Qed.
  Lemma znth_app_l : forall (P Q : list Z) i, 0 <= i < zlength P -> znth 0 (P ++ Q) i = znth 0 P i.
  Proof.
    intros P Q i Hi. unfold znth, zlength in *. destruct (Z.ltb_spec i 0); [lia|]. rewrite app_nth1 by lia. reflexivity.
  Qed.

  Lemma W_nth_block : forall l r, 1 <= l <= 15 -> 0 <= r < cnt l -> znth 0 W (coff l + r) = znth 0 (blk l) r.
  Proof.
    intros l r Hl Hr. destruct (W_block l Hl) as (P & S & E & HP). rewrite E.
    rewrite znth_app_r by lia. rewrite HP. replace (coff l + r - coff l) with r by lia.
    apply znth_app_l. rewrite blk_length. lia.
  Qed.

  Lemma W_block_spec : forall l i, 1 <= l <= 15 -> coff l <= i < coff l + cnt l ->
    0 <= znth 0 W i < codes /\ L (znth 0 W i) = l.
  Proof.
    intros l i Hl Hi. replace i with (coff l + (i - coff l)) by lia. rewrite W_nth_block by lia.
    replace (coff l + (i - coff l) - coff l) with (i - coff l) by lia.
    assert (In (znth 0 (blk l) (i - coff l)) (blk l)) as HIn.
    { unfold znth. destruct (Z.ltb_spec (i - coff l) 0); [lia|]. apply nth_In. pose proof (blk_length l). unfold zlength in *. lia. }
    unfold blk in *. apply in_blkk in HIn; [exact HIn|lia].
  Qed.

  Lemma W_index_block : forall i, 0 <= i < N -> exists l, 1 <= l <= 15 /\ coff l <= i < coff l + cnt l.
  Proof.
    intros i Hi.
    assert (G : forall n, (n <= 15)%nat -> i < coff (Z.of_nat n + 1) -> exists l, 1 <= l <= Z.of_nat n /\ coff l <= i < coff l + cnt l).
    { induction n as [|n IH]; intros Hn Hlt.
      - change (Z.of_nat 0 + 1) with 1 in Hlt. rewrite coff_1 in Hlt. lia.
      - replace (Z.of_nat (S n) + 1) with (Z.of_nat n + 1 + 1) in Hlt by lia. rewrite coff_step in Hlt by lia.
        destruct (Z_lt_le_dec i (coff (Z.of_nat n + 1))).
        + destruct (IH ltac:(lia) ltac:(lia)) as (l0 & A & B). exists l0. split; [lia|exact B].
        + exists (Z.of_nat n + 1). split; [lia|]. lia. }
    destruct (G 15%nat ltac:(lia)) as (l0 & A & B).
    - change (Z.of_nat 15 + 1) with 16. rewrite coff_16. lia.
    - exists l0. split; [lia|exact B].
  Qed.

  Lemma W_spec : forall i, 0 <= i < N -> 0 <= znth 0 W i < codes /\ 1 <= L (znth 0 W i) <= 15.
  Proof.
    intros i Hi. destruct (W_index_block i Hi) as (l & Hl & Hb).
    destruct (W_block_spec l i Hl Hb) as [A B]. rewrite B. lia.
  Qed.

  Lemma W_sorted : forall i j, 0 <= i <= j -> j < N -> L (znth 0 W i) <= L (znth 0 W j).
  Proof.
    intros i j Hij Hj.
    destruct (W_index_block i ltac:(lia)) as (l & Hl & Hb). destruct (W_block_spec l i Hl Hb) as [_ ->].
    destruct (W_index_block j ltac:(lia)) as (l' & Hl' & Hb'). destruct (W_block_spec l' j Hl' Hb') as [_ ->].
    destruct (Z_lt_le_dec l' l); [|lia].
    pose proof (coff_mono (l' + 1) l ltac:(lia)). rewrite coff_step in * by lia. lia.
  Qed.

  Lemma sort_k_spec : forall work k, N <= arr_len work -> 0 <= k <= codes ->
    let ow := itm_sort_k lens lens_ofs k offs work in
    arr_len (fst ow) = 16
    /\ (forall l, 1 <= l <= 15 -> arr_get (fst ow) l = coff l + cntk k l)
    /\ arr_len (snd ow) = arr_len work
    /\ (forall l r, 1 <= l <= 15 -> 0 <= r < cntk k l -> arr_get (snd ow) (coff l + r) = znth 0 (blkk k l) r)
    /\ (forall i, N <= i -> arr_get (snd ow) i = arr_get work i).
  Proof.
    intros work k Hw Hk. remember (Z.to_nat k) as n eqn:Hn.
    assert (Hk' : k = Z.of_nat n) by lia. rewrite Hk'. assert (Hn' : Z.of_nat n <= codes) by lia. clear k Hk Hn Hk'.
    destruct offs_spec as [OL OV].
    induction n as [|n IH].
    - rewrite itm_sort_k_0 by lia. cbn [fst snd]. split; [exact OL|]. split; [|split; [reflexivity|split]].
      + intros l Hl. rewrite OV, cntk_0 by lia. lia.
      + intros l r Hl Hr. rewrite cntk_0 in Hr. lia.
      + intros; reflexivity.
    - destruct (IH ltac:(lia)) as (A & B & C & D & E).
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia. rewrite itm_sort_k_step by lia.
      set (ow := itm_sort_k lens lens_ofs (Z.of_nat n) offs work) in *.
      destruct ow as [o w]. cbn [fst snd] in A, B, C, D, E. unfold sort_body.
      pose proof (Hlens (Z.of_nat n) ltac:(lia)) as HL. fold (L (Z.of_nat n)) in HL |- *.
      change (arr_get lens (lens_ofs + Z.of_nat n)) with (L (Z.of_nat n)).
      destruct (Z.eqb_spec (L (Z.of_nat n)) 0) as [HL0|HL0]; cbn [negb].
      +
        cbn [fst snd]. split; [exact A|]. split; [|split; [exact C|split]].
        * intros l Hl. rewrite B, cntk_step by lia. rewrite HL0. replace (0 =? l) with false by (symmetry; apply Z.eqb_neq; lia). lia.
        * intros l r Hl Hr. rewrite cntk_step, HL0 in Hr by lia. replace (0 =? l) with false in Hr by (symmetry; apply Z.eqb_neq; lia).
          rewrite blkk_step, HL0 by lia. replace (0 =? l) with false by (symmetry; apply Z.eqb_neq; lia). rewrite app_nil_r.
          apply D; lia.
        * exact E.
      + cbv zeta. cbn [fst snd].
        remember (L (Z.of_nat n)) as l0 eqn:El0.
        assert (Hcnt : 0 <= cntk (Z.of_nat n) l0 < cnt l0).
        { pose proof (cntk_range (Z.of_nat n) l0 ltac:(lia)). split; [lia|].
          unfold cnt. replace codes with ((Z.of_nat n + 1) + (codes - (Z.of_nat n + 1))) by lia.
          assert (M : forall d a, 0 <= a -> cntk a l0 <= cntk (a + Z.of_nat d) l0).
          { induction d as [|d IHd]; intros a Ha; [rewrite Z.add_0_r; lia|].
            replace (a + Z.of_nat (S d)) with (a + Z.of_nat d + 1) by lia. rewrite cntk_step by lia.
            specialize (IHd a Ha). destruct (_ =? _); lia. }
          pose proof (M (Z.to_nat (codes - (Z.of_nat n + 1))) (Z.of_nat n + 1) ltac:(lia)) as M1.
          rewrite Z2Nat.id in M1 by lia. rewrite cntk_step, <- El0, Z.eqb_refl in M1 by lia. lia. }
        pose proof (coff_range l0 ltac:(lia)) as CR.
        pose proof (coff_range (l0 + 1) ltac:(lia)) as CR1. rewrite coff_step in CR1 by lia.
        assert (CM : forall l, 1 <= l <= 15 -> cntk (Z.of_nat n) l <= cnt l).
        { intros l Hl. unfold cnt. replace codes with (Z.of_nat n + Z.of_nat (Z.to_nat (codes - Z.of_nat n))) by lia.
          assert (M : forall d a, 0 <= a -> cntk a l <= cntk (a + Z.of_nat d) l).
          { induction d as [|d IHd]; intros a Ha; [rewrite Z.add_0_r; lia|].
            replace (a + Z.of_nat (S d)) with (a + Z.of_nat d + 1) by lia. rewrite cntk_step by lia.
            specialize (IHd a Ha). destruct (_ =? _); lia. }
          apply M. lia. }
        split; [rewrite arr_len_set; exact A|]. split; [|split; [rewrite arr_len_set; exact C|split]].
        * intros l Hl. rewrite arr_get_set. unfold arr_inb. rewrite A.
          rewrite B, cntk_step, <- El0 by lia.
          destruct (Z.eqb_spec l0 l) as [<-|Hne].
          -- replace ((0 <=? l0) && (l0 <? 16)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
             cbn [andb]. pose proof N_range. rewrite wrap16_id by lia. lia.
          -- cbn [andb]. rewrite ?B by lia. lia.
        * intros l r Hl Hr. rewrite arr_get_set. unfold arr_inb. rewrite C. rewrite B by lia.
          rewrite blkk_step, <- El0 by lia. rewrite cntk_step, <- El0 in Hr by lia.
          destruct (Z.eqb_spec l0 l) as [El|Hne].
          -- subst l.
             destruct (Z.eqb_spec (coff l0 + cntk (Z.of_nat n) l0) (coff l0 + r)) as [Heq|Hne'].
             ++ assert (r = cntk (Z.of_nat n) l0) by lia. subst r.
                replace ((0 <=? coff l0 + cntk (Z.of_nat n) l0) && (coff l0 + cntk (Z.of_nat n) l0 <? arr_len work)) with true
                  by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia). cbn [andb].
                rewrite znth_app_r by (rewrite blkk_length; lia). rewrite blkk_length by lia.
                rewrite Z.sub_diag.
                change (znth 0 [Z.of_nat n] 0) with (Z.of_nat n). rewrite wrap16_id by lia. reflexivity.
             ++ cbn [andb]. rewrite znth_app_l by (rewrite blkk_length; lia). apply D; lia.
          -- rewrite app_nil_r.
             destruct (Z.eqb_spec (coff l0 + cntk (Z.of_nat n) l0) (coff l + r)) as [Heq|Hne'].
             ++ exfalso.
                pose proof (CM l Hl).
                destruct (Z_lt_le_dec l0 l).
                ** pose proof (coff_mono (l0 + 1) l ltac:(lia)) as M. rewrite coff_step in M by lia. lia.
                ** pose proof (coff_mono (l + 1) l0 ltac:(lia)) as M. rewrite coff_step in M by lia. lia.
             ++ cbn [andb]. apply D; lia.
        * intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite B by lia.
          destruct (Z.eqb_spec (coff l0 + cntk (Z.of_nat n) l0) i) as [Heq|Hne']; [exfalso; lia|].
          cbn [andb]. apply E. exact Hi.
  Qed.

  Lemma sort_spec : forall work, N <= arr_len work ->
    let work' := snd (it_sort lens lens_ofs codes (offs, work)) in
    arr_len work' = arr_len work
    /\ (forall i, 0 <= i < N -> arr_get work' i = znth 0 W i)
    /\ (forall i, N <= i -> arr_get work' i = arr_get work i).
  Proof.
    intros work Hw. rewrite it_sort_eq. change (forZ 0 codes (sort_body lens lens_ofs) (offs, work)) with (itm_sort_k lens lens_ofs codes offs work).
    destruct (sort_k_spec work codes Hw ltac:(lia)) as (A & B & C & D & E). cbv zeta.
    split; [exact C|]. split; [|exact E].
    intros i Hi. destruct (W_index_block i Hi) as (l & Hl & Hb).
    replace i with (coff l + (i - coff l)) by lia. rewrite W_nth_block by lia.
    unfold blk. apply D; [lia|]. unfold cnt in Hb. lia.
  Qed.

End Lens.
End ItCovPre.

Module ItCovMath.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Prog ZIface
  InflateState
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.Inftrees.
Import ItCovBits ItCovPre.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.


Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.
Lemma pow2_le : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros. apply Z.pow_le_mono_r; lia. Qed.
Lemma pow2_split : forall a b, 0 <= a -> 0 <= b -> 2 ^ (a + b) = 2 ^ a * 2 ^ b.
Proof. intros. apply Z.pow_add_r; lia. Qed.

Lemma brv_brv : forall (w : nat) v, 0 <= v < 2 ^ Z.of_nat w -> brv w (brv w v) = v.
Proof.
  intros w v Hv. apply Z.bits_inj'. intros j Hj.
  destruct (Z_lt_le_dec j (Z.of_nat w)).
  - rewrite brv_testbit by lia. rewrite brv_testbit by lia. f_equal. lia.
  - rewrite brv_testbit_high by lia. symmetry. apply (testbit_lt_pow2 v (Z.of_nat w)); lia.
Qed.

Lemma brv_shiftr : forall (w u : nat) C, (u <= w)%nat -> 0 <= C ->
  brv w C / 2 ^ Z.of_nat u = brv (w - u) (C mod 2 ^ Z.of_nat (w - u)).
Proof.
  intros w u C Hu HC. apply Z.bits_inj'. intros j Hj.
  rewrite <- Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_spec by lia.
  destruct (Z_lt_le_dec j (Z.of_nat (w - u))).
  - rewrite brv_testbit by lia. rewrite brv_testbit by lia.
    rewrite Z.mod_pow2_bits_low by lia. f_equal. lia.
  - rewrite brv_testbit_high by lia. rewrite brv_testbit_high by lia. reflexivity.
Qed.

Lemma low_bits_brv_iff : forall (w u : nat) x c,
  (u <= w)%nat -> 0 <= x < 2 ^ Z.of_nat w -> 0 <= c < 2 ^ Z.of_nat u ->
  (x mod 2 ^ Z.of_nat u = brv u c <-> brv w x / 2 ^ Z.of_nat (w - u) = c).
Proof.
  intros w u x c Hu Hx Hc.
  rewrite <- (brv_brv w x Hx) at 1.
  rewrite brv_mod_pow2 by (try lia; apply brv_nonneg).
  split.
  - intros H. apply (brv_inj u); [| exact Hc | exact H].
    pose proof (brv_range w x). split; [apply Z.div_pos; [lia|apply pow2_pos; lia]|].
    apply Z.div_lt_upper_bound; [apply pow2_pos; lia|].
    rewrite <- pow2_split by lia. replace (Z.of_nat (w - u) + Z.of_nat u) with (Z.of_nat w) by lia. lia.
  - intros ->. reflexivity.
Qed.

Lemma low_bits_brv_iffZ : forall (W U : Z) x c,
  0 <= U <= W -> 0 <= x < 2 ^ W -> 0 <= c < 2 ^ U ->
  (x mod 2 ^ U = brv (Z.to_nat U) c <-> brv (Z.to_nat W) x / 2 ^ (W - U) = c).
Proof.
  intros W U x c HU.
  assert (HUW : (Z.to_nat U <= Z.to_nat W)%nat) by lia.
  assert (E1 : Z.of_nat (Z.to_nat U) = U) by lia.
  assert (E2 : Z.of_nat (Z.to_nat W) = W) by lia.
  assert (E3 : Z.of_nat (Z.to_nat W - Z.to_nat U) = W - U) by lia.
  intros Hx Hc.
  pose proof (low_bits_brv_iff (Z.to_nat W) (Z.to_nat U) x c HUW) as I.
  rewrite E1, E2, E3 in I. exact (I Hx Hc).
Qed.


Lemma step_over : forall (f : Z -> Z) a e y,
  a < e -> f a <= y < f e ->
  exists k, a <= k < e /\ f k <= y < f (k + 1).
Proof.
  intros f a e y Hae Hy.
  remember (Z.to_nat (e - a)) as n eqn:Hn.
  assert (He : e = a + Z.of_nat n) by lia. subst e. clear Hn Hae.
  revert Hy. induction n as [|n IH]; intros Hy.
  - rewrite Z.add_0_r in Hy. lia.
  - destruct (Z_lt_le_dec y (f (a + Z.of_nat n))).
    + destruct (IH (conj (proj1 Hy) l)) as (k & Hk & Hk'). exists k. split; [lia|exact Hk'].
    + exists (a + Z.of_nat n). split; [lia|]. replace (a + Z.of_nat n + 1) with (a + Z.of_nat (S n)) by lia. lia.
Qed.


Section Tiling.
  Variables (d : Z -> Z) (a e w : Z).
  Hypothesis Hw : 0 <= w <= 16.
  Hypothesis Hae : a <= e.
  Hypothesis Hd : forall k, a <= k < e -> 0 <= d k <= w.
  Hypothesis Hmono : forall k k', a <= k <= k' -> k' < e -> d k <= d k'.

  Definition T (k : Z) : Z := sumZ (fun k => 2 ^ (w - d k)) a k.

  Hypothesis Hbound : T e <= 2 ^ w.

  Lemma T_a : T a = 0.
  Proof. unfold T. apply sumZ_nil. lia. Qed.
  Lemma T_step : forall k, a <= k -> T (k + 1) = T k + 2 ^ (w - d k).
  Proof. intros k Hk. unfold T. apply (sumZ_snoc (fun k0 => 2 ^ (w - d k0)) a k). lia. Qed.
  Lemma T_mono : forall k k', a <= k <= k' -> T k <= T k'.
  Proof.
    intros k k' H. unfold T. rewrite (sumZ_split _ a k k') by lia.
    pose proof (sumZ_nonneg (fun k0 => 2 ^ (w - d k0)) k k' ltac:(intros; apply Z.pow_nonneg; lia)). lia.
  Qed.
  Lemma T_nonneg : forall k, a <= k -> 0 <= T k.
  Proof. intros k Hk. rewrite <- T_a. apply T_mono. lia. Qed.

  Lemma T_div : forall k, a <= k < e -> T k mod 2 ^ (w - d k) = 0.
  Proof.
    intros k Hk. pose proof (Hd k Hk) as Hdk.
    assert (G : forall n, Z.of_nat n <= k - a -> T (a + Z.of_nat n) mod 2 ^ (w - d k) = 0).
    { induction n as [|n IH]; intros Hn.
      - rewrite Z.add_0_r, T_a. reflexivity.
      - replace (a + Z.of_nat (S n)) with (a + Z.of_nat n + 1) by lia. rewrite T_step by lia.
        rewrite Z.add_mod by (apply Z.pow_nonzero; lia). rewrite IH by lia.
        pose proof (Hmono (a + Z.of_nat n) k ltac:(lia) ltac:(lia)).
        pose proof (Hd (a + Z.of_nat n) ltac:(lia)).
        replace (2 ^ (w - d (a + Z.of_nat n))) with (2 ^ (d k - d (a + Z.of_nat n)) * 2 ^ (w - d k))
          by (rewrite <- pow2_split by lia; f_equal; lia).
        rewrite Z.mod_mul by (apply Z.pow_nonzero; lia). reflexivity. }
    replace k with (a + Z.of_nat (Z.to_nat (k - a))) at 1 by lia. apply G. lia.
  Qed.

  Definition cw (k : Z) : Z := T k / 2 ^ (w - d k).

  Lemma cw_range : forall k, a <= k < e -> 0 <= cw k < 2 ^ d k.
  Proof.
    intros k Hk. unfold cw. pose proof (Hd k Hk).
    pose proof (T_nonneg k ltac:(lia)). pose proof (T_mono (k + 1) e ltac:(lia)).
    rewrite T_step in * by lia.
    split; [apply Z.div_pos; [lia|apply pow2_pos; lia]|].
    apply Z.div_lt_upper_bound; [apply pow2_pos; lia|].
    rewrite <- pow2_split by lia. replace (w - d k + d k) with w by lia. lia.
  Qed.

  Lemma cw_T : forall k, a <= k < e -> T k = cw k * 2 ^ (w - d k).
  Proof.
    intros k Hk. unfold cw. pose proof (T_div k Hk). pose proof (pow2_pos (w - d k) ltac:(pose proof (Hd k Hk); lia)).
    rewrite (Z.div_mod (T k) (2 ^ (w - d k))) at 1 by lia. lia.
  Qed.

  Lemma tile_cover : forall x, 0 <= x < 2 ^ w -> brv (Z.to_nat w) x < T e ->
    exists k, a <= k < e /\ x mod 2 ^ d k = brv (Z.to_nat (d k)) (cw k).
  Proof.
    intros x Hx Hxe.
    set (y := brv (Z.to_nat w) x) in *.
    assert (Hy : 0 <= y < 2 ^ w).
    { pose proof (brv_range (Z.to_nat w) x). rewrite Z2Nat.id in * by lia. unfold y. lia. }
    assert (Hae' : a < e).
    { destruct (Z.eq_dec a e); [|lia]. exfalso. subst e. rewrite T_a in Hxe. lia. }
    destruct (step_over T a e y Hae') as (k & Hk & Hk2). { rewrite T_a. lia. }
    exists k. split; [exact Hk|].
    pose proof (Hd k Hk) as Hdk.
    rewrite T_step in Hk2 by lia. rewrite (cw_T k Hk) in Hk2.
    assert (E : y / 2 ^ (w - d k) = cw k).
    { pose proof (pow2_pos (w - d k) ltac:(lia)).
      symmetry. apply Z.div_unique with (r := y - cw k * 2 ^ (w - d k)); [left; lia| nia]. }
    apply (proj2 (low_bits_brv_iffZ w (d k) x (cw k) ltac:(lia) Hx (cw_range k Hk))).
    unfold y in E. exact E.
  Qed.
End Tiling.


Fixpoint findN (P : Z -> bool) (lo : Z) (n : nat) : Z :=
  match n with
  | O => lo
  | S k => if P lo then lo else findN P (lo + 1) k
  end.
Definition findZ (P : Z -> bool) (lo hi : Z) : Z := findN P lo (Z.to_nat (hi - lo)).

Lemma findZ_spec : forall P lo hi, lo <= hi ->
  lo <= findZ P lo hi <= hi
  /\ (findZ P lo hi < hi -> P (findZ P lo hi) = true)
  /\ (forall k, lo <= k < findZ P lo hi -> P k = false).
Proof.
  intros P lo hi Hlh. unfold findZ.
  remember (Z.to_nat (hi - lo)) as n eqn:Hn.
  assert (Hhi : hi = lo + Z.of_nat n) by lia. rewrite Hhi. clear Hhi Hn Hlh.
  revert lo. induction n as [|n IH]; intros lo.
  - cbn [findN]. rewrite Z.add_0_r. split; [lia|]. split; [lia|]. intros; lia.
  - cbn [findN]. destruct (P lo) eqn:E.
    + split; [lia|]. split; [intros; exact E|]. intros; lia.
    + destruct (IH (lo + 1)) as (A & B & C). replace (lo + Z.of_nat (S n)) with (lo + 1 + Z.of_nat n) by lia.
      split; [lia|]. split; [exact B|]. intros k Hk.
      destruct (Z.eq_dec k lo) as [->|]; [exact E|]. apply C. lia.
Qed.


Section Canon.
  Variables (N : Z) (Lf : Z -> Z) (root : Z).
  Hypothesis HN : 1 <= N.
  Hypothesis HL : forall i, 0 <= i < N -> 1 <= Lf i <= 15.
  Hypothesis Hsorted : forall i j, 0 <= i <= j -> j < N -> Lf i <= Lf j.
  Hypothesis Hroot : 1 <= root <= 15.
  Hypothesis Hrootmin : Lf 0 <= root.

  Definition SK (i : Z) : Z := T Lf 0 15 i.
  Hypothesis Hcomplete : SK N = 2 ^ 15.

  Lemma S_0 : SK 0 = 0.
  Proof. unfold SK. apply T_a. Qed.
  Lemma S_step : forall i, 0 <= i -> SK (i + 1) = SK i + 2 ^ (15 - Lf i).
  Proof. intros. unfold SK. apply T_step. lia. Qed.
  Lemma S_mono : forall i j, 0 <= i <= j -> SK i <= SK j.
  Proof. intros. unfold SK. apply T_mono. lia. Qed.
  Lemma S_lt : forall i j, 0 <= i < j -> j <= N -> SK i < SK j.
  Proof.
    intros i j Hij Hj. pose proof (S_step i ltac:(lia)). pose proof (S_mono (i + 1) j ltac:(lia)).
    pose proof (pow2_pos (15 - Lf i) ltac:(pose proof (HL i); lia)). lia.
  Qed.
  Lemma S_nonneg : forall i, 0 <= i -> 0 <= SK i.
  Proof. intros. rewrite <- S_0. apply S_mono. lia. Qed.
  Lemma S_le : forall i, 0 <= i <= N -> SK i <= 2 ^ 15.
  Proof. intros. rewrite <- Hcomplete. apply S_mono. lia. Qed.
  Lemma HdL : forall k, 0 <= k < N -> 0 <= Lf k <= 15.
  Proof. intros k Hk. pose proof (HL k Hk). lia. Qed.
  Lemma HmL : forall k k', 0 <= k <= k' -> k' < N -> Lf k <= Lf k'.
  Proof. intros. apply Hsorted; lia. Qed.

  Definition cc (i : Z) : Z := cw Lf 0 15 i.

  Lemma HbL : T Lf 0 15 N <= 2 ^ 15.
  Proof. unfold SK in Hcomplete. rewrite Hcomplete. lia. Qed.
  Lemma cc_range : forall i, 0 <= i < N -> 0 <= cc i < 2 ^ Lf i.
  Proof. intros. unfold cc. apply (cw_range Lf 0 N 15 ltac:(lia) HdL HbL). lia. Qed.
  Lemma cc_S : forall i, 0 <= i < N -> SK i = cc i * 2 ^ (15 - Lf i).
  Proof. intros. unfold SK, cc. apply (cw_T Lf 0 N 15 ltac:(lia) HdL HmL). lia. Qed.

  Lemma cc_succ : forall i, 0 <= i -> i + 1 < N ->
    cc i + 1 < 2 ^ Lf i /\ cc (i + 1) = (cc i + 1) * 2 ^ (Lf (i + 1) - Lf i).
  Proof.
    intros i Hi HiN.
    pose proof (HL i ltac:(lia)) as HLi. pose proof (HL (i + 1) ltac:(lia)) as HLi1.
    pose proof (Hsorted i (i + 1) ltac:(lia) ltac:(lia)) as Hs.
    pose proof (cc_S i ltac:(lia)) as E0. pose proof (cc_S (i + 1) ltac:(lia)) as E1.
    pose proof (S_step i ltac:(lia)) as St.
    pose proof (S_lt (i + 1) N ltac:(lia) ltac:(lia)) as Lt. rewrite Hcomplete in Lt.
    pose proof (cc_range (i + 1) ltac:(lia)) as R1. pose proof (cc_range i ltac:(lia)) as R0.
    assert (P : 2 ^ (15 - Lf i) = 2 ^ (Lf (i + 1) - Lf i) * 2 ^ (15 - Lf (i + 1))).
    { rewrite <- pow2_split by lia. f_equal. lia. }
    assert (P2 : 2 ^ 15 = 2 ^ Lf i * 2 ^ (15 - Lf i)).
    { rewrite <- pow2_split by lia. f_equal. lia. }
    pose proof (pow2_pos (15 - Lf (i + 1)) ltac:(lia)) as Q1. pose proof (pow2_pos (Lf (i + 1) - Lf i) ltac:(lia)) as Q2.
    set (g1 := 2 ^ (15 - Lf (i + 1))) in *. set (q := 2 ^ (Lf (i + 1) - Lf i)) in *.
    set (g0 := 2 ^ (15 - Lf i)) in *. set (P15 := 2 ^ 15) in *. set (PL := 2 ^ Lf i) in *.
    assert (A : cc i + 1 < PL).
    { nia. }
    split; [exact A|].
    apply Z.mul_reg_r with (p := g1); [lia|]. nia.
  Qed.

  Lemma cc_last : cc (N - 1) + 1 = 2 ^ Lf (N - 1).
  Proof.
    pose proof (HL (N - 1) ltac:(lia)) as HLi.
    pose proof (cc_S (N - 1) ltac:(lia)) as E0. pose proof (S_step (N - 1) ltac:(lia)) as St.
    replace (N - 1 + 1) with N in St by lia. rewrite Hcomplete in St.
    assert (P2 : 2 ^ 15 = 2 ^ Lf (N - 1) * 2 ^ (15 - Lf (N - 1))).
    { rewrite <- pow2_split by lia. f_equal. lia. }
    pose proof (pow2_pos (15 - Lf (N - 1)) ltac:(lia)).
    set (g := 2 ^ (15 - Lf (N - 1))) in *.
    apply Z.mul_reg_r with (p := g); [lia|]. nia.
  Qed.

  Definition hf (i : Z) : Z := brv (Z.to_nat (Lf i)) (cc i).

  Lemma hf_range : forall i, 0 <= i < N -> 0 <= hf i < 2 ^ Lf i.
  Proof. intros i Hi. unfold hf. pose proof (brv_range (Z.to_nat (Lf i)) (cc i)). pose proof (HL i Hi). rewrite Z2Nat.id in * by lia. lia. Qed.

  Lemma hf_succ : forall i, 0 <= i -> i + 1 < N -> it_rev_incr (hf i) (Lf i) = hf (i + 1).
  Proof.
    intros i Hi HiN. destruct (cc_succ i Hi HiN) as [A B].
    pose proof (HL i ltac:(lia)). pose proof (HL (i + 1) ltac:(lia)). pose proof (Hsorted i (i + 1) ltac:(lia) ltac:(lia)).
    pose proof (cc_range i ltac:(lia)).
    unfold hf. rewrite it_rev_incr_succZ by lia. rewrite B.
    replace (Z.to_nat (Lf (i + 1))) with (Z.to_nat (Lf (i + 1) - Lf i) + Z.to_nat (Lf i))%nat by lia.
    rewrite Z.mul_comm. replace (2 ^ (Lf (i + 1) - Lf i)) with (2 ^ Z.of_nat (Z.to_nat (Lf (i + 1) - Lf i))) by (f_equal; lia).
    symmetry. apply brv_shift.
  Qed.

  Lemma hf_last : it_rev_incr (hf (N - 1)) (Lf (N - 1)) = 0.
  Proof.
    pose proof (HL (N - 1) ltac:(lia)). unfold hf.
    replace (cc (N - 1)) with (2 ^ Lf (N - 1) - 1) by (pose proof cc_last; lia).
    apply it_rev_incr_lastZ. lia.
  Qed.


  Definition m : Z := findZ (fun i => root <? Lf i) 0 N.

  Lemma m_spec : 1 <= m <= N /\ (forall i, 0 <= i < m -> Lf i <= root) /\ (forall i, m <= i < N -> root < Lf i).
  Proof.
    unfold m. destruct (findZ_spec (fun i => root <? Lf i) 0 N ltac:(lia)) as (A & B & C).
    assert (D : forall i, 0 <= i < findZ (fun i0 : Z => root <? Lf i0) 0 N -> Lf i <= root).
    { intros i Hi. pose proof (C i Hi) as E. apply Z.ltb_ge in E. exact E. }
    split; [|split; [exact D|]].
    - split; [|lia]. destruct (Z.eq_dec (findZ (fun i : Z => root <? Lf i) 0 N) 0); [|lia].
      exfalso. pose proof (B ltac:(lia)) as E. rewrite e in E. apply Z.ltb_lt in E. lia.
    - intros i Hi. pose proof (B ltac:(lia)) as E. apply Z.ltb_lt in E.
      pose proof (Hsorted (findZ (fun i0 : Z => root <? Lf i0) 0 N) i ltac:(lia) ltac:(lia)). lia.
  Qed.

  Definition B : Z := 2 ^ (15 - root).
  Lemma B_pos : 0 < B.
  Proof. unfold B. apply pow2_pos. lia. Qed.

  Lemma S_short : forall k, 0 <= k <= m -> SK k = T Lf 0 root k * B.
  Proof.
    intros k Hk. destruct m_spec as (A & D & _). unfold SK, T, B. rewrite (Z.mul_comm _ (2 ^ (15 - root))), <- sumZ_scale.
    apply sumZ_ext. intros j Hj. pose proof (D j ltac:(lia)). pose proof (HL j ltac:(lia)).
    rewrite <- pow2_split by lia. f_equal. lia.
  Qed.

  Lemma T_root_bound : T Lf 0 root m <= 2 ^ root.
  Proof.
    destruct m_spec as (A & _ & _). pose proof (S_le m ltac:(lia)) as H. rewrite S_short in H by lia.
    unfold B in H. replace (2 ^ 15) with (2 ^ root * 2 ^ (15 - root)) in H by (rewrite <- pow2_split by lia; f_equal; lia).
    pose proof (pow2_pos (15 - root) ltac:(lia)). nia.
  Qed.

  Lemma cc_short : forall k, 0 <= k < m -> cw Lf 0 root k = cc k.
  Proof.
    intros k Hk. destruct m_spec as (A & D & _). pose proof (D k Hk). pose proof (HL k ltac:(lia)).
    unfold cc, cw. fold (SK k). rewrite S_short by lia. unfold B.
    replace (2 ^ (15 - Lf k)) with (2 ^ (root - Lf k) * 2 ^ (15 - root)) by (rewrite <- pow2_split by lia; f_equal; lia).
    rewrite Z.div_mul_cancel_r; [reflexivity | apply Z.pow_nonzero; lia | apply Z.pow_nonzero; lia].
  Qed.

  Lemma root_fill_cover : forall x, 0 <= x < 2 ^ root -> brv (Z.to_nat root) x < T Lf 0 root m ->
    exists k, 0 <= k < m /\ x mod 2 ^ Lf k = hf k.
  Proof.
    intros x Hx Hlt. destruct m_spec as (A & D & _).
    destruct (tile_cover Lf 0 m root ltac:(lia) ltac:(lia)
                ltac:(intros k Hk; pose proof (D k Hk); pose proof (HL k ltac:(lia)); lia)
                ltac:(intros k k' H1 H2; apply Hsorted; lia) T_root_bound x Hx Hlt) as (k & Hk & E).
    exists k. split; [exact Hk|]. unfold hf. rewrite <- cc_short by lia. exact E.
  Qed.


  Definition pp (j : Z) : Z := SK j / B.

  Lemma pp_m : SK m = pp m * B.
  Proof. destruct m_spec as (A & _ & _). unfold pp. rewrite (S_short m) by lia. rewrite Z.div_mul by (pose proof B_pos; lia). reflexivity. Qed.

  Lemma pp_mono : forall i j, 0 <= i <= j -> pp i <= pp j.
  Proof. intros. unfold pp. apply Z.div_le_mono; [apply B_pos | apply S_mono; lia]. Qed.

  Lemma pp_range : forall j, m <= j < N -> pp m <= pp j < 2 ^ root.
  Proof.
    intros j Hj. destruct m_spec as (A & _ & _). split; [apply pp_mono; lia|].
    unfold pp. apply Z.div_lt_upper_bound; [apply B_pos|]. unfold B.
    rewrite <- pow2_split by lia. replace (15 - root + root) with 15 by lia. rewrite <- Hcomplete. apply S_lt; lia.
  Qed.

  Lemma pp_cc : forall j, m <= j < N -> pp j = cc j / 2 ^ (Lf j - root).
  Proof.
    intros j Hj. destruct m_spec as (A & _ & D). pose proof (D j Hj). pose proof (HL j ltac:(lia)).
    unfold pp. rewrite (cc_S j) by lia. unfold B.
    replace (2 ^ (15 - root)) with (2 ^ (Lf j - root) * 2 ^ (15 - Lf j)) by (rewrite <- pow2_split by lia; f_equal; lia).
    rewrite Z.div_mul_cancel_r; [reflexivity | apply Z.pow_nonzero; lia | apply Z.pow_nonzero; lia].
  Qed.

  Lemma hf_low : forall j, m <= j < N -> hf j mod 2 ^ root = brv (Z.to_nat root) (pp j).
  Proof.
    intros j Hj. destruct m_spec as (A & _ & D). pose proof (D j Hj). pose proof (HL j ltac:(lia)).
    pose proof (cc_range j ltac:(lia)).
    unfold hf. rewrite pp_cc by exact Hj.
    replace (2 ^ root) with (2 ^ Z.of_nat (Z.to_nat root)) by (f_equal; lia).
    rewrite brv_mod_pow2 by lia. f_equal. f_equal. f_equal. lia.
  Qed.


  Lemma pp_step : forall j, m <= j -> j + 1 < N ->
    (pp (j + 1) = pp j /\ SK (j + 1) < (pp j + 1) * B) \/ (pp (j + 1) = pp j + 1 /\ SK (j + 1) = (pp j + 1) * B).
  Proof.
    intros j Hj HjN. destruct m_spec as (A & _ & D). pose proof (D j ltac:(lia)) as Dj. pose proof (HL j ltac:(lia)) as HLj.
    pose proof (cc_range j ltac:(lia)) as Rc.
    set (g := 2 ^ (15 - Lf j)). set (q := 2 ^ (Lf j - root)).
    assert (Hg : 0 < g) by (unfold g; apply pow2_pos; lia).
    assert (Hq : 0 < q) by (unfold q; apply pow2_pos; lia).
    assert (HB : B = q * g) by (unfold B, q, g; rewrite <- pow2_split by lia; f_equal; lia).
    pose proof (cc_S j ltac:(lia)) as E0. fold g in E0.
    pose proof (S_step j ltac:(lia)) as St. fold g in St.
    assert (P0 : pp j = cc j / q).
    { unfold pp. rewrite E0, HB. rewrite Z.div_mul_cancel_r by lia. reflexivity. }
    assert (P1 : pp (j + 1) = (cc j + 1) / q).
    { unfold pp. rewrite St, E0, HB. replace (cc j * g + g) with ((cc j + 1) * g) by lia.
      rewrite Z.div_mul_cancel_r by lia. reflexivity. }
    pose proof (Z.div_mod (cc j) q ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (cc j) q Hq) as MB.
    set (u := cc j / q) in *. set (v := cc j mod q) in *.
    destruct (Z_lt_le_dec (v + 1) q).
    - left. assert (E : (cc j + 1) / q = u).
      { symmetry. apply Z.div_unique with (r := v + 1); [left; lia | lia]. }
      rewrite P1, P0, E. split; [reflexivity|]. rewrite St, E0, HB. nia.
    - right. assert (E : (cc j + 1) / q = u + 1).
      { symmetry. apply Z.div_unique with (r := 0); [left; lia | lia]. }
      rewrite P1, P0, E. split; [reflexivity|]. rewrite St, E0, HB. nia.
  Qed.

  Lemma pp_last : m < N -> pp (N - 1) = 2 ^ root - 1.
  Proof.
    intros HmN. destruct m_spec as (A & _ & D). pose proof (D (N - 1) ltac:(lia)) as Dj. pose proof (HL (N - 1) ltac:(lia)) as HLj.
    pose proof (S_step (N - 1) ltac:(lia)) as St. replace (N - 1 + 1) with N in St by lia. rewrite Hcomplete in St.
    set (g := 2 ^ (15 - Lf (N - 1))) in *.
    assert (Hg : 0 < g) by (unfold g; apply pow2_pos; lia).
    assert (HgB : g <= B) by (unfold g, B; apply pow2_le; lia).
    assert (P : 2 ^ 15 = 2 ^ root * B) by (unfold B; rewrite <- pow2_split by lia; f_equal; lia).
    pose proof B_pos.
    unfold pp. symmetry. apply Z.div_unique with (r := B - g); [left; lia | nia].
  Qed.

  Definition is_block (a e : Z) : Prop :=
    m <= a < e /\ e <= N /\ SK a = pp a * B /\ (forall k, a <= k < e -> pp k = pp a) /\ SK e = (pp a + 1) * B.

  Section Block.
    Variables a e : Z.
    Hypothesis HB : is_block a e.

    Definition D : Z := Lf (e - 1) - root.
    Definition dsub (k : Z) : Z := Lf k - root.

    Lemma D_range : 1 <= D <= 15 - root.
    Proof. destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. destruct m_spec as (A & _ & Dm). pose proof (Dm (e - 1) ltac:(lia)). pose proof (HL (e - 1) ltac:(lia)). unfold D. lia. Qed.
    Lemma dsub_range : forall k, a <= k < e -> 1 <= dsub k <= D.
    Proof.
      intros k Hk. destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. destruct m_spec as (A & _ & Dm). pose proof (Dm k ltac:(lia)).
      pose proof (Hsorted k (e - 1) ltac:(lia) ltac:(lia)). unfold dsub, D. lia.
    Qed.
    Lemma dsub_mono : forall k k', a <= k <= k' -> k' < e -> dsub k <= dsub k'.
    Proof. intros. unfold dsub. destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. pose proof (Hsorted k k' ltac:(lia) ltac:(lia)). lia. Qed.

    Lemma T_sub : forall k, a <= k <= e -> SK k - SK a = T dsub a D k * 2 ^ (15 - root - D).
    Proof.
      intros k Hk. destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. pose proof D_range as DR.
      unfold SK, T. rewrite (sumZ_split _ 0 a k) by lia.
      replace (sumZ (fun k0 : Z => 2 ^ (15 - Lf k0)) 0 a + sumZ (fun k0 : Z => 2 ^ (15 - Lf k0)) a k - sumZ (fun k0 : Z => 2 ^ (15 - Lf k0)) 0 a)
        with (sumZ (fun k0 : Z => 2 ^ (15 - Lf k0)) a k) by lia.
      rewrite (Z.mul_comm _ (2 ^ (15 - root - D))), <- sumZ_scale. apply sumZ_ext. intros j Hj.
      pose proof (dsub_range j ltac:(lia)). unfold dsub in *.
      rewrite <- pow2_split by lia. f_equal. lia.
    Qed.

    Lemma T_sub_full : T dsub a D e = 2 ^ D.
    Proof.
      destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. pose proof D_range as DR.
      pose proof (T_sub e ltac:(lia)) as E. rewrite H5, H3 in E.
      replace ((pp a + 1) * B - pp a * B) with B in E by lia. unfold B in E.
      replace (2 ^ (15 - root)) with (2 ^ D * 2 ^ (15 - root - D)) in E by (rewrite <- pow2_split by lia; f_equal; lia).
      pose proof (pow2_pos (15 - root - D) ltac:(lia)). nia.
    Qed.
    Lemma T_sub_bound : forall j, a <= j <= e -> T dsub a D j <= 2 ^ D.
    Proof. intros j Hj. rewrite <- T_sub_full. apply T_mono. lia. Qed.

    Lemma cw_sub : forall k, a <= k < e -> cw dsub a D k = cc k mod 2 ^ (Lf k - root).
    Proof.
      intros k Hk. destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. pose proof D_range as DR. pose proof (dsub_range k Hk) as dR.
      destruct m_spec as (A & _ & Dm). pose proof (HL k ltac:(lia)) as HLk. pose proof (Dm k ltac:(lia)) as Dk.
      assert (dR' : 1 <= Lf k - root <= D) by exact dR.
      unfold cw. pose proof (T_sub k ltac:(lia)) as E.
      rewrite (cc_S k) in E by lia. rewrite H3 in E. rewrite <- (H4 k Hk) in E. rewrite (pp_cc k) in E by lia.
      set (q := 2 ^ (Lf k - root)) in *. set (g := 2 ^ (15 - Lf k)) in *.
      assert (Hq : 0 < q) by (unfold q; apply pow2_pos; lia). assert (Hg : 0 < g) by (unfold g; apply pow2_pos; lia).
      assert (HBq : B = q * g) by (unfold B, q, g; rewrite <- pow2_split by lia; f_equal; lia). rewrite HBq in E.
      assert (Hgs : g = 2 ^ (D - dsub k) * 2 ^ (15 - root - D)) by (unfold g, dsub; rewrite <- pow2_split by lia; f_equal; lia).
      pose proof (pow2_pos (15 - root - D) ltac:(lia)) as P1. pose proof (pow2_pos (D - dsub k) ltac:(lia)) as P2.
      pose proof (Z.div_mod (cc k) q ltac:(lia)) as DM. pose proof (Z.mod_pos_bound (cc k) q Hq) as MBd.
      assert (E2 : T dsub a D k = (cc k mod q) * 2 ^ (D - dsub k)) by nia.
      rewrite E2. apply Z.div_mul. lia.
    Qed.

    Lemma hf_high : forall k, a <= k < e -> hf k / 2 ^ root = brv (Z.to_nat (dsub k)) (cw dsub a D k).
    Proof.
      intros k Hk. destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. destruct m_spec as (A & _ & Dm).
      pose proof (Dm k ltac:(lia)). pose proof (HL k ltac:(lia)). pose proof (cc_range k ltac:(lia)).
      rewrite cw_sub by exact Hk. unfold hf, dsub.
      replace (2 ^ root) with (2 ^ Z.of_nat (Z.to_nat root)) by (f_equal; lia).
      rewrite (brv_shiftr (Z.to_nat (Lf k)) (Z.to_nat root)) by lia.
      replace (Z.to_nat (Lf k) - Z.to_nat root)%nat with (Z.to_nat (Lf k - root)) by lia.
      f_equal. f_equal. f_equal. lia.
    Qed.

    Lemma sub_fill_cover : forall j x, a <= j <= e -> 0 <= x < 2 ^ D -> brv (Z.to_nat D) x < T dsub a D j ->
      exists k, a <= k < j /\ x mod 2 ^ dsub k = hf k / 2 ^ root.
    Proof.
      intros j x Hj Hx Hlt. pose proof D_range.
      destruct (tile_cover dsub a j D ltac:(lia) ltac:(lia)
                  ltac:(intros k Hk; pose proof (dsub_range k ltac:(lia)); lia)
                  ltac:(intros k k' Q1 Q2; apply dsub_mono; lia) (T_sub_bound j Hj) x Hx Hlt) as (k & Hk & E).
      exists k. split; [exact Hk|]. rewrite hf_high by lia. exact E.
    Qed.
  End Block.


  Definition remf (a l : Z) : Z := sumZ (fun k => if Lf k =? l then 1 else 0) a N.
  Definition k1 (a v : Z) : Z := findZ (fun k => v <=? Lf k) a N.

  Lemma k1_spec : forall a v, 0 <= a <= N ->
    a <= k1 a v <= N /\ (forall k, a <= k < k1 a v -> Lf k < v) /\ (forall k, k1 a v <= k < N -> v <= Lf k).
  Proof.
    intros a v Ha. unfold k1. destruct (findZ_spec (fun k => v <=? Lf k) a N ltac:(lia)) as (A & B2 & C).
    split; [exact A|]. split.
    - intros k Hk. pose proof (C k Hk) as E. apply Z.leb_gt in E. exact E.
    - intros k Hk. destruct (Z_lt_le_dec (findZ (fun k0 : Z => v <=? Lf k0) a N) N).
      + pose proof (B2 l) as E. apply Z.leb_le in E. pose proof (Hsorted (findZ (fun k0 : Z => v <=? Lf k0) a N) k ltac:(lia) ltac:(lia)). lia.
      + lia.
  Qed.

  Lemma k1_mono : forall a v v', 0 <= a <= N -> v <= v' -> k1 a v <= k1 a v'.
  Proof.
    intros a v v' Ha Hv. destruct (k1_spec a v Ha) as (A & B2 & C). destruct (k1_spec a v' Ha) as (A' & B' & C').
    destruct (Z_lt_le_dec (k1 a v') (k1 a v)); [|lia].
    exfalso. pose proof (B2 (k1 a v') ltac:(lia)). destruct (Z_lt_le_dec (k1 a v') N).
    - pose proof (C' (k1 a v') ltac:(lia)). lia.
    - lia.
  Qed.

  Lemma remf_k1 : forall a v, 0 <= a <= N -> remf a v = k1 a (v + 1) - k1 a v.
  Proof.
    intros a v Ha. destruct (k1_spec a v Ha) as (A & B2 & C). destruct (k1_spec a (v + 1) Ha) as (A' & B' & C').
    pose proof (k1_mono a v (v + 1) Ha ltac:(lia)) as M.
    unfold remf. rewrite (sumZ_split _ a (k1 a v) N) by lia. rewrite (sumZ_split _ (k1 a v) (k1 a (v + 1)) N) by lia.
    rewrite (sumZ_ext _ (fun _ => 0) a (k1 a v)) by (intros j Hj; pose proof (B2 j Hj); destruct (Z.eqb_spec (Lf j) v); lia).
    rewrite (sumZ_ext _ (fun _ => 1) (k1 a v) (k1 a (v + 1))) by (intros j Hj; pose proof (C j ltac:(lia)); pose proof (B' j ltac:(lia)); destruct (Z.eqb_spec (Lf j) v); lia).
    rewrite (sumZ_ext _ (fun _ => 0) (k1 a (v + 1)) N) by (intros j Hj; pose proof (C' j Hj); destruct (Z.eqb_spec (Lf j) v); lia).
    rewrite !sumZ_zero.
    assert (ONE : forall lo hi, lo <= hi -> sumZ (fun _ => 1) lo hi = hi - lo).
    { intros lo hi Hlh. unfold sumZ. remember (Z.to_nat (hi - lo)) as n eqn:Hn. assert (hi - lo = Z.of_nat n) as -> by lia.
      clear. induction n; cbn [sumN]; lia. }
    rewrite ONE by lia. lia.
  Qed.

  Lemma SK_k1_diff : forall a v, 0 <= a <= N -> SK (k1 a (v + 1)) - SK (k1 a v) = (k1 a (v + 1) - k1 a v) * 2 ^ (15 - v).
  Proof.
    intros a v Ha. destruct (k1_spec a v Ha) as (A & B2 & C). destruct (k1_spec a (v + 1) Ha) as (A' & B' & C').
    pose proof (k1_mono a v (v + 1) Ha ltac:(lia)) as M.
    unfold SK, T. rewrite (sumZ_split _ 0 (k1 a v) (k1 a (v + 1))) by lia.
    rewrite (sumZ_ext _ (fun _ => 2 ^ (15 - v)) (k1 a v) (k1 a (v + 1))) by (intros j Hj; pose proof (C j ltac:(lia)); pose proof (B' j ltac:(lia)); f_equal; lia).
    assert (CST : forall c lo hi, lo <= hi -> sumZ (fun _ => c) lo hi = (hi - lo) * c).
    { intros c lo hi Hlh. unfold sumZ. remember (Z.to_nat (hi - lo)) as n eqn:Hn. assert (hi - lo = Z.of_nat n) as -> by lia.
      clear. induction n; cbn [sumN]; lia. }
    rewrite CST by lia. lia.
  Qed.

  Lemma remf_pos_self : forall a, 0 <= a < N -> 1 <= remf a (Lf a).
  Proof.
    intros a Ha. unfold remf. rewrite (sumZ_split _ a (a + 1) N) by lia.
    rewrite (sumZ_snoc _ a a), (sumZ_nil _ a a) by lia. cbv beta. rewrite Z.eqb_refl.
    pose proof (sumZ_nonneg (fun k : Z => if Lf k =? Lf a then 1 else 0) (a + 1) N ltac:(intros j Hj; cbv beta; destruct (Lf j =? Lf a); lia)). lia.
  Qed.
  Lemma remf_step : forall a l, 0 <= a < N -> remf (a + 1) l = remf a l - (if Lf a =? l then 1 else 0).
  Proof.
    intros a l Ha. unfold remf. rewrite (sumZ_split _ a (a + 1) N) by lia. rewrite (sumZ_snoc _ a a), (sumZ_nil _ a a) by lia. cbv beta. lia.
  Qed.
  Lemma remf_nonneg : forall a l, 0 <= remf a l.
  Proof. intros a l. unfold remf. apply sumZ_nonneg. intros j Hj; cbv beta; destruct (Lf j =? l); lia. Qed.
  Lemma remf_N : forall l, remf N l = 0.
  Proof. intros. unfold remf. apply sumZ_nil. lia. Qed.
  Lemma remf_le : forall a l, 0 <= a <= N -> remf a l <= N - a.
  Proof.
    intros a l Ha. unfold remf.
    pose proof (sumZ_mono (fun k : Z => if Lf k =? l then 1 else 0) (fun _ => 1) a N ltac:(intros j Hj; cbv beta; destruct (Lf j =? l); lia)).
    assert (CST : forall lo hi, lo <= hi -> sumZ (fun _ => 1) lo hi = (hi - lo)).
    { intros lo hi Hlh. unfold sumZ. remember (Z.to_nat (hi - lo)) as n eqn:Hn. assert (hi - lo = Z.of_nat n) as -> by lia.
      clear. induction n; cbn [sumN]; lia. }
    rewrite CST in H by lia. lia.
  Qed.
  Lemma remf_zero_next : forall a, 0 <= a -> a + 1 < N -> remf (a + 1) (Lf a) = 0 -> Lf a < Lf (a + 1).
  Proof.
    intros a Ha HaN Hz. pose proof (Hsorted a (a + 1) ltac:(lia) ltac:(lia)).
    destruct (Z.eq_dec (Lf a) (Lf (a + 1))); [|lia]. exfalso.
    pose proof (remf_pos_self (a + 1) ltac:(lia)). rewrite <- e in *. lia.
  Qed.
  Lemma remf_pos_next : forall a, 0 <= a -> a + 1 < N -> remf (a + 1) (Lf a) <> 0 -> Lf (a + 1) = Lf a.
  Proof.
    intros a Ha HaN Hz. pose proof (Hsorted a (a + 1) ltac:(lia) ltac:(lia)).
    destruct (Z.eq_dec (Lf (a + 1)) (Lf a)); [lia|]. exfalso. apply Hz.
    unfold remf. rewrite (sumZ_ext _ (fun _ => 0)); [apply sumZ_zero|].
    intros j Hj. pose proof (Hsorted (a + 1) j ltac:(lia) ltac:(lia)). destruct (Z.eqb_spec (Lf j) (Lf a)); lia.
  Qed.

  Section Subsz.
    Variables a e : Z.
    Hypothesis HB : is_block a e.
    Variable count : arr.
    Hypothesis Hcount : forall l, 1 <= l <= 15 -> arr_get count l = remf a l.
    Variable max : Z.
    Hypothesis Hmax : max = Lf (N - 1).

    Let Dd := D e.

    Definition subsz_body (cl : Z * Z) : bool * (Z * Z) :=
      let '(curr, lft) := cl in
      if wrap32 (curr + root) <? max then
        let lft := lft - arr_get count (wrap32 (curr + root)) in
        if lft <=? 0 then (false, (curr, lft)) else (true, (wrap32 (curr + 1), Z.shiftl lft 1))
      else (false, (curr, lft)).

    Lemma subsz_eq : it_subtable_curr count (Lf a) root max =
      fst (loopZ 16 subsz_body (wrap32 (Lf a - root), swrap32 (Z.shiftl 1 (wrap32 (Lf a - root))))).
    Proof. reflexivity. Qed.

    Lemma subsz_loop : forall (n : nat) c lft,
      Lf a - root <= c <= Dd -> Z.of_nat n >= Dd - c + 1 ->
      lft * 2 ^ (15 - root - c) = SK e - SK (k1 a (root + c)) ->
      fst (loopZ (Z.of_nat n) subsz_body (c, lft)) = Dd.
    Proof.
      induction n as [|n IH]; intros c lft Hc Hn Hl; [lia|].
      destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. destruct m_spec as (_ & _ & Dm).
      pose proof (D_range a e HB) as DR. unfold Dd in *.
      pose proof (Dm a ltac:(lia)) as Da. pose proof (HL (e - 1) ltac:(lia)) as HLe.
      assert (HDe : D e = Lf (e - 1) - root) by reflexivity.
      rewrite loopZ_step by lia. unfold subsz_body at 1.
      rewrite (wrap32_id (c + root)) by lia.
      destruct (Z.ltb_spec (c + root) max).
      - rewrite Hcount by lia.
        destruct (k1_spec a (root + c) ltac:(lia)) as (K1 & K2 & K3).
        destruct (k1_spec a (root + c + 1) ltac:(lia)) as (K1' & K2' & K3').
        pose proof (remf_k1 a (root + c) ltac:(lia)) as RK. replace (c + root) with (root + c) by lia. rewrite RK.
        pose proof (SK_k1_diff a (root + c) ltac:(lia)) as SD.
        pose proof (pow2_pos (15 - root - c) ltac:(lia)) as Pu.
        replace (2 ^ (15 - (root + c))) with (2 ^ (15 - root - c)) in SD by (f_equal; lia).
        set (u := 2 ^ (15 - root - c)) in *.
        set (lft' := lft - (k1 a (root + c + 1) - k1 a (root + c))).
        assert (Hl' : lft' * u = SK e - SK (k1 a (root + c + 1))) by (unfold lft'; nia).
        destruct (Z.leb_spec lft' 0).
        +
          cbn [fst].
          destruct (Z_lt_le_dec c (Lf (e - 1) - root)); [|lia]. exfalso.
          assert (k1 a (root + c + 1) <= e - 1).
          { destruct (Z_lt_le_dec (e - 1) (k1 a (root + c + 1))); [|lia]. pose proof (K2' (e - 1) ltac:(lia)). lia. }
          pose proof (S_lt (k1 a (root + c + 1)) e ltac:(lia) ltac:(lia)). nia.
        +
          replace (Z.of_nat (S n) - 1) with (Z.of_nat n) by lia.
          assert (Hc1 : c + 1 <= Lf (e - 1) - root).
          { destruct (Z_lt_le_dec c (Lf (e - 1) - root)); [lia|]. exfalso.
            assert (e <= k1 a (root + c + 1)).
            { destruct (Z_lt_le_dec (k1 a (root + c + 1)) e); [|lia].
              pose proof (K3' (k1 a (root + c + 1)) ltac:(lia)). pose proof (Hsorted (k1 a (root + c + 1)) (e - 1) ltac:(lia) ltac:(lia)). lia. }
            pose proof (S_mono e (k1 a (root + c + 1)) ltac:(lia)). nia. }
          rewrite (wrap32_id (c + 1)) by lia.
          apply IH; [lia|lia|].
          rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
          replace (root + (c + 1)) with (root + c + 1) by lia. rewrite <- Hl'.
          unfold u. replace (15 - root - c) with (Z.succ (15 - root - (c + 1))) by lia. rewrite Z.pow_succ_r by lia. lia.
      - cbn [fst]. pose proof (Hsorted (e - 1) (N - 1) ltac:(lia) ltac:(lia)). lia.
    Qed.

    Lemma subsz_spec : it_subtable_curr count (Lf a) root max = D e.
    Proof.
      rewrite subsz_eq. destruct HB as (H1 & H2 & H3 & H4 & H5). pose proof (proj1 m_spec) as Am. destruct m_spec as (_ & _ & Dm).
      pose proof (Dm a ltac:(lia)) as Da. pose proof (HL a ltac:(lia)) as HLa. pose proof (D_range a e HB) as DR.
      pose proof (dsub_range a e HB a ltac:(lia)) as Ra. unfold dsub in Ra.
      rewrite (wrap32_id (Lf a - root)) by lia.
      assert (P : Z.shiftl 1 (Lf a - root) = 2 ^ (Lf a - root)) by (apply Z.shiftl_1_l).
      rewrite P. rewrite swrap32_id.
      2: { split; [pose proof (pow2_pos (Lf a - root)); lia|]. apply Z.lt_le_trans with (m := 2 ^ 15); [apply Z.pow_lt_mono_r; lia|]. apply Z.pow_le_mono_r; lia. }
      apply (subsz_loop 16); [lia| change (Z.of_nat 16) with 16; lia |].
      destruct (k1_spec a (root + (Lf a - root)) ltac:(lia)) as (K1 & K2 & K3).
      assert (E : k1 a (root + (Lf a - root)) = a).
      { destruct (Z_lt_le_dec a (k1 a (root + (Lf a - root)))); [|lia]. pose proof (K2 a ltac:(lia)). lia. }
      rewrite E, H5, H3. replace ((pp a + 1) * B - pp a * B) with B by lia. unfold B.
      rewrite <- pow2_split by lia. f_equal. lia.
    Qed.
  End Subsz.


  Lemma findZ_unique : forall P lo hi r, lo <= r <= hi ->
    (r < hi -> P r = true) -> (forall k, lo <= k < r -> P k = false) -> findZ P lo hi = r.
  Proof.
    intros P lo hi r Hr HP HQ. destruct (findZ_spec P lo hi ltac:(lia)) as (A & B2 & C).
    destruct (Z.lt_total (findZ P lo hi) r) as [L|[E|G]]; [| exact E |].
    - exfalso. pose proof (HQ (findZ P lo hi) ltac:(lia)) as X. rewrite (B2 ltac:(lia)) in X. discriminate.
    - exfalso. pose proof (C r ltac:(lia)) as X. rewrite (HP ltac:(lia)) in X. discriminate.
  Qed.

  Definition kp (p : Z) : Z := findZ (fun k => p <=? pp k) m N.

  Lemma kp_spec : forall p,
    m <= kp p <= N /\ (forall k, m <= k < kp p -> pp k < p) /\ (forall k, kp p <= k < N -> p <= pp k).
  Proof.
    intros p. destruct m_spec as (A & _ & _). unfold kp.
    destruct (findZ_spec (fun k => p <=? pp k) m N ltac:(lia)) as (R & P & Q).
    split; [exact R|]. split.
    - intros k Hk. pose proof (Q k Hk) as E. apply Z.leb_gt in E. exact E.
    - intros k Hk. destruct (Z_lt_le_dec (findZ (fun k0 => p <=? pp k0) m N) N); [|lia].
      pose proof (P l) as E. apply Z.leb_le in E. pose proof (pp_mono (findZ (fun k0 => p <=? pp k0) m N) k ltac:(lia)). lia.
  Qed.

  Lemma kp_lt_N : forall p, m < N -> p < 2 ^ root -> kp p < N.
  Proof.
    intros p HmN Hp. destruct (kp_spec p) as (R & P & Q).
    destruct (Z_lt_le_dec (kp p) N); [assumption|]. exfalso.
    pose proof (P (N - 1) ltac:(lia)). rewrite pp_last in H by exact HmN. lia.
  Qed.

  Lemma kp_mono : forall p p', p <= p' -> kp p <= kp p'.
  Proof.
    intros p p' Hp. destruct (kp_spec p) as (R & P & Q). destruct (kp_spec p') as (R' & P' & Q').
    destruct (Z_lt_le_dec (kp p') (kp p)); [|lia]. exfalso.
    pose proof (P (kp p') ltac:(lia)). destruct (Z_lt_le_dec (kp p') N).
    - pose proof (Q' (kp p') ltac:(lia)). lia.
    - lia.
  Qed.

  Lemma kp_start : forall p, pp m <= p -> kp p < N -> pp (kp p) = p /\ SK (kp p) = p * B.
  Proof.
    intros p Hp HkN. destruct m_spec as (A & _ & _). destruct (kp_spec p) as (R & P & Q).
    pose proof (Q (kp p) ltac:(lia)) as GE.
    destruct (Z.eq_dec (kp p) m) as [E|E].
    - rewrite E in *. assert (pp m = p) as <- by lia. split; [reflexivity | apply pp_m].
    - pose proof (P (kp p - 1) ltac:(lia)) as LT.
      destruct (pp_step (kp p - 1) ltac:(lia) ltac:(lia)) as [[X _]|[X Y]];
        replace (kp p - 1 + 1) with (kp p) in * by lia.
      + exfalso. lia.
      + assert (pp (kp p) = p) as EQ by lia. split; [exact EQ|]. rewrite Y. f_equal. lia.
  Qed.

  Lemma kp_block : forall p, pp m <= p < 2 ^ root -> m < N -> is_block (kp p) (kp (p + 1)).
  Proof.
    intros p Hp HmN. destruct m_spec as (A & _ & _).
    pose proof (kp_lt_N p HmN ltac:(lia)) as K1.
    destruct (kp_start p ltac:(lia) K1) as [PP SS].
    destruct (kp_spec p) as (R & P & Q). destruct (kp_spec (p + 1)) as (R' & P' & Q').
    pose proof (kp_mono p (p + 1) ltac:(lia)) as M.
    assert (SAME : forall k, kp p <= k < kp (p + 1) -> pp k = p).
    { intros k Hk. pose proof (Q k ltac:(lia)). pose proof (P' k ltac:(lia)). lia. }
    assert (LT : kp p < kp (p + 1)).
    { destruct (Z_lt_le_dec (kp p) (kp (p + 1))); [assumption|]. exfalso.
      destruct (Z_lt_le_dec (kp (p + 1)) N).
      - pose proof (Q' (kp p) ltac:(lia)). lia.
      - lia. }
    unfold is_block. rewrite PP. split; [lia|]. split; [lia|]. split; [exact SS|]. split; [exact SAME|].
    destruct (Z_lt_le_dec (kp (p + 1)) N) as [L2|G2].
    - destruct (kp_start (p + 1) ltac:(lia) L2) as [_ S2]. exact S2.
    - assert (kp (p + 1) = N) as -> by lia. rewrite Hcomplete.
      pose proof (P' (N - 1) ltac:(lia)) as X. rewrite pp_last in X by exact HmN.
      assert (p = 2 ^ root - 1) as -> by lia. replace (2 ^ root - 1 + 1) with (2 ^ root) by lia.
      unfold B. rewrite <- pow2_split by lia. f_equal. lia.
  Qed.

  Lemma kp_of_pp : forall j, m <= j < N -> kp (pp j) <= j < kp (pp j + 1).
  Proof.
    intros j Hj. destruct (kp_spec (pp j)) as (R & P & Q). destruct (kp_spec (pp j + 1)) as (R' & P' & Q').
    split.
    - destruct (Z_lt_le_dec j (kp (pp j))); [|lia]. exfalso. pose proof (P j ltac:(lia)). lia.
    - destruct (Z_lt_le_dec j (kp (pp j + 1))); [assumption|]. exfalso. pose proof (Q' j ltac:(lia)). lia.
  Qed.

  Definition Dp (p : Z) : Z := D (kp (p + 1)).

  Lemma Dp_range : forall p, pp m <= p < 2 ^ root -> m < N -> 1 <= Dp p <= 15 - root.
  Proof. intros p Hp HmN. unfold Dp. apply (D_range (kp p)). apply kp_block; assumption. Qed.

  Definition SB (p : Z) : Z := sumZ (fun q => 2 ^ Dp q) (pp m) p.

  Lemma SB_first : SB (pp m) = 0.
  Proof. unfold SB. apply sumZ_nil. lia. Qed.
  Lemma SB_step : forall p, pp m <= p -> SB (p + 1) = SB p + 2 ^ Dp p.
  Proof. intros p Hp. unfold SB. rewrite (sumZ_snoc (fun q => 2 ^ Dp q) (pp m) p) by lia. reflexivity. Qed.
  Lemma SB_nonneg : forall p, 0 <= SB p.
  Proof. intros p. unfold SB. apply sumZ_nonneg. intros q Hq. cbv beta. apply Z.pow_nonneg. lia. Qed.
  Lemma SB_mono : forall p p', pp m <= p <= p' -> SB p <= SB p'.
  Proof.
    intros p p' Hp. unfold SB. rewrite (sumZ_split (fun q => 2 ^ Dp q) (pp m) p p') by lia.
    pose proof (sumZ_nonneg (fun q => 2 ^ Dp q) p p' ltac:(intros q Hq; cbv beta; apply Z.pow_nonneg; lia)). lia.
  Qed.
  Lemma SB_bound : forall p, pp m <= p <= 2 ^ root -> m < N -> SB p <= (p - pp m) * B.
  Proof.
    intros p Hp HmN. unfold SB.
    pose proof (sumZ_mono (fun q => 2 ^ Dp q) (fun _ => B) (pp m) p
                  ltac:(intros q Hq; cbv beta; pose proof (Dp_range q ltac:(lia) HmN); unfold B; apply pow2_le; lia)) as M.
    assert (CST : forall c lo hi, lo <= hi -> sumZ (fun _ => c) lo hi = (hi - lo) * c).
    { intros c lo hi Hlh. unfold sumZ. remember (Z.to_nat (hi - lo)) as n eqn:Hn. assert (hi - lo = Z.of_nat n) as -> by lia.
      clear. induction n; cbn [sumN]; lia. }
    rewrite CST in M by lia. lia.
  Qed.
End Canon.
End ItCovMath.
