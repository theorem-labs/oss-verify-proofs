(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: the proof of stc_ok_b_true gives the computed value to the kernel once, by a VM
   cast at Qed, instead of computing it twice. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Arith.v, SHA-256
   71568d686ad8e5b970dbee42dd26c3bc4637047913e2aa223ccc1a4111555ae3 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_Cnt.v, SHA-256
   ce77b22e4b8bce868f1e6635d60fe6447f8677f4b76c34be185f22e96a94b8c5 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/LB_Tables.v, SHA-256
   ac9548182b978414d60b48d3b10bbb1796dfa5d67bce9a51bf77a352fb59633f; 3 files joined in one, each a module with its old
   name; the items that hold data of asan_agrees_alloc_forced_only/Spec/MI_Arith.v; the target's name and the library's
   path; the items that hold data of asan_agrees_alloc_forced_only/Spec/LB_Tables.v; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/MI_CntAnd2More.v, SHA-256
   a37c6e123cc5818a9f590479dcbd41514cee443a30f85d05edc1ef2375f36aa0; with the module paths of this target. *)
(* 3 modules, each named after the file that it was; other files name them MI_CntAnd2More.<module>: MI_Arith_data,
   MI_Cnt, LB_Tables_data. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List Bool.Bool micromega.Lia ZArith.ZArith NArith.NArith
  Lists.List Bool.Bool micromega.Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocAnd3More
  Malloc_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MI_Cnt_general.

Module MI_Arith_data.
(* 1 module: data of the program that stood in MallocAnd3More.MI_Arith (MI_Arith). *)

Module MI_Arith.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Malloc_data.Malloc MallocAnd3More.Malloc.
Unset Lia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Lemma size_class_bound sc : 0 <= sc < 48 -> 1 <= size_class sc <= 8191.
Proof.
  intros H. unfold size_class.
  apply (Forall_forall (fun x => 1 <= x <= 8191) size_classes); [apply MallocAnd3More.MI_Arith.size_classes_bounds|].
  apply nth_In. rewrite MallocAnd3More.MI_Arith.size_classes_length. lia.
Qed.
End MI_Arith.
End MI_Arith_data.

Module MI_Cnt.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia.
Import MI_Arith_data.MI_Arith.
Import MallocAnd3More.Malloc MallocAnd3More.MI_Arith.
Unset Lia Cache.
Unset Nia Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(zs_lia_stdlib).
Import MI_Cnt_general.MI_Cnt.


Definition mono_f (a : Z) : bool := forallb (fun b => negb (a <? b) || (size_class a <? size_class b)) (zrange 0 48).
Lemma mono_b_true : forallb mono_f (zrange 0 48) = true. Proof. vm_compute. reflexivity. Qed.

Lemma size_class_lt a b : 0 <= a < 48 -> 0 <= b < 48 -> a < b -> size_class a < size_class b.
Proof.
  intros Ha Hb Hab. pose proof (forallb_zrange mono_f 0 48 a mono_b_true ltac:(lia) ltac:(lia)) as H. unfold mono_f in H.
  pose proof (forallb_zrange _ 0 48 b H ltac:(lia) ltac:(lia)) as H2. cbn beta in H2.
  apply orb_true_iff in H2. destruct H2 as [H2|H2]; [apply negb_true_iff in H2; apply Z.ltb_ge in H2; lia| apply Z.ltb_lt in H2; exact H2].
Qed.
Lemma size_class_le a b : 0 <= a < 48 -> 0 <= b < 48 -> a <= b -> size_class a <= size_class b.
Proof. intros. destruct (Z.eq_dec a b) as [->|]; [lia|]. pose proof (size_class_lt a b). lia. Qed.

Lemma size_to_class_k n : size_to_class n = stc_k (Z.shiftr (n + IB - 1) 4).
Proof. reflexivity. Qed.


Lemma size_to_class_ok n : 0 <= n < MMAP_THRESHOLD ->
  0 <= size_to_class n < 48 /\ n + IB <= UNIT * size_class (size_to_class n).
Proof.
  intros Hn. rewrite size_to_class_k. rewrite Z.shiftr_div_pow2 by lia. unfold IB, UNIT, MMAP_THRESHOLD in *.
  set (k := (n + 4 - 1) / 2 ^ 4).
  assert (Hk : 0 <= k < 8191) by (subst k; change (2 ^ 4) with 16; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hk2 : 16 * k <= n + 3 < 16 * k + 16) by (subst k; change (2 ^ 4) with 16; pose proof (Z.div_mod (n + 4 - 1) 16 ltac:(lia)); pose proof (Z.mod_pos_bound (n + 4 - 1) 16 ltac:(lia)); lia).
  pose proof (forallb_zrange stc_f 0 8191 k stc_ok_b_true ltac:(lia) ltac:(lia)) as H. unfold stc_f in H. cbn zeta in H.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. apply Z.leb_le in H3. lia.
Qed.


Definition cnt0_list (sc : Z) : list Z :=
  let size := UNIT * size_class sc in
  if sc <? 9 then [small_cnt sc 0; small_cnt sc 1; small_cnt sc 2]
  else map (fun c => halve_big 8 c size) (he_list 8 (med_cnt (Z.land sc 3))).

Definition cnt0_of (sc u : Z) : Z :=
  if sc <? 9 then small_cnt_pick sc u
  else halve_big 8%nat (halve_even 8%nat (med_cnt (Z.land sc 3)) u) (UNIT * size_class sc).

Lemma cnt0_in sc u : In (cnt0_of sc u) (cnt0_list sc).
Proof.
  unfold cnt0_of, cnt0_list. destruct (sc <? 9).
  - unfold small_cnt_pick. destruct (negb (u <? 4 * small_cnt sc 0)); [left; reflexivity|].
    destruct (negb (u <? 4 * small_cnt sc 1)); [right; left; reflexivity| right; right; left; reflexivity].
  - apply (in_map (fun c => halve_big 8 c (UNIT * size_class sc))). apply halve_even_in.
Qed.

Definition grp_ok (sc cnt needed : Z) : bool :=
  let size := UNIT * size_class sc in
  let maplen := Z.shiftr needed 12 in
  let last := cnt - 1 in
  let stride := if (last =? 0) && negb (maplen =? 0) then maplen * 4096 - UNIT else size in
  (1 <=? cnt) && (cnt <=? 32) && (needed mod 4096 =? 0) && (4096 <=? needed) && (needed <=? 2 ^ 20)
  && (UNIT + stride * cnt <=? maplen * 4096)
  && ((stride <=? size) || (28 <=? sc))
  && (negb (last =? 0) || (27 <=? sc))
  && (stride * cnt <? 2 ^ 20) && (16 <=? stride) && (stride mod 16 =? 0).

Definition nest_ok (sc cnt : Z) : bool :=
  let size := UNIT * size_class sc in
  let n' := UNIT + cnt * size - IB in
  let j := size_to_class n' in
  (2 <=? cnt) && (cnt <=? 32) && (sc <? j) && (j <=? 23) && (UNIT + cnt * size <=? UNIT * size_class j) && (size * cnt <? 2 ^ 20)
  && (0 <=? n') && (n' + IB <=? 2048).

Definition qmax (sc : Z) : Z := (UNIT * size_class sc + UNIT + 4095) / 4096.

Definition ag_check_sc (sc : Z) : bool :=
  let size := UNIT * size_class sc in
  forallb (fun cnt0 =>
    let cnt1 := bump size cnt0 in
    if PGSZ / 2 <? size * cnt1 + UNIT then
      forallb (fun cnt2 =>
         grp_ok sc cnt2 (round_up_pg (size * cnt2 + UNIT))
         && (negb (cnt2 <=? 7)
             || forallb (fun q => negb ((q * 4096 <? size + UNIT) || (4 <=? q)) || (grp_ok sc 1 (q * 4096) && (28 <=? sc))) (zrange 1 (qmax sc))))
        [cnt1; adj sc size cnt1]
    else nest_ok sc cnt1)
  (cnt0_list sc).

Lemma ag_check_true : forallb ag_check_sc (zrange 0 48) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma grp_ok_sound sc cnt needed : grp_ok sc cnt needed = true ->
  let size := UNIT * size_class sc in
  let maplen := Z.shiftr needed 12 in
  let last := cnt - 1 in
  let stride := if (last =? 0) && negb (maplen =? 0) then maplen * 4096 - UNIT else size in
  1 <= cnt <= 32 /\ needed mod 4096 = 0 /\ 4096 <= needed <= 2 ^ 20 /\ maplen = needed / 4096 /\ 1 <= maplen <= 256
  /\ UNIT + stride * cnt <= maplen * 4096 /\ (stride <= size \/ 28 <= sc) /\ (last = 0 -> 27 <= sc)
  /\ stride * cnt < 2 ^ 20 /\ 16 <= stride /\ stride mod 16 = 0.
Proof.
  unfold grp_ok. intros H. cbn zeta. rewrite Z.shiftr_div_pow2 in * by lia. change (2 ^ 12) with 4096 in *.
  repeat (apply andb_true_iff in H as [H ?]).
  repeat match goal with
  | K : (_ <=? _) = true |- _ => apply Z.leb_le in K
  | K : (_ <? _) = true |- _ => apply Z.ltb_lt in K
  | K : (_ =? _) = true |- _ => apply Z.eqb_eq in K
  | K : (_ || _) = true |- _ => apply orb_true_iff in K
  end.
  assert (1 <= needed / 4096 <= 256) by (split; [apply Z.div_le_lower_bound; lia| apply Z.div_le_upper_bound; lia]).
  repeat split; try assumption; lia.
Qed.

Lemma nest_ok_sound sc cnt : nest_ok sc cnt = true ->
  let size := UNIT * size_class sc in
  let n' := UNIT + cnt * size - IB in
  let j := size_to_class n' in
  2 <= cnt <= 32 /\ sc < j <= 23 /\ UNIT + cnt * size <= UNIT * size_class j /\ size * cnt < 2 ^ 20 /\ 0 <= n' /\ n' + IB <= 2048.
Proof.
  unfold nest_ok. intros H. cbn zeta.
  repeat (apply andb_true_iff in H as [H ?]).
  repeat match goal with
  | K : (_ <=? _) = true |- _ => apply Z.leb_le in K
  | K : (_ <? _) = true |- _ => apply Z.ltb_lt in K
  end. repeat split; assumption.
Qed.

Theorem alloc_group_arith sc req u0 u1 (nosmall : bool) :
  0 <= sc < 48 -> 0 <= req -> req + IB <= UNIT * size_class sc ->
  let size := UNIT * size_class sc in
  let cnt0 := cnt0_of sc u0 in
  let cnt1 := if (cnt0 =? 1) && (size * cnt0 + UNIT <=? PGSZ / 2) then 2 else cnt0 in
  (PGSZ / 2 < size * cnt1 + UNIT ->
     let cnt2 :=
       if (u1 <? 4 * cnt1) && negb nosmall then
         if (Z.land sc 3 =? 1) && (8 * PGSZ <? size * cnt1) then 2
         else if (Z.land sc 3 =? 2) && (4 * PGSZ <? size * cnt1) then 3
         else if (Z.land sc 3 =? 0) && (8 * PGSZ <? size * cnt1) then 3
         else if (Z.land sc 3 =? 0) && (2 * PGSZ <? size * cnt1) then 5
         else cnt1
       else cnt1 in
     let needed := round_up_pg (size * cnt2 + UNIT) in
     let '(cnt3, needed3) :=
       if negb nosmall && (cnt2 <=? 7) then
         let req' := round_up_pg (req + IB + UNIT) in
         if (req' <? size + UNIT) || ((4 * PGSZ <=? req') && (u1 <? 2 * cnt2)) then (1, req') else (cnt2, needed)
       else (cnt2, needed) in
     grp_ok sc cnt3 needed3 = true
     /\ ((cnt3 = 1 /\ needed3 = round_up_pg (req + IB + UNIT) /\ 28 <= sc) \/ (cnt3 = cnt2 /\ needed3 = needed /\ size * cnt2 + UNIT <= needed)))
  /\ (size * cnt1 + UNIT <= PGSZ / 2 -> nest_ok sc cnt1 = true).
Proof.
  intros Hsc Hreq Hfit. cbn zeta.
  pose proof (forallb_zrange ag_check_sc 0 48 sc ag_check_true ltac:(lia) ltac:(lia)) as H. unfold ag_check_sc in H.
  rewrite forallb_forall in H. specialize (H _ (cnt0_in sc u0)). cbn beta in H. fold (bump (UNIT * size_class sc) (cnt0_of sc u0)) in H |- *.
  set (cnt1 := bump (UNIT * size_class sc) (cnt0_of sc u0)) in *. clearbody cnt1.
  split.
  - intros HB. rewrite (proj2 (Z.ltb_lt _ _) HB) in H. rewrite forallb_forall in H.
    set (cnt2 := if (u1 <? 4 * cnt1) && negb nosmall then _ else cnt1).
    assert (Hc2 : In cnt2 [cnt1; adj sc (UNIT * size_class sc) cnt1]).
    { subst cnt2. destruct ((u1 <? 4 * cnt1) && negb nosmall); [right; left; reflexivity| left; reflexivity]. }
    specialize (H _ Hc2). clearbody cnt2. apply andb_true_iff in H as [G1 G2].
    destruct (negb nosmall && (cnt2 <=? 7)) eqn:E7.
    + destruct ((round_up_pg (req + IB + UNIT) <? UNIT * size_class sc + UNIT) || ((4 * PGSZ <=? round_up_pg (req + IB + UNIT)) && (u1 <? 2 * cnt2))) eqn:ER.
      * apply andb_true_iff in E7 as [_ E7]. rewrite E7 in G2. cbn [negb orb] in G2. rewrite forallb_forall in G2.
        destruct (round_up_pg_pages (req + IB + UNIT) ltac:(unfold IB, UNIT; lia)) as (q & Eq & Hq1 & Hq2). rewrite Eq in *.
        assert (Hq : In q (zrange 1 (qmax sc))).
        { apply in_zrange; [unfold qmax, UNIT; apply Z.div_pos; [pose proof (size_class_bound sc Hsc); lia| lia]|].
          split; [lia|]. unfold qmax. unfold IB, UNIT, PGSZ in *.
          assert (q <= (16 * size_class sc + 16 + 4095) / 4096) by (apply Z.div_le_lower_bound; lia). lia. }
        specialize (G2 _ Hq). cbn beta in G2.
        assert (EC : (q * 4096 <? UNIT * size_class sc + UNIT) || (4 <=? q) = true).
        { apply orb_true_iff in ER. apply orb_true_iff. destruct ER as [ER|ER]; [left; exact ER| right].
          apply andb_true_iff in ER as [ER _]. apply Z.leb_le in ER. apply Z.leb_le. unfold PGSZ in ER. lia. }
        rewrite EC in G2. cbn [negb orb] in G2. apply andb_true_iff in G2 as [G2 G28]. apply Z.leb_le in G28.
        split; [exact G2| left; split; [reflexivity| split; [reflexivity| exact G28]]].
      * split; [exact G1| right; split; [reflexivity| split; [reflexivity| apply (proj1 (round_up_pg_spec _))]]].
    + split; [exact G1| right; split; [reflexivity| split; [reflexivity| apply (proj1 (round_up_pg_spec _))]]].
  - intros HN. assert (E : (PGSZ / 2 <? UNIT * size_class sc * cnt1 + UNIT) = false) by (apply Z.ltb_ge; lia).
    rewrite E in H. exact H.
Qed.
End MI_Cnt.

Module LB_Tables_data.
(* 1 module: data of the program that stood in MallocAnd3More.LB_Tables (LB_Tables). *)

Module LB_Tables.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia MallocAnd3More.Malloc.
Unset Lia Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition tab_basic (c : Z) : bool :=
  (16 <=? MallocAnd3More.LB_Tables.S_ c) && (MallocAnd3More.LB_Tables.S_ c <=? 131056) && (8 <=?
    MallocAnd3More.LB_Tables.cmax c) && (MallocAnd3More.LB_Tables.cmax c <=? 32) &&
    (MallocAnd3More.LB_Tables.std_span c <=? MallocAnd3More.LB_Tables.std_len c) && (MallocAnd3More.LB_Tables.std_len c
      <=? MallocAnd3More.LB_Tables.std_span c + 4095)
  && (MallocAnd3More.LB_Tables.std_len c <=? 1048576) && (Z.modulo (MallocAnd3More.LB_Tables.std_len c) PGSZ =? 0).
Lemma tab_basic_ok : forall c, 0 <= c < 48 ->
  16 <= MallocAnd3More.LB_Tables.S_ c <= 131056 /\ 8 <= MallocAnd3More.LB_Tables.cmax c <= 32 /\
    MallocAnd3More.LB_Tables.std_span c <= MallocAnd3More.LB_Tables.std_len c <=
    MallocAnd3More.LB_Tables.std_span c + 4095 /\ MallocAnd3More.LB_Tables.std_len c <= 1048576 /\
      MallocAnd3More.LB_Tables.std_len c mod PGSZ = 0.
Proof. MallocAnd3More.LB_Tables.by_table tab_basic. repeat split; assumption. Qed.
Lemma size_class_pos : forall c, 0 <= c < 48 -> 0 < size_class c.
Proof. intros c Hc. pose proof (tab_basic_ok c Hc). unfold MallocAnd3More.LB_Tables.S_, UNIT in *. lia. Qed.
End LB_Tables.
End LB_Tables_data.
