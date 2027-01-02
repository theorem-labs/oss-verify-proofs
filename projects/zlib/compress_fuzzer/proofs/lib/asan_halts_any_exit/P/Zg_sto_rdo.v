(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 5 lemmas that no proof uses are taken out; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_tr_kit Z_adler32
     Zg_adler32_iface Zg_defl_iface Zg_sto_model Zg_sto_kit Zg_sto_copy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel ZChkAdl AdlerModel
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma arr_get_of_list_nth' : forall l i, 0 <= i -> arr_get (arr_of_list l) i = nth (Z.to_nat i) l 0.
Proof.
  intros l i Hi. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd l _ 0 i 0).
  unfold arr_inb. rewrite arr_len_make, arr_get_make. rewrite Z.sub_0_r.
  destruct (Z.ltb_spec i (0 + zlength l)).
  - destruct (Z.leb_spec 0 i); [|lia]. destruct (Z.ltb_spec i (zlength l)); [|lia]. reflexivity.
  - cbn [andb]. rewrite Bool.andb_false_r. symmetry. apply nth_overflow. unfold zlength in *. lia.
Qed.

Lemma arr_slice_of_list : forall l i n, 0 <= i -> 0 <= n -> i + n <= zlength l ->
  arr_slice (arr_of_list l) i n = firstn (Z.to_nat n) (skipn (Z.to_nat i) l).
Proof.
  intros l i n Hi Hn Hin. unfold zlength in Hin. apply (nth_ext _ _ 0 0).
  - rewrite arr_slice_length', length_firstn, length_skipn. lia.
  - intros k Hk. rewrite arr_slice_length' in Hk. unfold arr_slice. rewrite arr_slice_nat_nth by exact Hk.
    rewrite arr_get_of_list_nth' by lia. rewrite nth_firstn, nth_skipn. replace (k <? Z.to_nat n)%nat with true by (symmetry; apply Nat.ltb_lt; exact Hk).
    f_equal. lia.
Qed.

Ltac set_x12 v E :=
  lazymatch goal with
  | |- evt ?sg ?Q (MS (TNode ?Lt None (TNode (TNode ?A ?o4 (TNode ?B (Some ?old) ?C)) ?o2 ?D)) ?F ?pc ?fc ?rv ?m ?rom) =>
      replace (MS (TNode Lt None (TNode (TNode A o4 (TNode B (Some old) C)) o2 D)) F pc fc rv m rom)
         with (MS (TNode Lt None (TNode (TNode A o4 (TNode B (Some v) C)) o2 D)) F pc fc rv m rom) by (rewrite E; reflexivity)
  end.

Section RDO.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.
Hypothesis HADL : adler32_stmt.

Definition KLATCH (Q : machine_state -> Prop) (last : Z) (X6 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y27 y28 y29 y30 y31 : word) (m' : mem),
    STOINV L flush ai0 1 rest0 lo r me X6 m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz last) y19 y20 y21 y22 y27 y28 y29 y30 y31)
                    F (wz Z_STO_LATCH) fc None m' (seg_rom psegs)).

Variables (Q : machine_state -> Prop) (last : Z) (X5 : deflate_state) (n : Z).
Hypothesis TIE : din_tie inp X5.
Hypothesis HV5 : so_inv X5.
Hypothesis WRAP : ds_wrap X5 <> 2.
Hypothesis RWR : 0 <= ds_wrap X5 <= 2.
Hypothesis RAD : 1 <= ds_wrap X5 -> 0 <= cs_adler (ds_strm X5) < 2^64.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X5) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X5) < 2^31.
Hypothesis RNI : 0 <= cs_next_in (ds_strm X5).
Hypothesis RINL : cs_next_in (ds_strm X5) + cs_avail_in (ds_strm X5) <= zlength inp.
Hypothesis RTI : 0 <= cs_total_in (ds_strm X5) < 2^64.
Hypothesis RN : n = 0 \/ (0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5)).
Hypothesis RM6 : Box (length (cs_out_rev (ds_strm (st_rdo X5 n))) <= length rest0)%nat.
Hypothesis KL : KLATCH Q last (st_rdo X5 n).

End RDO.
