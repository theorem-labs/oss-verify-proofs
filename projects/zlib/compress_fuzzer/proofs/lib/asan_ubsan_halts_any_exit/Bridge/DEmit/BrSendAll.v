(* SPDX-License-Identifier: MIT *)
(** * Bridge.DEmit.BrSendAll — [send_all_trees], S5 vs RT.

    S5's [FlushBlockModel.send_all_trees_eq] writes the dynamic-tree header
    as [sbs_run] over [sat_calls] (the three counts, then one 3-bit length
    per bit-length code in [bl_order]) followed by the two [send_tree]s;
    RT's [send_all_trees] is the same with [sat_ranks] for the lengths.  The
    proof chains [BrSbs.br_sbs_run] and [BrSendTree.br_send_tree'] twice;
    between them [nbw] (every field the tree relation reads) is unchanged,
    since the bit writer touches only [pending_buf], [pending], [bi_buf],
    [bi_valid].

    As in [BrSendTree], the statement adds [lc <= L_CODES] (RT's [send_go]
    fuel; see [BrScanTree.scan_cex]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require DeflateState Trees TreeModel ScanModel SendModel FlushBlockModel
  RefSendTree4.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Base Trees ZBitsOut.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl S5Fields BrBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrSbs BrSendTree.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Bridge.DEmit Require BrTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_BrSendAll () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=deflate_state00I47Corelib7Numbers7BinNums1Z00C47Corelib4Init5Logic8eq_ind_rC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit5BrSbs2SM4upd4C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z5Trees9send_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState9ds_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bi_validI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes4prod00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface3arrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit9BrSendAll3nbwC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?set_pending_bufK47Corelib4Init9Datatypes4prod01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_ltree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState<set_bi_validC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_ltree_dlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_dtree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS?ds_dyn_dtree_dlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_bl_tree_fcC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_bl_tree_dlC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_bl_countC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS7ds_heapC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS8ds_depthC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_l_max_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_d_max_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS>ds_bl_max_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_heap_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS;ds_heap_maxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_opt_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS=ds_static_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8IRelDefl2DS:ds_matchesC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_static_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState:ds_opt_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState8ds_depthC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_maxC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_heap_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState7ds_heapC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState;ds_bl_countC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState>ds_bl_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_d_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_l_max_codeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=ds_bl_tree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_dtree_fcC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_dlC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState?ds_dyn_ltree_fcK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsPds_dyn_ltree_fc__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsPds_dyn_ltree_dl__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsPds_dyn_dtree_fc__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsPds_dyn_dtree_dl__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsNds_bl_tree_fc__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsNds_bl_tree_dl__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsNds_l_max_code__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsNds_d_max_code__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsOds_bl_max_code__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_bl_count__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_heap__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_heap_len__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_heap_max__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_depth__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_opt_len__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsNds_static_len__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_matches__set_pending_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_dyn_ltree_fc__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_dyn_ltree_dl__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_dyn_dtree_fc__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_dyn_dtree_dl__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_bl_tree_fc__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_bl_tree_dl__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_l_max_code__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_d_max_code__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_bl_max_code__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_bl_count__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsDds_heap__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_heap_len__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_heap_max__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsEds_depth__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_opt_len__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_static_len__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_matches__set_pendingC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_dyn_ltree_fc__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_dyn_ltree_dl__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_dyn_dtree_fc__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_dyn_dtree_dl__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_bl_tree_fc__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_bl_tree_dl__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_l_max_code__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_d_max_code__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsJds_bl_max_code__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_bl_count__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsCds_heap__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_heap_len__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsGds_heap_max__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsDds_depth__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsFds_opt_len__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_static_len__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsFds_matches__set_bi_bufC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_dyn_ltree_fc__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_dyn_ltree_dl__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_dyn_dtree_fc__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsMds_dyn_dtree_dl__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_bl_tree_fc__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_bl_tree_dl__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_l_max_code__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_d_max_code__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsLds_bl_max_code__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_bl_count__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsEds_heap__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_heap_len__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsIds_heap_max__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsFds_depth__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_opt_len__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsKds_static_len__set_bi_validC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge8S5FieldsHds_matches__set_bi_validC;9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit6Bridge5DEmit5BrSbs2SM?send_bits_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module SCM := OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z.ScanModel.

(* ------------------------------------------------------------------------- *)
(* 1.  The fields the tree relation reads survive the bit writer             *)
(* ------------------------------------------------------------------------- *)

Definition nbw (s : DS.deflate_state) :=
  (DS.ds_dyn_ltree_fc s, DS.ds_dyn_ltree_dl s, DS.ds_dyn_dtree_fc s, DS.ds_dyn_dtree_dl s,
   DS.ds_bl_tree_fc s, DS.ds_bl_tree_dl s, DS.ds_bl_count s, DS.ds_heap s, DS.ds_depth s,
   (DS.ds_l_max_code s, DS.ds_d_max_code s, DS.ds_bl_max_code s, DS.ds_heap_len s, DS.ds_heap_max s,
    DS.ds_opt_len s, DS.ds_static_len s, DS.ds_matches s)).

Lemma nbw_send_bits : forall s v l, nbw (DT.send_bits s v l) = nbw s.
Proof.
  ltac2:(KReplay.run1 (kr_t_BrSendAll ()) [] "p%1p%2p%3p%4p'2g0000S10g001US11Q11g0023S12Q10g002Qf2g0042S13g005VS14f2f1f0O3S15O1S16g006nS17Q15O1S18g008NS19Q15O1S1:g009mS1;Q15O1S1<O5S1=Q10g00;NS1>g00;hS1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?Q1?g00<HS1@Q1@O2S1AQ1@O2S1BQ1@O2S1CQ1@O2S1DQ1@O2S1EQ1@O2S1FQ1@O2S1GQ1@O2S1HQ1?Q1?Q1?Q1?Q1?Q1?Q1?Q11Q11O2S1IQ11O2S1JQ11O2S1KQ11O2S1LQ11O2S1MQ11O2S1NQ11O2S1OO2S1Pg00=[S1Qf0O1Q1Qf3O1O3i201dpB0120Q12Q11g00?<S1Rg00@\S1Sg00B<S1Tg00C]S1Uf2Q16O2S1VQ18O2S1WQ1:O2S1XO1S1YQ11Q1>Q1Pg00EBS1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@g00EbS1[g00GKS1\Q1SQ1TQ1Uf3Q13Q14f3f2f1O3S1]O1O2S1^Q17Q1]O1O2S1_Q19Q1]O1O2S1`Q1;Q1]O1O2S1aO1S1bg00HmS1cQ1aO1O4S1dg00JVS1eQ1aO1O4S1fg00L?S1gQ1aO1O4S1hg00MhS1iQ1aO1O4S1jg00OOS1kQ1aO1O4S1lg00Q6S1mQ1aO1O4S1ng00R[S1oQ1aO1O4S1pg00T<S1qQ1aO1O4S1rQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11g00U^S1sQ1aO1S1tg00WES1uQ1aO1O4S1vg00XlS1wQ1aO1O4S1xg00ZTS1yQ1aO1O4S1zg00\9S1{Q1aO1O4S1|g00]^S1}Q1aO1O4S1~g00_BS20Q1aO1O4f0O4O4Q1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q1[f3O1Q1cf3O1O4Q1ef3O1O4Q1gf3O1O4Q1if3O1O4Q1kf3O1O4Q1mf3O1O4Q1of3O1O4Q1qf3O1O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q1sf3O1Q1uf3O1O4Q1wf3O1O4Q1yf3O1O4Q1{f3O1O4Q1}f3O1O4Q20f3O1O4g00`iS21f3O1O4O4S22O3i211zpB0121Q12Q11g00bMS23Q1XO1S24Q11Q1>Q1PQ1ZQ1HQ1OQ1rQ1ZQ1NQ11Q1ZQ1MQ11Q1~f0O4Q1RQ1`O1S25O4O4Q22O3pB0121Q12Q11g00d0S26Q1XO1S27Q11Q1>Q1PQ1ZQ1HQ1OQ1rQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1|f0O4Q23Q1`O1S28O4Q25O4O4Q22O3pB0121Q12Q1@g00ePS29Q1XO1S2:Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1pf0O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1|Q26Q1`O1S2;O4Q28O4Q25O4O4Q22O3i221apB0122Q12Q11g00fnS2<Q1XO1S2=Q11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1pQ29Q1`O1S2>O4S2?Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1zf0O4Q2;O4Q28O4Q25O4O4Q22O3pB0121Q12Q11g00hOS2@Q1XO1S2AQ11Q1>Q1PQ1ZQ1HQ1OQ2?Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1xf0O4Q2<Q1`O1S2BO4Q2;O4Q28O4Q25O4O4Q22O3pB0121Q12Q1@g00j0S2CQ1XO1S2DQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1nf0O4Q2>O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1xQ2@Q1`O1S2EO4Q2BO4Q2;O4Q28O4Q25O4S2FO4Q22O3pB0122Q12Q1@g00kMS2GQ1XO1S2HQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1lf0O4Q2CQ1`O1S2IO4Q2>O4Q2FO4Q22O3pB0122Q12Q11g00lnS2JQ1XO1S2KQ11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1lQ2GQ1`O1S2LO4Q2IO4Q2>O4S2MQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1vf0O4Q2EO4Q2BO4Q2;O4Q28O4Q25O4O4Q22O3pB0121Q12Q11g00nRS2NQ1XO1S2OQ11Q1>Q1PQ1ZQ1HQ1OQ2MQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q1tf0O4Q2JQ1`O1S2PO4Q2EO4Q2BO4Q2;O4Q28O4Q25O4O4Q22O3pB0121Q12Q11g0105S2QQ1XO1S2RQ11Q1>Q1PQ1ZQ1HQ1OQ2MQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11f0Q2NQ1`O1S2SO4Q2PO4Q2EO4Q2BO4Q2;O4Q28O4Q25O4O4Q22O3pB0121Q12Q1@g011XS2TQ1XO1S2UQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1jf0O4Q2LO4Q2IO4Q2>O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q2QQ1`O1S2VQ2SO4S2WQ2PO4S2XQ2EO4S2YQ2BO4S2ZQ2;O4S2[Q28O4S2\Q25O4S2]O4Q22O3pB0122Q12Q1@g013;S2^Q1XO1S2_Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1hf0O4Q2TQ1`O1S2`O4Q2LO4Q2IO4Q2>O4Q2]O4Q22O3pB0122Q12Q1@g014^S2aQ1XO1S2bQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ff0O4Q2^Q1`O1S2cO4Q2`O4Q2LO4Q2IO4Q2>O4Q2]O4Q22O3pB0122Q12Q1@g016CS2dQ1XO1S2eQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1df0O4Q2aQ1`O1S2fO4Q2cO4Q2`O4Q2LO4Q2IO4Q2>O4Q2]O4Q22O3pB0122Q12Q1@g017hS2gQ1XO1S2hQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q1bf0O4Q2dQ1`O1S2iO4Q2fO4Q2cO4Q2`O4Q2LO4Q2IO4Q2>O4Q2]O4Q22O3pB0122Q12Q1@g019MS2jQ1XO1S2kQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@f0Q2gQ1`O1S2lO4Q2iO4Q2fO4Q2cO4Q2`O4Q2LO4Q2IO4Q2>O4Q2]O4Q22O3pB0122Q12Q11Q1RQ1WO1S2mQ11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q2jQ1`O1S2nQ2lO4S2oQ2iO4S2pQ2fO4S2qQ2cO4S2rQ2`O4S2sQ2LO4S2tQ2IO4S2uQ2>O4S2vQ1ZQ1NQ11Q2\f0O4O4Q22O3pB0121Q12Q11Q23Q1WO1S2wQ11Q1>Q1PQ1ZQ1HQ1OQ2vQ1ZQ1NQ11Q1ZQ1MQ11Q2[f0O4Q1RQ1_O1S2xO4O4Q22O3pB0121Q12Q11Q26Q1WO1S2yQ11Q1>Q1PQ1ZQ1HQ1OQ2vQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q2Zf0O4Q23Q1_O1S2zO4Q2xO4O4Q22O3pB0121Q12Q1@Q29Q1WO1S2{Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q2uf0O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q2ZQ26Q1_O1S2|O4Q2zO4Q2xO4O4Q22O3pB0122Q12Q11Q2<Q1WO1S2}Q11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q2uQ29Q1_O1S2~O4S30Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q2Yf0O4Q2|O4Q2zO4Q2xO4O4Q22O3pB0121Q12Q11Q2@Q1WO1S31Q11Q1>Q1PQ1ZQ1HQ1OQ30Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q2Xf0O4Q2<Q1_O1S32O4Q2|O4Q2zO4Q2xO4O4Q22O3pB0121Q12Q1@Q2CQ1WO1S33Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q2tf0O4Q2~O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q2XQ2@Q1_O1S34O4Q32O4Q2|O4Q2zO4Q2xO4S35O4Q22O3pB0122Q12Q1@Q2GQ1WO1S36Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q2sf0O4Q2CQ1_O1S37O4Q2~O4Q35O4Q22O3pB0122Q12Q11Q2JQ1WO1S38Q11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q2sQ2GQ1_O1S39O4Q37O4Q2~O4S3:Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q2Wf0O4Q34O4Q32O4Q2|O4Q2zO4Q2xO4O4Q22O3pB0121Q12Q11Q2NQ1WO1S3;Q11Q1>Q1PQ1ZQ1HQ1OQ3:Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q2Vf0O4Q2JQ1_O1S3<O4Q34O4Q32O4Q2|O4Q2zO4Q2xO4O4Q22O3pB0121Q12Q11Q2QQ1WO1S3=Q11Q1>Q1PQ1ZQ1HQ1OQ3:Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11f0Q2NQ1_O1S3>O4Q3<O4Q34O4Q32O4Q2|O4Q2zO4Q2xO4O4Q22O3pB0121Q12Q1@Q2TQ1WO1S3?Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q2rf0O4Q39O4Q37O4Q2~O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q2QQ1_O1S3@Q3>O4S3AQ3<O4S3BQ34O4S3CQ32O4S3DQ2|O4S3EQ2zO4S3FQ2xO4S3GO4Q22O3pB0122Q12Q1@Q2^Q1WO1S3HQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q2qf0O4Q2TQ1_O1S3IO4Q39O4Q37O4Q2~O4Q3GO4Q22O3pB0122Q12Q1@Q2aQ1WO1S3JQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q2pf0O4Q2^Q1_O1S3KO4Q3IO4Q39O4Q37O4Q2~O4Q3GO4Q22O3pB0122Q12Q1@Q2dQ1WO1S3LQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q2of0O4Q2aQ1_O1S3MO4Q3KO4Q3IO4Q39O4Q37O4Q2~O4Q3GO4Q22O3pB0122Q12Q1@Q2gQ1WO1S3NQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q2nf0O4Q2dQ1_O1S3OO4Q3MO4Q3KO4Q3IO4Q39O4Q37O4Q2~O4Q3GO4Q22O3pB0122Q12Q1@Q2jQ1WO1S3PQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@f0Q2gQ1_O1S3QO4Q3OO4Q3MO4Q3KO4Q3IO4Q39O4Q37O4Q2~O4Q3GO4Q22O3pB0122Q12Q11Q1RQ1VO1S3RQ11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q2jQ1_O1S3SQ3QO4S3TQ3OO4S3UQ3MO4S3VQ3KO4S3WQ3IO4S3XQ39O4S3YQ37O4S3ZQ2~O4S3[Q1ZQ1NQ11Q3Ff0O4O4Q22O3pB0121Q12Q11Q23Q1VO1S3\Q11Q1>Q1PQ1ZQ1HQ1OQ3[Q1ZQ1NQ11Q1ZQ1MQ11Q3Ef0O4Q1RQ1^O1S3]O4O4Q22O3pB0121Q12Q11Q26Q1VO1S3^Q11Q1>Q1PQ1ZQ1HQ1OQ3[Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q3Df0O4Q23Q1^O1S3_O4Q3]O4O4Q22O3pB0121Q12Q1@Q29Q1VO1S3`Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q3Zf0O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q3DQ26Q1^O1S3aO4Q3_O4Q3]O4O4Q22O3pB0122Q12Q11Q2<Q1VO1S3bQ11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q3ZQ29Q1^O1S3cO4S3dQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q3Cf0O4Q3aO4Q3_O4Q3]O4O4Q22O3pB0121Q12Q11Q2@Q1VO1S3eQ11Q1>Q1PQ1ZQ1HQ1OQ3dQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q3Bf0O4Q2<Q1^O1S3fO4Q3aO4Q3_O4Q3]O4O4Q22O3pB0121Q12Q1@Q2CQ1VO1S3gQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q3Yf0O4Q3cO4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q3BQ2@Q1^O1S3hO4Q3fO4Q3aO4Q3_O4Q3]O4S3iO4Q22O3pB0122Q12Q1@Q2GQ1VO1S3jQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q3Xf0O4Q2CQ1^O1S3kO4Q3cO4Q3iO4Q22O3pB0122Q12Q11Q2JQ1VO1S3lQ11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q3XQ2GQ1^O1S3mO4Q3kO4Q3cO4S3nQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q3Af0O4Q3hO4Q3fO4Q3aO4Q3_O4Q3]O4O4Q22O3pB0121Q12Q11Q2NQ1VO1S3oQ11Q1>Q1PQ1ZQ1HQ1OQ3nQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q3@f0O4Q2JQ1^O1S3pO4Q3hO4Q3fO4Q3aO4Q3_O4Q3]O4O4Q22O3pB0121Q12Q11Q2QQ1VO1S3qQ11Q1>Q1PQ1ZQ1HQ1OQ3nQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11f0Q2NQ1^O1S3rO4Q3pO4Q3hO4Q3fO4Q3aO4Q3_O4Q3]O4O4Q22O3pB0121Q12Q1@Q2TQ1VO1S3sQ1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q3Wf0O4Q3mO4Q3kO4Q3cO4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q2QQ1^O1S3tQ3rO4S3uQ3pO4S3vQ3hO4S3wQ3fO4S3xQ3aO4S3yQ3_O4S3zQ3]O4S3{O4Q22O3pB0122Q12Q1@Q2^Q1VO1S3|Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q3Vf0O4Q2TQ1^O1S3}O4Q3mO4Q3kO4Q3cO4Q3{O4Q22O3pB0122Q12Q1@Q2aQ1VO1S3~Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q3Uf0O4Q2^Q1^O1S40O4Q3}O4Q3mO4Q3kO4Q3cO4Q3{O4Q22O3pB0122Q12Q1@Q2dQ1VO1S41Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q3Tf0O4Q2aQ1^O1S42O4Q40O4Q3}O4Q3mO4Q3kO4Q3cO4Q3{O4Q22O3pB0122Q12Q1@Q2gQ1VO1S43Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q3Sf0O4Q2dQ1^O1S44O4Q42O4Q40O4Q3}O4Q3mO4Q3kO4Q3cO4Q3{O4Q22O3pB0122Q12Q1@Q2jQ1VO1S45Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@f0Q2gQ1^O1S46O4Q44O4Q42O4Q40O4Q3}O4Q3mO4Q3kO4Q3cO4Q3{O4Q22O3pB0122Q12Q11Q1Rf2O1Q11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q2jQ1^O1S47Q46O4S48Q44O4S49Q42O4S4:Q40O4S4;Q3}O4S4<Q3mO4S4=Q3kO4S4>Q3cO4S4?Q1ZQ1NQ11Q3zf0O4O4Q22O3pB0121Q12Q11Q23f2O1Q11Q1>Q1PQ1ZQ1HQ1OQ4?Q1ZQ1NQ11Q1ZQ1MQ11Q3yf0O4Q1Rf3O1O4O4Q22O3pB0121Q12Q11Q26f2O1Q11Q1>Q1PQ1ZQ1HQ1OQ4?Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q3xf0O4Q23f3O1O4Q1Rf3O1O4O4Q22O3pB0121Q12Q1@Q29f2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q4>f0O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q3xQ26f3O1O4Q23f3O1O4Q1Rf3O1O4O4Q22O3pB0122Q12Q11Q2<f2O1Q11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q4>Q29f3O1O4S4@Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q3wf0O4Q26f3O1O4Q23f3O1O4Q1Rf3O1O4O4Q22O3pB0121Q12Q11Q2@f2O1Q11Q1>Q1PQ1ZQ1HQ1OQ4@Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q3vf0O4Q2<f3O1O4Q26f3O1O4Q23f3O1O4Q1Rf3O1O4O4Q22O3pB0121Q12Q1@Q2Cf2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q4=f0O4Q29f3O1O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q3vQ2@f3O1O4Q2<f3O1O4Q26f3O1O4Q23f3O1O4Q1Rf3O1O4S4AO4Q22O3pB0122Q12Q1@Q2Gf2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q4<f0O4Q2Cf3O1O4Q29f3O1O4Q4AO4Q22O3pB0122Q12Q11Q2Jf2O1Q11Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q4<Q2Gf3O1O4Q2Cf3O1O4Q29f3O1O4S4BQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q3uf0O4Q2@f3O1O4Q2<f3O1O4Q26f3O1O4Q23f3O1O4Q1Rf3O1O4O4Q22O3pB0121Q12Q11Q2Nf2O1Q11Q1>Q1PQ1ZQ1HQ1OQ4BQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q3tf0O4Q2Jf3O1O4Q2@f3O1O4Q2<f3O1O4Q26f3O1O4Q23f3O1O4Q1Rf3O1O4O4Q22O3pB0121Q12Q11Q2Qf2O1Q11Q1>Q1PQ1ZQ1HQ1OQ4BQ1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11f0Q2Nf3O1O4Q2Jf3O1O4Q2@f3O1O4Q2<f3O1O4Q26f3O1O4Q23f3O1O4Q1Rf3O1O4O4Q22O3pB0121Q12Q1@Q2Tf2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q4;f0O4Q2Gf3O1O4Q2Cf3O1O4Q29f3O1O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q2Qf3O1Q2Nf3O1O4Q2Jf3O1O4Q2@f3O1O4Q2<f3O1O4Q26f3O1O4Q23f3O1O4Q1Rf3O1O4S4CO4Q22O3pB0122Q12Q1@Q2^f2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q4:f0O4Q2Tf3O1O4Q2Gf3O1O4Q2Cf3O1O4Q29f3O1O4Q4CO4Q22O3pB0122Q12Q1@Q2af2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q49f0O4Q2^f3O1O4Q2Tf3O1O4Q2Gf3O1O4Q2Cf3O1O4Q29f3O1O4Q4CO4Q22O3pB0122Q12Q1@Q2df2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q48f0O4Q2af3O1O4Q2^f3O1O4Q2Tf3O1O4Q2Gf3O1O4Q2Cf3O1O4Q29f3O1O4Q4CO4Q22O3pB0122Q12Q1@Q2gf2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q47f0O4Q2df3O1O4Q2af3O1O4Q2^f3O1O4Q2Tf3O1O4Q2Gf3O1O4Q2Cf3O1O4Q29f3O1O4Q4CO4Q22O3pB0122Q12Q1@Q2jf2O1Q1@Q1>Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@f0Q2gf3O1O4Q2df3O1O4Q2af3O1O4Q2^f3O1O4Q2Tf3O1O4Q2Gf3O1O4Q2Cf3O1O4Q29f3O1O4Q4CO4Q22O3pB0122g01;2Q1PQ1ZQ1HQ1OQ1ZQ1GQ1@Q1ZQ1FQ1@Q1ZQ1EQ1@Q1ZQ1DQ1@Q1ZQ1CQ1@Q1ZQ1BQ1@Q1ZQ1AQ1@Q1ZQ1@Q1@Q1[f2O1Q1cf2O1O4Q1ef2O1O4Q1gf2O1O4Q1if2O1O4Q1kf2O1O4Q1mf2O1O4Q1of2O1O4Q1qf2O1O4Q1ZQ1NQ11Q1ZQ1MQ11Q1ZQ1LQ11Q1ZQ1KQ11Q1ZQ1JQ11Q1ZQ1IQ11Q1ZQ11Q11Q1sf2O1Q1uf2O1O4Q1wf2O1O4Q1yf2O1O4Q1{f2O1O4Q1}f2O1O4Q20f2O1O4Q21f2O1O4O4O2Q45g01;Lf2Q16O2O6Q43g01=Cf2Q16O2O6Q41g01?:f2Q16O2O6Q3~g01A1f2Q16O2O6Q3|g01Bhf2Q16O2O6Q3sg01D]f2Q16O2O6Q3qg01FRf2Q16O2O6Q3og01HGf2Q16O2O6Q3lg01J<f2Q16O2O6Q3jg01L2f2Q16O2O6Q3gg01Mef2Q16O2O6Q3eg01OTf2Q16O2O6Q3bg01QGf2Q16O2O6Q3`g01S:f2Q16O2O6Q3^g01Tjf2Q16O2O6Q3\g01V\f2Q16O2O6Q3Rg01XQf2Q16O2O6Q3Pg01ZCQ1VQ18O2O6Q3Ng01\6Q1VQ18O2O6Q3Lg01]iQ1VQ18O2O6Q3Jg01_\Q1VQ18O2O6Q3Hg01aOQ1VQ18O2O6Q3?g01c@Q1VQ18O2O6Q3=g01e1Q1VQ18O2O6Q3;g01fbQ1VQ18O2O6Q38g01hSQ1VQ18O2O6Q36g01jEQ1VQ18O2O6Q33g01l4Q1VQ18O2O6Q31g01m_Q1VQ18O2O6Q2}g01oNQ1VQ18O2O6Q2{g021=Q1VQ18O2O6Q2yg022iQ1VQ18O2O6Q2wg024WQ1VQ18O2O6Q2mg026HQ1VQ18O2O6Q2kg0286Q1WQ1:O2O6Q2hg029hQ1WQ1:O2O6Q2eg02;ZQ1WQ1:O2O6Q2bg02=LQ1WQ1:O2O6Q2_g02?>Q1WQ1:O2O6Q2Ug02@nQ1WQ1:O2O6Q2Rg02B^Q1WQ1:O2O6Q2Og02DNQ1WQ1:O2O6Q2Kg02F>Q1WQ1:O2O6Q2Hg02GoQ1WQ1:O2O6Q2Dg02I]Q1WQ1:O2O6Q2Ag02KGQ1WQ1:O2O6Q2=g02M5Q1WQ1:O2O6Q2:g02NcQ1WQ1:O2O6Q27g02PNQ1WQ1:O2O6Q24g02R;Q1WQ1:O2O6Q1Yg02SkQ1WQ1:O2O6Q2jQ1\Q1XQ1<O2S4DO1g02UXQ1XQ1<O2O6Q2gQ4DO1g02WLQ1XQ1<O2O6Q2dQ4DO1g02Y@Q1XQ1<O2O6Q2aQ4DO1g02[4Q1XQ1<O2O6Q2^Q4DO1g02\hQ1XQ1<O2O6Q2TQ4DO1g02^ZQ1XQ1<O2O6Q2QQ4DO1g02`LQ1XQ1<O2O6Q2NQ4DO1g02b>Q1XQ1<O2O6Q2JQ4DO1g02d0Q1XQ1<O2O6Q2GQ4DO1g02ecQ1XQ1<O2O6Q2CQ4DO1g02gSQ1XQ1<O2O6Q2@Q4DO1g02i?Q1XQ1<O2O6Q2<Q4DO1g02joQ1XQ1<O2O6Q29Q4DO1g02l_Q1XQ1<O2O6Q26Q4DO1g02nLQ1XQ1<O2O6Q23Q4DO1g030;Q1XQ1<O2O6Q1RQ4DO1g031mQ1XQ1<O2O6Q1>Q1PQ1QQ1=O1Q1Qf2O1O3eQ15g033\f2f1f0O3O6i231lpB0123i241vpB0124i251spB0125o").
Qed.

Lemma nbw_sbs : forall cs s, nbw (SM.sbs_run s cs) = nbw s.
Proof.
  induction cs as [|[v l] cs IH]; intros s; [reflexivity|]. cbn [SM.sbs_run]. rewrite IH. apply nbw_send_bits.
Qed.

Lemma nbw_send_loop : forall f s t mc n p q c mx mn, 1 <= mn <= 4 ->
  nbw (DT.send_tree_loop f s t mc n p q c mx mn) = nbw s.
Proof.
  induction f as [|f IH]; intros s t mc n p q c mx mn Hmn; [reflexivity|].
  rewrite SM.send_loop_S by lia. destruct (n <=? mc); [|reflexivity]. cbv zeta.
  destruct ((c + 1 <? mx) && (q =? DS.Len s t (n + 1))); [apply IH; exact Hmn|].
  destruct (DT.tree_counts q (DS.Len s t (n + 1))) as [mx' mn'] eqn:E.
  destruct (SCM.tree_counts_range _ _ _ _ E) as [_ Hmn'].
  rewrite IH by lia. apply nbw_sbs.
Qed.

Lemma nbw_send_tree : forall s t mc, nbw (DT.send_tree s t mc) = nbw s.
Proof.
  intros s t mc. unfold DT.send_tree. cbv zeta. destruct (DS.Len s t 0 =? 0); apply nbw_send_loop; lia.
Qed.

(** Destruct both states down to their fields and identify the viewed ones. *)
Local Ltac nbw_subst :=
  intros s s'; destruct s, s'; intros E; unfold nbw in E; cbn in E; injection E; intros; subst.

Lemma trel_nbw : forall s s', nbw s' = nbw s -> forall ts, trel s ts -> trel s' ts.
Proof. nbw_subst. assumption. Qed.

Lemma tree_lens_nbw : forall s s', nbw s' = nbw s -> TM.tree_lens s -> TM.tree_lens s'.
Proof. nbw_subst. assumption. Qed.

Lemma Len_nbw : forall s s', nbw s' = nbw s -> forall t i, DS.Len s' t i = DS.Len s t i.
Proof.
  intros s s' E t i. destruct s, s'. unfold nbw in E. cbn in E. injection E. intros. subst.
  destruct t; reflexivity.
Qed.

Lemma scan_ok_nbw : forall s s', nbw s' = nbw s -> forall t mc, scan_ok s t mc -> scan_ok s' t mc.
Proof.
  intros s s' E t mc (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [exact C|].
  intros i Hi. rewrite (Len_nbw s s' E). apply D. exact Hi.
Qed.

Lemma bl_lens_ok_nbw : forall s s', nbw s' = nbw s -> bl_lens_ok s -> bl_lens_ok s'.
Proof. intros s s' E H i Hi. rewrite (Len_nbw s s' E). apply H. exact Hi. Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The header calls on RT's side                                         *)
(* ------------------------------------------------------------------------- *)

Fixpoint rt_bl_calls (bl : RT.Tree) (r : Z) (n : nat) : list (Z * Z) :=
  match n with
  | O => []
  | S n' => (RT.t_len bl (RT.bl_order r), 3) :: rt_bl_calls bl (r + 1) n'
  end.

Lemma sat_ranks_eq : forall n fuel r bc bl b, n = Z.to_nat (bc - r) -> (n < fuel)%nat ->
  RT.sat_ranks fuel r bc bl b = rt_sbs b (rt_bl_calls bl r n).
Proof.
  induction n as [|n IH]; intros fuel r bc bl b Hn Hf; (destruct fuel as [|fuel]; [lia|]); cbn [RT.sat_ranks].
  - replace (bc <=? r) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
  - replace (bc <=? r) with false by (symmetry; apply Z.leb_gt; lia).
    cbn [rt_bl_calls rt_sbs]. apply IH; lia.
Qed.

Lemma bl_order_range : forall r, 0 <= r < 19 -> 0 <= RT.bl_order r < 19.
Proof.
  intros r Hr. unfold RT.bl_order, Base.zlist.
  assert (Hall : Forall (fun x => 0 <= x < 19) RT.bl_order_l)
    by (unfold RT.bl_order_l; repeat (constructor; [lia|]); constructor).
  rewrite Forall_forall in Hall. apply Hall. apply nth_In. unfold RT.bl_order_l. cbn [length]. lia.
Qed.

Lemma bl_calls_eq : forall s B n r,
  (forall c, 0 <= c < 19 -> DS.Len s DS.TB c = RT.t_len B c) ->
  0 <= r -> r + Z.of_nat n <= 19 ->
  FBM.bl_calls s r n = rt_bl_calls B r n.
Proof.
  intros s B n. induction n as [|n IH]; intros r Hl Hr Hn; [reflexivity|].
  cbn [FBM.bl_calls rt_bl_calls].
  assert (Ho : arr_get DS.bl_order_a r = RT.bl_order r).
  { unfold DS.bl_order_a, RT.bl_order. rewrite BrTally.arr_of_list_zlist by lia. reflexivity. }
  rewrite Ho, Hl by (apply bl_order_range; lia). rewrite (IH (r + 1) Hl) by lia. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem br_send_all_trees' : forall s b ts lc dc bc,
  bw_rel s b -> trel s ts -> TM.tree_lens s -> DS.ds_pending_out s = 0 ->
  lc = DS.ds_l_max_code s + 1 -> dc = DS.ds_d_max_code s + 1 -> 0 <= bc <= 19 -> lc <= DS.L_CODES ->
  scan_ok s DS.TL (lc - 1) -> scan_ok s DS.TD (dc - 1) -> bl_lens_ok s ->
  SM.sbs_ok (arr_len (DS.ds_pending_buf s)) s (FBM.sat_calls s lc dc bc) ->
  ST4.send_tree_safe (arr_len (DS.ds_pending_buf s)) (SM.sbs_run s (FBM.sat_calls s lc dc bc)) DS.TL (lc - 1) ->
  ST4.send_tree_safe (arr_len (DS.ds_pending_buf s))
    (DT.send_tree (SM.sbs_run s (FBM.sat_calls s lc dc bc)) DS.TL (lc - 1)) DS.TD (dc - 1) ->
  bw_rel (DT.send_all_trees s lc dc bc) (RT.send_all_trees lc dc bc (RT.set_bw b ts))
  /\ DS.ds_pending_out (DT.send_all_trees s lc dc bc) = 0
  /\ arr_len (DS.ds_pending_buf (DT.send_all_trees s lc dc bc)) = arr_len (DS.ds_pending_buf s).
Proof.
  intros s b ts lc dc bc Hb H Hl Hpo Hlc Hdc Hbc HlcL HsL HsD Hbll Hsb HstL HstD.
  pose proof H as (_ & _ & _ & _ & _ & T6 & _).
  assert (HlB : forall c, 0 <= c < 19 -> DS.Len s DS.TB c = RT.t_len (RT.ts_trees ts RT.TK_BL) c).
  { intros c Hc. unfold DS.Len, RT.t_len. cbn [DS.tree_dl]. apply T6. unfold DS.BL_CODES. lia. }
  set (cs := FBM.sat_calls s lc dc bc) in *.
  assert (Ecs : cs = [(lc - 257, 5); (dc - 1, 5); (bc - 4, 4)] ++ rt_bl_calls (RT.ts_trees ts RT.TK_BL) 0 (Z.to_nat bc)).
  { subst cs. unfold FBM.sat_calls. rewrite (bl_calls_eq s (RT.ts_trees ts RT.TK_BL)) by (try assumption; lia).
    reflexivity. }
  rewrite FBM.send_all_trees_eq by lia. fold cs.
  destruct (br_sbs_run cs s b Hb Hpo Hsb) as (R1 & R2 & R3).
  set (s1 := SM.sbs_run s cs) in *.
  assert (E1 : nbw s1 = nbw s) by apply nbw_sbs.
  destruct (br_send_tree' s1 (rt_sbs b cs) ts DS.TL (lc - 1) R1 (trel_nbw s s1 E1 ts H)
              (tree_lens_nbw s s1 E1 Hl) (scan_ok_nbw s s1 E1 _ _ HsL) ltac:(unfold DS.L_CODES in *; lia)
              (bl_lens_ok_nbw s s1 E1 Hbll) R2 ltac:(rewrite R3; exact HstL)) as (Q1 & Q2 & Q3).
  set (s2 := DT.send_tree s1 DS.TL (lc - 1)) in *.
  assert (E2 : nbw s2 = nbw s) by (subst s2; rewrite nbw_send_tree; exact E1).
  assert (HsD' : scan_ok s DS.TD (dc - 1)) by exact HsD.
  destruct (br_send_tree' s2 _ ts DS.TD (dc - 1) Q1 (trel_nbw s s2 E2 ts H)
              (tree_lens_nbw s s2 E2 Hl) (scan_ok_nbw s s2 E2 _ _ HsD)
              ltac:(destruct HsD' as (_ & _ & HD & _); cbn [TM.tsize] in HD; unfold DS.L_CODES; lia)
              (bl_lens_ok_nbw s s2 E2 Hbll) Q2 ltac:(rewrite Q3, R3; exact HstD)) as (P1 & P2 & P3).
  split; [|split; [exact P2 | rewrite P3, Q3, R3; reflexivity]].
  assert (ERT : RT.send_all_trees lc dc bc (RT.set_bw b ts)
                = RT.send_tree (RT.ts_trees ts RT.TK_D) (dc - 1) (RT.ts_trees ts RT.TK_BL)
                    (RT.send_tree (RT.ts_trees ts RT.TK_L) (lc - 1) (RT.ts_trees ts RT.TK_BL) (rt_sbs b cs))).
  { rewrite Ecs, rt_sbs_app. unfold RT.send_all_trees. cbv zeta.
    rewrite (sat_ranks_eq (Z.to_nat bc) _ 0 bc) by (unfold RT.BL_CODES; lia). reflexivity. }
  rewrite ERT. exact P1.
Qed.

Print Assumptions br_send_all_trees'.
