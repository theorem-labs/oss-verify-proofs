(* UB twin of                (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.TblOff — the dynamic header under flush Z_TREES keeps the offset; a TABLE state is good when its
      LEN entry is (              ,           ;        I3b link 1). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import ZBitsIn.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.Seg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate14.                                    

Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma cl_trees_off : forall c q x, inf_CODELENS14 (ctx_trees c) q = InfLeave x ->
  u_offset (s_cur (q_st x)) = u_offset (s_cur (q_st q)).
Proof.
  intros c q x H. revert H.
  unfold inf_CODELENS14. cbv zeta. cbn [n_flush ctx_trees].
  change (Z.eqb Z_TREES Z_TREES) with true.
  dsplit; intro H; try discriminate H; injection H as <-; reflexivity.
Qed.

Lemma ll_trees_off : forall c q x, inf_LENLENS14 (ctx_trees c) q = InfLeave x ->
  u_offset (s_cur (q_st x)) = u_offset (s_cur (q_st q)).
Proof.
  intros c q x H. revert H.
  unfold inf_LENLENS14. cbv zeta.
  dsplit; intro H; try discriminate H;
    first [ injection H as <-; reflexivity | rewrite (cl_trees_off c _ x H); reflexivity ].
Qed.

Lemma tb_trees_off : forall c q x, inf_TABLE14 (ctx_trees c) q = InfLeave x ->
  u_offset (s_cur (q_st x)) = u_offset (s_cur (q_st q)).
Proof.
  intros c q x H. revert H.
  unfold inf_TABLE14. cbv zeta.
  dsplit; intro H; try discriminate H;
    first [ injection H as <-; reflexivity | rewrite (ll_trees_off c _ x H); reflexivity ].
Qed.

Lemma table_trees_off : forall c q x, h_mode (s_hdr (q_st q)) = M_TABLE ->
  inf_step14 (ctx_trees c) q = InfLeave x -> u_offset (s_cur (q_st x)) = u_offset (s_cur (q_st q)).
Proof.
  intros c q x Hm H. unfold inf_step14, q_mode in H. rewrite Hm in H.
  exact (tb_trees_off c q x H).
Qed.

(** A TABLE state whose Z_TREES step leaves at qL is good when qL's LEN alias is. *)
Lemma goodw_table : forall W c q qL, h_mode (s_hdr (q_st q)) = M_TABLE ->
  u_offset (s_cur (q_st q)) <= W ->
  inf_step14 (ctx_trees c) q = InfLeave qL ->
  GoodW W c (qmode qL M_LEN) -> GoodW W c q.
Proof.
  intros W c q qL Hm Ho HT (Ho' & Hf & Hd). split; [exact Ho|]. split.
  - intros a E. assert (N : rt_fast_args q = None) by (apply rt_fast_args_none'; rewrite Hm; discriminate).
    rewrite N in E. discriminate E.
  - intros qx a E Ea.
    unfold rt_dyn_entry, q_mode in E. rewrite Hm, HT in E.
    destruct (h_mode (s_hdr (q_st qL))) eqn:EL; try discriminate E.
    injection E as <-. apply Hf.
    assert (Eq : rt_fast_args qL = rt_fast_args (qmode qL M_LEN)).
    { unfold rt_fast_args, q_mode. rewrite EL. reflexivity. }
    rewrite <- Eq. exact Ea.
Qed.

End RtBudS.
