(* SPDX-License-Identifier: MIT *)
(** * GzDA.E_E1: piece E1, a deflate call's output budget, in the call shape of [GzDA.DA_PathBr] / [E_Stmt]

    [deflate_core_E1]: from a state with gzio's invariant, the call's output plus the budget [E_Pot.ebud] it leaves
    is at most the budget it found, 12 per input byte it used, and [E_Core.echarge flush] (5 at flush 1-3).
    In HDEF terms: [zlen outb + dbud d' <= dbud d + DK * used + FK [fl in 1..3]] with
    [dbud := ebud], [DK = 12], [FK = 5], and [0 <= dbud d']. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeL0 RefDeflSafeL2
  RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5 BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd AI_Core E_Pot E_Core.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinvq ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let d0 := set_strm ds (cstrm_of_call zc).
  Let x1 := fst (deflate_core d0 flush).

  Theorem deflate_core_E1 :
    Z.of_nat (length (cs_out_rev (ds_strm x1))) + ebud x1 <= ebud ds + 12 * cs_next_in (ds_strm x1) + echarge flush
    /\ 0 <= ebud x1.
  Proof using HINV HZC HFL HIL HAO.
    destruct HINV as [HI _].
    pose proof (C0OK'_of_call zc HZC) as HC0.
    pose proof (ai_ST0 ds zc HI HZC) as HS.
    assert (D0 : dwf d0) by exact (proj1 (proj1 (proj1 HS))).
    assert (Hfl : 0 <= flush <= 5) by (unfold Z_BLOCK in HFL; lia).
    pose proof (core_result _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok)
                  (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok) (cstrm_of_call zc) d0 HC0 eq_refl D0 flush HS
                  ltac:(lia)) as HS1.
    assert (Hni : ds_status d0 <> INIT_STATE).
    { destruct HI as (_ & [_ P2] & _). change (ds_status d0) with (ds_status ds).
      unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE in *. lia. }
    pose proof (core_E (cstrm_of_call zc) d0 HC0 eq_refl D0 flush HS Hfl Hni) as E.
    fold x1 in E.
    assert (Eb : ebud d0 = ebud ds) by reflexivity.
    assert (E0 : EG d0 = ebud ds).
    { unfold EG, olen. rewrite Eb. change (cs_out_rev (ds_strm d0)) with (@nil Z). change (cs_next_in (ds_strm d0)) with 0.
      cbn [length Z.of_nat]. lia. }
    rewrite E0 in E. unfold EG, olen in E.
    split; [lia|]. apply ebud_nonneg. exact (proj1 (proj1 HS1)).
  Qed.
End Call.
