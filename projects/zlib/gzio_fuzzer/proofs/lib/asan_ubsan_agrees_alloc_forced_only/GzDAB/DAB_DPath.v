(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe
  RefDeflateRel RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Stmt4 DAB_PathBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  (** the state deflate() sees: the persistent state with the call's stream fields *)
  Let d0 := set_strm ds (cstrm_of_call zc).
  Let c0 := cstrm_of_call zc.

  (** [DAB_PathBr]'s premises at the call, as GzDA.DA_PathBr's *)
  Lemma br_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc HZC). Qed.
  Lemma br_DC0 : DC c0 d0.
  Proof. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0 c0; apply SV_entry; exact HZC]. Qed.
  Lemma br_D0 : dwf d0. Proof. exact (proj1 (proj1 br_DC0)). Qed.
  Lemma br_HIB : Forall (fun b => 0 <= b < 256) (zc_input zc). Proof. exact (proj2 (proj2 (proj2 HZC))). Qed.
  Lemma br_HWS : ds_w_size d0 = 32768. Proof. exact (proj1 (proj2 (proj2 HINV))). Qed.
  Lemma br_HHS : ds_hash_size d0 = 32768. Proof. exact (proj1 (proj2 (proj2 (proj2 HINV)))). Qed.
  Lemma br_HLBS : ds_lit_bufsize d0 = 16384. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HINV))))). Qed.
  Lemma br_P2g : P2g4 c0 d0 d0.
  Proof. split; [split; [exact br_DC0 | reflexivity] | apply PATG4_set_strm; exact (proj1 (proj2 HINV))]. Qed.

  (** discharge [DAB_PathBr]'s section premises of a lemma [H], in whatever order they come *)
  Local Ltac br_args H :=
    repeat match type of H with
    | ?A -> _ =>
        let A' := fresh "A" in
        assert (A' : A) by first [ exact br_HC0 | reflexivity | exact br_D0 | exact HFL | exact HAO | exact HIL
                                 | exact br_HIB | exact br_HWS | exact br_HHS | exact br_HLBS | exact br_P2g ];
        specialize (H A'); clear A'
    end.

  Theorem defl_pathgA4_intro : defl_pathgA4 (zc_input zc) flush (deflate_core d0 flush) d0.
  Proof. pose proof (defl_pathgA4_ok (zc_input zc) flush c0 d0) as H. br_args H. exact H. Qed.
End Call.

(** DPATH: GzBInst/GzDeflB hypothesis, word for word *)
Theorem dpath_A4 : forall (x : deflate_state) (zc : ZCall) (flush : Z),
  dinv x -> dcall_wf zc -> 0 <= flush <= Z_BLOCK -> zlength (zc_input zc) < 2 ^ 31 -> zc_avail_out zc < 2 ^ 31 ->
  defl_pathgA4 (zc_input zc) flush (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush)
               (DeflateState.set_strm x (cstrm_of_call zc)).
Proof. intros x zc flush HI HZ HF HL HA. eapply defl_pathgA4_intro; eassumption. Qed.
