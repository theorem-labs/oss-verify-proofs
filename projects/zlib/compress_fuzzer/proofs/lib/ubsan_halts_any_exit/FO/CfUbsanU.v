(* SPDX-License-Identifier: MIT *)
(** * FO.CfUbsanU — compress_fuzzer's issued UBSan image: two facts about [usegs]

    [segs_ok_usegs] and [prog_no_enomem_U], stated as text over [Lib.Image.usegs] (the issued UBSan
    link).  Both UBSan rows (halts and
    equivalence) use them, so they live here once.  [prog_no_enomem_U_lim] is the limit-generic form, as
    [ProgNoEnomem.prog_no_enomem_P_lim] is for the source. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Image Stage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prog ModelInv Unforced ProgDetIface ProgNoEnomem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Lemma segs_ok_usegs : segs_ok usegs.
Proof. unfold segs_ok. split; [vm_compute; reflexivity|]. split; vm_compute; discriminate. Qed.

Theorem prog_no_enomem_U_lim : forall lim, KLIM + SMALLREQ <= lim ->
  prog_no_enomem_stmt usegs ustage Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs lim.
Proof. intros lim Hlim. apply prog_no_enomem_any; [exact segs_ok_usegs| exact Hlim]. Qed.

Theorem prog_no_enomem_U :
  prog_no_enomem_stmt usegs ustage Tgt_compress_fuzzer_ubsan.M.init_pc Tgt_compress_fuzzer_ubsan.M.phdrs
    target_alloc_limit.
Proof. apply prog_no_enomem_U_lim. unfold KLIM, SMALLREQ, target_alloc_limit. lia. Qed.
