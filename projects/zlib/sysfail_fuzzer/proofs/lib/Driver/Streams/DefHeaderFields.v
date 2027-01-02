(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DefHeaderModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsGen ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope. Local Open Scope dmd_scope.
Module M:=DefHeaderModel.
Section Fields.
Context {rc:runConstT}.
Variable resv:list(Z*Z).
Variable r:M.ready.
#[local] Abbreviation MDA := (MD PStateA AsanCtrl.aptr zt zobj).
Definition after_crc (text:bool)(time:Z)(os xf:N)(crc:bool):MDA Z :=
 M.Tail.hdr_extra8 (amallocD resv) psa_so set_so_psa (M.index r) (M.original r) (M.state r) (M.stream r) (M.number r) (M.rewound r) text time os xf crc.
Definition after_flags text time os xf : MDA Z := crc <- dsl_flag ;; after_crc text time os xf crc.
Definition after_os text time os : MDA Z := xf <- dsl_choice 256 ;; after_flags text time os xf.
Definition after_time text time : MDA Z := os <- dsl_choice 256 ;; after_os text time os.
Definition after_text text : MDA Z := time <- dsl_u32 ;; after_time text time.
Lemma fields : M.Tail.hdr_fields8 (amallocD resv) psa_so set_so_psa (M.index r) (M.original r) (M.state r) (M.stream r) (M.number r) (M.rewound r) =
  (text <- dsl_flag ;; after_text text).
Proof. unfold M.Tail.hdr_fields8, after_text, after_time, after_os, after_flags, after_crc. reflexivity. Qed.
End Fields.
