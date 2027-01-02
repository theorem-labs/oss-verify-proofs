(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState DeflateInvKeep DeflateInv DeflateGz RefDeflateRel DeflateDeq DeflInvCore Deflate RefDeflateEnd1 SendModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import Defl6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import Defl6h_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG3U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG7U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeflInvG12U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdDeflSafeGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdNormT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflF0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFactsGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflFactsG2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflSplitGU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflSafeG2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdDeflRankU.
Import ListNotations.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Local Open Scope Z_scope.

Unset Lia Cache.

Definition fcls (ds : deflate_state) (out_cap : Z) : Prop :=
  ds_status ds = GZIP_STATE /\ ds_pending ds <> 0 /\ out_cap <= ds_pending ds.
