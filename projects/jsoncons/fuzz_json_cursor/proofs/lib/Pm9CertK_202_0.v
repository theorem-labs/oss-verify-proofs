(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the rseq-dependent auxv): changed cert_202, shape_202; planK_202 moved to Pm9PlanK.v. *)
(* Modified by Theorem Labs, 2026-12: the certificate of the 202 run with CONFIG_RSEQ flag 0, cut from lib/Pm9CertK_202.v at theorem-labs/oss-verify-proofs commit 1993f7b908b36a9ac1fcb4577d6ea3fa7fd1e147, so that the two flags are checked at the same time. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.jsoncons.fuzz_json_cursor.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_json_cursor.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK AsanNodesExtraDefsK AsanInitK Pm9DefsK Pm9ResK Pm9PlanK Pm9HSK_201 Pm9HSK_202 Pm9HSK_0 Pm9HSK_1 Pm9MainTableK.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma cert_202_0 :
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT (rseq_z false) XN0 XE0 XB0 (HS_as0 false) KC0 BFUEL FUEL None (HS_202 false) planK_202 = COk S202_f.
Proof. rewrite <- APKF.check_fast_eq. vm_cast_no_check (@eq_refl cres (COk S202_f)). Qed.
