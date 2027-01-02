(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12: the comment below names StartupCoGenCheck.v, where gc_cc is now; an import that nothing used is removed. *)
(* Theorem Labs, 2026-11 (LPS 75d69e00): the ASan+UBSan image's start-up join and hole tables WITHOUT
   CONFIG_RSEQ (r = 0: 27 auxv pairs), computed from [asan_a_init 0] by one run of
   [StartupCoGenCheck.gc_cc] ([startup_coll 0]). *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.AS Require Import AxSymExec3 AsanPlanCore AsanPlan StartupCoGen.
From OSSVerify.Proofs.leptonica.pix_orient_fuzzer.lib.K5.ASB23 Require Import StartupGenAsan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup_tabs_0 : gc_out := Eval vm_compute in gc_one (startup_coll 0) startup_seedJ.
