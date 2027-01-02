(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from K5/ASB21/AsanStartupCert.v (its fuel constants, IT0 and IT0_ok, unchanged); the start-up check call as a function of CONFIG_RSEQ value r, the hole table and the join states, for the start-up symbolic in CONFIG_RSEQ. *)
(* Modified by Theorem Labs, 2026-12: startup_coll, one run of the start-up check by StartupCoGenCheck.v's collector gc_cc, in place of startup_chk, which the generator files ran again after each refusal. *)
(* Theorem Labs, 2026-11 (LPS 75d69e00): one run of the ASan+UBSan image's start-up check at
   CONFIG_RSEQ value [r] by the collector ([StartupCoGenCheck]).  [StartupGenAsan0] and
   [StartupGenAsan1] compute the tables of each [r] with it, and [AsanStartupCert] certifies them.
   The recorded [js_0] / [js_3] are only the collector's seeds. *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.leptonica.paintcmap_fuzzer.lib.K5.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound StartupCoGen StartupCoGenCheck.
From OSSVerify.Proofs.leptonica.paintcmap_fuzzer.lib.K5.ASB21 Require Import AsanTablesA AsanPlanImages.
From OSSVerify.Proofs.leptonica.paintcmap_fuzzer.lib.K5.AS Require Import AsanInit.
From OSSVerify.Proofs.leptonica.paintcmap_fuzzer.lib.K5.ASB21 Require Import AsanStartup StartupPlanAsan StartupJSAsan.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition BFUEL : nat := 400000.
Definition KC0 : nat := 0.
Definition FUEL : nat := 3000.
Definition IT0 : itab := mk_itab_ranges ASEGS startup_plan_ranges.
Lemma IT0_ok : itab_sound ASEGS IT0.
Proof. apply APS.mk_itab_ranges_sound. Qed.

(* the join seeds (the recorded states, replaced at the first refusal) and the round budget *)
Definition startup_seedJ : gtab := [(0%nat, js_0, false); (3%nat, js_3, false)].
Definition startup_rounds : nat := 24.
Definition startup_coll (r : Z) : gc_m -> cres * gc_m :=
  gc_cc ASEGS IT0 ASAN_A NX0 AsanInit.LIMIT XN0 XE0 XB0 KC0 BFUEL js_0 startup_rounds FUEL None (asan_a_init r) startup_plan.
