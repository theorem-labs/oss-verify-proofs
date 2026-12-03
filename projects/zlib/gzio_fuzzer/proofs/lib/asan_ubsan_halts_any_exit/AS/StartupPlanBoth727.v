(* SPDX-License-Identifier: MIT *)
(* NEW text AS/StartupPlanBoth727, the
   both start-up plan of the c0dd (727) form for one rseq value, compress's form: StartupPlanBoth's plan (its image
   literals moved P -> g14a) with every plan-made variable moved (AsanRenumLarge: base 10, + 4) and its two join
   states replaced by StartupJSBoth727's. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanRenumLarge StartupPlanBoth StartupJSBoth727.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup_plan727 (r : Z) : plan := plan727 (JS_both727 r) startup_plan.
