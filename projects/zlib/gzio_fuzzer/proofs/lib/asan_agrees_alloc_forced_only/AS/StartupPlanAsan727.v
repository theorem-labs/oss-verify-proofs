(* SPDX-License-Identifier: MIT *)
(* NEW text AS/StartupPlanAsan727, the
   asan start-up plan of the c0dd (727) form for one rseq value, compress's form: StartupPlanAsan's plan (its image
   literals moved P -> g14a) with every plan-made variable moved (AsanRenumLarge: base 10, + 4) and its two join
   states replaced by StartupJSAsan727's. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanRenumLarge StartupPlanAsan StartupJSAsan727.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.

Definition startup_plan727 (r : Z) : plan := plan727 (JS_asan727 r) startup_plan.
