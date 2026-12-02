(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require AsanStartupCertNADf1.
Import ListNotations. Import AX2. Import AP. Import AHS.
Open Scope Z_scope.

Lemma certD_f : chk ITDn 394 (AHC.HSD false) (AHC.stD false) startup_plan_segC = COk (SCase (EVar 5) ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.MID_LO - 8192) / 4096)%Z (SHole 0) (SHole 0)).
Proof.
  refine (eq_trans OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanStartupCertNADf1.n2cert_f _).
  vm_cast_no_check (@eq_refl cres (COk (SCase (EVar 5) ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.AsanPlanCore.APC.MID_LO - 8192) / 4096)%Z (SHole 0) (SHole 0)))).
Qed.
