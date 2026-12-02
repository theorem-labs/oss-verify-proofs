(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZtRepA LibRepInstA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.

Definition librepFullA := LibRepInstA.librepC_A ZdRepA.srep_defA.
Definition librepFullAH (HA : Z -> option Z) := LibRepInstA.librepC_AH ZdRepA.srep_defA HA.

Theorem rep_lawsA_full : LibRepA.rep_lawsA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA.
Proof. exact (LibRepInstA.rep_lawsA_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
Theorem lib_lawsA_full : LibRepA.lib_lawsA librepFullA LibRepA.hpA.
Proof. exact (LibRepInstA.lib_lawsA_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
Theorem lib_lawsAH_full : forall HA, LibRepA.lib_lawsA (librepFullAH HA) LibRepA.hpA.
Proof. exact (LibRepInstA.lib_lawsAH_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
Theorem lr_fileAH_full : forall HA, LibRepA.lr_file_stmtA (librepFullAH HA).
Proof. exact (LibRepInstA.lr_fileAH_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
