(* pc-inflate (the ASan librep instance, COMPLETE, r0,           ): LibRepA's laws for the fully concrete representation
   librepA (ZdRepA.srep_defA, ZiRepA.srep_infA, ZtRepA.trepA, ZtRepA.tfpA): LibRepInstA at ZdRepA's srep_defA, with
   ZdRepLawsA's frame and map laws. *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepInstA.

(** the concrete library representation, at librepA and at a fixed header map *)
Definition librepFullA := LibRepInstA.librepC_A ZdRepA.srep_defA.
Definition librepFullAH (HA : Z -> option Z) := LibRepInstA.librepC_AH ZdRepA.srep_defA HA.

Theorem rep_lawsA_full : LibRepA.rep_lawsA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
Proof. exact (LibRepInstA.rep_lawsA_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
Theorem lib_lawsA_full : LibRepA.lib_lawsA librepFullA LibRepA.hpA.
Proof. exact (LibRepInstA.lib_lawsA_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
Theorem lib_lawsAH_full : forall HA, LibRepA.lib_lawsA (librepFullAH HA) LibRepA.hpA.
Proof. exact (LibRepInstA.lib_lawsAH_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
Theorem lr_fileAH_full : forall HA, LibRepA.lr_file_stmtA (librepFullAH HA).
Proof. exact (LibRepInstA.lr_fileAH_inst _ ZdRepLawsA.srep_defA_frame ZdRepLawsA.srep_defA_map). Qed.
