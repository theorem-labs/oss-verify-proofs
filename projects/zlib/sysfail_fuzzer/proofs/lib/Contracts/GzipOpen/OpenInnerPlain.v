(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzRheapApartP F_tramp_sys_open F_tramp_sys_fcntl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRheapAl16P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCalleeFP GzOpenWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Inner InnerPlain.
Local Open Scope Z_scope.

Section Link.
Context {rc : runConstT}.

Theorem verified strings limit (depth : 8272 <= limit) :
  Inner.contract (InnerPlain.image strings limit).
Proof.
  apply InnerPlain.lift.
  exact (@GzOpenWalkP.gz_open_walkP_conc rc strings GzRepsC.gz_defrepC GzRepsC.gz_infrepC
    limit depth GzCalleeFP.malloc_spec_zSPF GzCalleeFP.free_spec_zSPF
    GzRheapAl16P.gz_rheap_al16P GzRheapApartP.gz_rheap_imgP
    F_tramp_sys_open.tramp_sys_open_spec F_tramp_sys_fcntl.tramp_sys_fcntl_spec).
Qed.

Definition enter strings limit depth :=
  InnerPlain.lower strings limit (verified strings limit depth).
End Link.
