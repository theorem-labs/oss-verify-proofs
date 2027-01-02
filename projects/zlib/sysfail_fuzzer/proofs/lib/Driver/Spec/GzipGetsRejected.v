(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzReadM ZHooksS.
Local Open Scope Z_scope.

Definition rejected g := gz_mode g<>GZ_READ \/
  (GzReadM.gz_serious g=true /\ gz_have g=0 /\ gz_again g=0).

Definition early len g := len=0 \/ rejected g.

Theorem null_at {G} message clear look decompress (hooks:ZHooksS.gzhooks G) sf ff len g :
  early len g -> GzGetsM.gzgets_m message clear look decompress hooks sf ff len g=ZIface.sret (None,g).
Proof.
  intros [->|reject];[reflexivity|]. unfold GzGetsM.gzgets_m. destruct (len<?1);[reflexivity|].
  destruct (Z.eqb_spec (gz_mode g) GZ_READ) as [mode|wrong];[|reflexivity].
  destruct reject as [wrong|(serious & empty & again)];[contradiction|].
  unfold GzReadM.gz_serious in serious. apply Bool.negb_true_iff,Bool.orb_false_iff in serious as [error buffer].
  rewrite error,buffer,empty,again,Z.eqb_refl;reflexivity.
Qed.

Theorem null {G} message clear look decompress (hooks:ZHooksS.gzhooks G) sf ff len g :
  rejected g -> GzGetsM.gzgets_m message clear look decompress hooks sf ff len g=ZIface.sret (None,g).
Proof. intro rejected;apply null_at;now right. Qed.
