(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

 
Definition gz_rhinvCA (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (L : N -> option ablk3) (p : Z)
    (g : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_how g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.COPY
      -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_avail_in g = 0).

Lemma gz_rhinv_frame_CA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_RHINV_FRAME_A gz_rhinvCA.
Proof. intros m m' L p g H _. exact H. Qed.

Lemma gz_rhinv_map_CA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.GZ_RHINV_MAP_A gz_rhinvCA.
Proof. intros m L L' p g H _. exact H. Qed.

 
Lemma gz_rhinv_model_CA : forall m L p g, gz_rhinvCA m L p g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g.
Proof. intros m L p g (H1 & H2 & H3 & H4 & _). exact (conj H1 (conj H2 (conj H3 H4))). Qed.

 
Lemma gz_rhinvCA_sat : exists (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (L : N -> option ablk3) p g,
  gz_rhinvCA m L p g.
Proof.
  exists (fun _ => None), (fun _ => None), 0,
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_opened 1 2 []
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.mkMode OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.GZ_READ
          0 0 0 false false false) 3 0).
  unfold gz_rhinvCA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.gz_rhinv,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPathS.gz_path_ok,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPathS.GZ_PATH_MAX,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_opened.
  cbn.
  repeat match goal with |- _ /\ _ => split end.
  all: first [ reflexivity | lia | exact I
             | (left; reflexivity) | (left; repeat split; reflexivity)
             | (intros ? ? Es; discriminate Es)
             | (intros; lia) | (intros E; discriminate E) | (intros; reflexivity)
             | (cbn; left; reflexivity) ].
Qed.
