(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADslRanges AciCellsSA.
Import ListNotations.
Open Scope Z_scope.



Definition LOCP_SA : Z := (addr! (AddrAS.d___libc + (AddrAS.dz___libc - 48))).



Definition locale_rows : list (Z * Z) :=
  [(RTlsA.RATP_A - 48, RTlsA.RATP_A - 40);
   (addr! (AddrAS.d___libc + (AddrAS.dz___libc - 8)), addr! (AddrAS.d___libc + AddrAS.dz___libc))]%Z.

 
Definition drv_img_rangesL : list (Z * Z) := drv_img_ranges ++ locale_rows.

Lemma drv_img_rangesL_incl : forall iv, In iv drv_img_ranges -> In iv drv_img_rangesL.
Proof. intros iv H. unfold drv_img_rangesL. apply in_or_app. left. exact H. Qed.

 
Lemma cell_in_rangesL : forall a n, cell_in drv_img_ranges a n -> cell_in drv_img_rangesL a n.
Proof. intros a n (iv & I & H). exists iv. split; [exact (drv_img_rangesL_incl iv I)| exact H]. Qed.

 
Lemma locp_imgSA : 0 <= LOCP_SA /\ LOCP_SA + 48 <= ABase.AIMG_HI.
Proof. vm_compute. split; discriminate. Qed.

 
Lemma cell_locale_ptrSA : cell_in drv_img_rangesL (RTlsA.RATP_A - 48) 8.
Proof.
  exists (RTlsA.RATP_A - 48, RTlsA.RATP_A - 40). split.
  - unfold drv_img_rangesL. apply in_or_app. right. left. reflexivity.
  - vm_compute. split; discriminate.
Qed.

 
Lemma cell_locale_msgSA : cell_in drv_img_rangesL (LOCP_SA + 40) 8.
Proof.
  exists (addr! (AddrAS.d___libc + (AddrAS.dz___libc - 8)), addr! (AddrAS.d___libc + AddrAS.dz___libc)). split.
  - unfold drv_img_rangesL. apply in_or_app. right. right. left. reflexivity.
  - vm_compute. split; discriminate.
Qed.
