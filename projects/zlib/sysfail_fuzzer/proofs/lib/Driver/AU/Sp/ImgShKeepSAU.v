(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
Import ListNotations. Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Section ImgShKeepSAU. Context {rc : runConstT}.
  Definition imgsh_keepSAU (m m' : mem) : Prop :=
    forall A n, Mem.wr_at psegsAUS m A n -> addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of AddrAUS.img_lo) <= A ->
            A + n <= addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of AddrAUS.img_hi) -> Mem.wr_at psegsAUS m' A n.
  Lemma imgsh_keepSAU_refl : forall m, imgsh_keepSAU m m.
  Proof. intros m A n H _ _. exact H. Qed.
  Lemma imgsh_keepSAU_trans : forall m1 m2 m3, imgsh_keepSAU m1 m2 -> imgsh_keepSAU m2 m3 -> imgsh_keepSAU m1 m3.
  Proof. intros m1 m2 m3 H12 H23 A n W L H. exact (H23 A n (H12 A n W L H) L H). Qed.
End ImgShKeepSAU.
