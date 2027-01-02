(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzSkipWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzSkipWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations. Local Open Scope Z_scope.
Module N := GzSkipWalkPfAU.
Local Notation wz := (Z_to_bv 64).
Lemma run (good:bool) rs link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top lo R junk
    ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  (good=false -> a0=wz (-1)) ->
  N.gsk_midAU m R top lo (N.gsk_spillAU junk++N.gsk_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAUS R (N.gsk_ret_postAU ra gp tp t0 t1 t2 s0 s1 (wz (if good then 0 else -1))
    a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc m top lo)
    (sk_msA 144 rs (AddrAUS.f_gz_skip+(if good then 644 else 648)) link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros failed (cells & stack & valid & geo & footprint).
  pose proof (rw_cells_merge psegsAUS m (top + -144) [] (N.gsk_spillAU junk)
    (N.gsk_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) cells) as merged.
  pose proof (proj1 footprint) as RIMG.
  destruct good;unfold sk_msA;cbv iota;[zstep|specialize (failed eq_refl);subst a0];
    eapply N.gz_skip_exit_walkAU;exact (conj merged (conj stack (conj valid (conj geo footprint)))).
Qed.
