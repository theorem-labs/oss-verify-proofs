(* SPDX-License-Identifier: MIT *)


From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState DeflateSafe ZApiInst ZTaint BoundPat.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Spec Require Import ZApi ZInst.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import RT_iface D_defs Zlib_iface ZG_drep ZA_kit Z_dimgA Z_zrdA Zg_dend2A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Transparent the_zapi.

Theorem deflateEnd_proofA_of2 : forall RT : rt_sig, art_facts RT -> art_xfacts RT -> free_contract RT ->
  forall R : zrepsA, Zlib_iface.zr_dA R = Z_zrdA.zr_dA -> deflateEnd_cpsA RT R.
Proof.
  intros RT AF AXF FREE R RD.
  assert (RD' : forall m S ch ds, Zlib_iface.zr_dA R m S ch ds ->
     exists L sa, ch = dchunks L /\ dl_S L = S /\ DREPq haI asegs m L sa (dz_z ds) /\ DREL sa ds /\ zstrm_okP (dz_z ds)).
  { intros m S ch ds Z. rewrite RD in Z. destruct Z as (L & sa & E1 & E2 & DQ & DR & PT & ZOK).
    exists L, sa. split; [exact E1|]. split; [exact E2|]. split; [exact DQ|]. split; [exact DR| exact ZOK]. }
  pose proof (deflateEnd_proofA2X RT AF AXF FREE R RD') as H2.
  unfold deflateEnd_cpsA. unfold deflateEnd_cpsA2 in H2.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S As Aw Ap Ah Ab base ds ni ai ti no ao to p1 p2 lo.
  intros FDO MST E0 TP PUB ZR LV DE SOK ENV CRED.
  replace (wint Z_OK) with (wint (d_end za ds)) by (rewrite DE; reflexivity).
  exact (H2 Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m S As Aw Ap Ah Ab base ds ni ai ti no ao to p1 p2 lo
            FDO MST E0 TP PUB ZR LV ltac:(rewrite DE; discriminate) SOK ENV CRED).
Qed.
