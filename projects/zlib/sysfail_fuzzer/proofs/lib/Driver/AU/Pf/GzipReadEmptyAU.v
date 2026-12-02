(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipReadEntryAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation image := DAUSImg.psegsAUS.
Local Notation wz := (Z_to_bv 64).
Module Entry := GzipReadEntryAU.
Module Frame := GzipReadFrameAU.

Lemma native ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RNG lo :
  bv_unsigned a2 = 0 -> Frame.grd_fr_preA sp m RNG lo ->
  ExecF.evtF image RNG
    (fun ms => exists m', ms =
       MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (ret_pc ra) fc None m' (seg_rom image) /\
       munch [(bv_unsigned sp - Frame.frame_size,bv_unsigned sp)] m m' /\
       mem_inv image m' /\ stk image m' lo (bv_unsigned sp) /\ wmono image m m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz AddrAUS.f_gz_read) fc None m (seg_rom image)).
Proof.
  intros zero pre. apply Frame.word_of_unsignedL in zero. subst a2.
  eapply ExecF.evtF_cut.
  - exact (Entry.gz_read_entry_zero_walkA ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RNG lo pre).
  - intros ms (j & m' & -> & changed & frame & valid & stack & writable).
    destruct pre as (_ & _ & geometry & area).
    eapply ExecF.evtF_mono.
    + eapply Entry.gz_read_exit_walkA. exact (conj frame (conj stack (conj valid (conj geometry area)))).
    + intros ms (-> & restored). rewrite Z_to_bv_bv_unsigned.
      exists m'. exact (conj eq_refl (conj changed (conj valid (conj restored writable)))).
Qed.
