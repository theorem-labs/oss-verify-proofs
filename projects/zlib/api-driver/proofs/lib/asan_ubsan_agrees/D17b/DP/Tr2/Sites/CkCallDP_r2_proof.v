(*              for        (           ,     step 2; claim                               ;       's message                ),            
   the PROOF of the site                             (         's statement         ). Tree path D17b/DP/Tr2/Sites/CkCallDP_r2_proof.v.
   Route (      ): the twelve call lemmas of 11-15 D17b/DP/Ck/CkCallDP.v l.116-444 (adler32_z_evt .. adler32_combine_evt), whose
   texts build UNCHANGED over       (with D17b/DP/Ck/CkStmtDP.v and D17b/DP/U2Kit.v, also unchanged; checked in dbe61061), each
   applied to the zlib checksum contract record CkStmtDP.ck_libDP, which stays a Section premise (RULING     b) in the 11-15 arm 26
   form, D17b/DP/Sp/P_cksumO.v:147 [Hypothesis CK : forall fx, @ck_libDP fx], here named CK0 (      ). The r2 statement differs from
   the 11-15 lemmas only by that premise and by [OH.ret_ok ra] written unfolded (Hoare.v:345, SeqExec.v:47); both close by conversion.
   No librep, so no instance is needed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Ck Require CkStmtDP CkCallDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import CkCallDP_r2.   (* LAST *)
Open Scope Z_scope.

Section CkCallProof.
  (** the zlib checksum contracts (11-15 P_cksumO.v:147 CK; RULING     b: a premise until        /        discharge ck_libDP) *)
  Hypothesis CK0 : forall fx, @CkStmtDP.ck_libDP fx.

  Theorem CkCallDP_r2_proof : ck_callDP_r2.
  Proof.
    constructor; intros F fc.
    - exact (CkCallDP.adler32_z_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_z_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_z_null_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_null_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_z_null_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_null_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_combine_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_combine_gen_evt F fc (CK0 _)).
    - exact (CkCallDP.crc32_combine_op_evt F fc (CK0 _)).
    - exact (CkCallDP.adler32_combine_evt F fc (CK0 _)).
  Qed.
End CkCallProof.
