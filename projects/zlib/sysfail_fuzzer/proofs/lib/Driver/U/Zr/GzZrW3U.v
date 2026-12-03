(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).

Local Ltac zred :=
  cbn [gz_set_next_in gz_set_avail_in gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how
       gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
       gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_bufs gz_ptr_val].

 
Lemma zero_after_memset : forall (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p n : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (spe : word) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> 0 < n < 2^31 -> 0 <= ia < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  mem_inv psegsUS m ->
  (forall (m' : mem),
     munch [(p + 136, p + 148)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gz_set_next_in (GpBuf 0) (gz_set_avail_in n g)) pa ma ia oa nx st0 jk hw ef rs fn
                             ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_zero + 148)) (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                (Z_to_bv 64 n) (Z_to_bv 64 p) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_gz_comp) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -48)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 n)
                        a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gz_zero + 124)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp HPH Hn Hia Hc L1 L2 L3 L4 MI HP.
  pose proof (munch_refl [(p + 136, p + 148)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eapply HP; [exact MU | exact WM | exact MI |].
  unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *. zred.
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)). rewrite Z.add_0_r.
  exact Hc.
Qed.
