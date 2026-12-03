(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
Open Scope Z_scope.

 
Definition DP_CRC32_Z : Z := AddrUS.f_crc32_z.        Definition DP_CRC32 : Z := AddrUS.f_crc32.
Definition DP_CRC32_COMBINE : Z := AddrUS.f_crc32_combine.  Definition DP_CRC32_COMBINE_GEN : Z := AddrUS.f_crc32_combine_gen.  Definition DP_CRC32_COMBINE_OP : Z := AddrUS.f_crc32_combine_op.
Definition DP_ADLER32_Z : Z := AddrUS.f_adler32_z.      Definition DP_ADLER32 : Z := AddrUS.f_adler32.            Definition DP_ADLER32_COMBINE : Z := AddrUS.f_adler32_combine.

 
Definition ck_post (ra : word) (usp lo : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (res fr : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F ra fc None m' (seg_rom psegsUS)
    /\ munch [(usp - fr, usp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo usp.

Definition adler32_z_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegsUS m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 128) ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32_Z) fc None m (seg_rom psegsUS)).

Definition adler32_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegsUS m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 128) ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32) fc None m (seg_rom psegsUS)).

Definition crc32_z_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp c adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegsUS m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 112) ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_Z) fc None m (seg_rom psegsUS)).

Definition crc32_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp c adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegsUS m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 112) ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32) fc None m (seg_rom psegsUS)).

Definition adler32_z_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32_Z) fc None m (seg_rom psegsUS)).

Definition adler32_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 128 <= usp -> usp < 2^64 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 128 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32) fc None m (seg_rom psegsUS)).

Definition crc32_z_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_Z) fc None m (seg_rom psegsUS)).

Definition crc32_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo + 112 <= usp -> usp < 2^64 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 112 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32) fc None m (seg_rom psegsUS)).

Definition crc32_combine_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo <= usp ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine crc1 crc2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE) fc None m (seg_rom psegsUS)).

Definition crc32_combine_gen_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= len2 < 2 ^ 63 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo <= usp ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_gen len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_GEN) fc None m (seg_rom psegsUS)).

Definition crc32_combine_op_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo <= usp ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_op crc1 crc2 op) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_OP) fc None m (seg_rom psegsUS)).

Definition adler32_combine_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a1 a2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegsUS m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegsUS m lo usp -> AddrUS.img_hi <= lo -> lo <= usp ->
  evt psegsUS (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_combine_model a1 a2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32_COMBINE) fc None m (seg_rom psegsUS)).

 
Record ck_callDP_r2 : Prop := mkCkCallDP_r2 {
  ckc_adler32_z : adler32_z_evt_r2;           ckc_adler32 : adler32_evt_r2;
  ckc_crc32_z : crc32_z_evt_r2;               ckc_crc32 : crc32_evt_r2;
  ckc_adler32_z_null : adler32_z_null_evt_r2; ckc_adler32_null : adler32_null_evt_r2;
  ckc_crc32_z_null : crc32_z_null_evt_r2;     ckc_crc32_null : crc32_null_evt_r2;
  ckc_crc32_combine : crc32_combine_evt_r2;   ckc_crc32_combine_gen : crc32_combine_gen_evt_r2;
  ckc_crc32_combine_op : crc32_combine_op_evt_r2;
  ckc_adler32_combine : adler32_combine_evt_r2 }.
