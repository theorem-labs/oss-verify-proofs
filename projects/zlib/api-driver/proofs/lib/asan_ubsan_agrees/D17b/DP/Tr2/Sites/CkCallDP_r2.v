(*                              SITE family CkCallDP_r2 (              ), from 11-15 D17b/DP/Ck/CkCallDP.v l.106-111 (ck_post)
   and its twelve call lemmas l.116 adler32_z_evt, l.150 adler32_evt, l.182 crc32_z_evt, l.213 crc32_evt, l.245 adler32_z_null_evt,
   l.272 adler32_null_evt, l.299 crc32_z_null_evt, l.326 crc32_null_evt, l.353 crc32_combine_evt, l.376 crc32_combine_gen_evt,
   l.399 crc32_combine_op_evt, l.422 adler32_combine_evt, carried to r2 (the 11-15 arm 26 hypothesis CK, D17b/DP/Sp/P_cksumO.v:147,
   is the record CkStmtDP.ck_libDP these lemmas are proved from).
   Changes from the 11-15 text, all forced by what w2 builds for r2:
   - each lemma's premise [@ck_libDP (OP.mkFP F fc)] is NOT in the statement: the site prover (      ) proves each statement from
     the r2 CkStmtDP record (its text carries to r2 unchanged: on the r2 plain pin crc32_z has the 80-byte frame, adler32_z the
     32-byte frame (at adler32_z+0x68), crc32 / adler32 are [zext.w a2 ; j <_z>] wrappers, the combine functions are leaves);
     the top-level PropExec / Hoare / CatSim the record needs are not built for r2 yet;
   - [OH.ret_ok ra] is written unfolded, [Z_to_bv 64 (jalr_tgtZ ra 0) = ra]: Hoare.v:345 ret_ok k := v_jalr k 0 = k and
     SeqExec.v:47 v_jalr x imm := Z_to_bv 64 (jalr_tgtZ x imm), jalr_tgtZ from the built Lib/PropExec (Hoare and SeqExec
     are not built for r2);
   - the entry pcs DP_* are the 11-15 CkStmtDP.v l.23-25 names over the r2 address table D17b/DP/AddrP.
   The models are the 11-15 ones (cks/CkModel: adler32_z_model, crc32_z_model, crc32_combine, crc32_combine_gen,
   crc32_combine_op, adler32_combine_model; image free).
   Use as ONE Section hypothesis  CK : ck_callDP_r2  (Import this module). Proof owner:         *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
Open Scope Z_scope.

(** entry pcs on plain (11-15 CkStmtDP.v l.23-25) *)
Definition DP_CRC32_Z : Z := AddrP.f_crc32_z.        Definition DP_CRC32 : Z := AddrP.f_crc32.
Definition DP_CRC32_COMBINE : Z := AddrP.f_crc32_combine.  Definition DP_CRC32_COMBINE_GEN : Z := AddrP.f_crc32_combine_gen.  Definition DP_CRC32_COMBINE_OP : Z := AddrP.f_crc32_combine_op.
Definition DP_ADLER32_Z : Z := AddrP.f_adler32_z.      Definition DP_ADLER32 : Z := AddrP.f_adler32.            Definition DP_ADLER32_COMBINE : Z := AddrP.f_adler32_combine.

(** the common post of a checksum call: a0 = the model value, the callee's frame [usp - fr, usp) munched, all else kept *)
Definition ck_post (ra : word) (usp lo : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (res fr : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F ra fc None m' (seg_rom psegs)
    /\ munch [(usp - fr, usp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo usp.

Definition adler32_z_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 32 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 32) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 32 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32_Z) fc None m (seg_rom psegs)).

Definition adler32_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 32 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 32) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 32 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32) fc None m (seg_rom psegs)).

Definition crc32_z_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp c adr len lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 80 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 80) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 80 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_Z) fc None m (seg_rom psegs)).

Definition crc32_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp c adr len v lo : Z) (bs : list byte) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 80 <= usp -> usp < 2^64 -> (1 <= len -> adr + len <= usp - 80) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 80 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32) fc None m (seg_rom psegs)).

Definition adler32_z_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 32 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 32 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32_Z) fc None m (seg_rom psegs)).

Definition adler32_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 32 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 32 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32) fc None m (seg_rom psegs)).

Definition crc32_z_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 80 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 80 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_Z) fc None m (seg_rom psegs)).

Definition crc32_null_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> AddrP.img_hi <= lo -> lo + 80 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 80 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32) fc None m (seg_rom psegs)).

Definition crc32_combine_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp crc1 crc2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrP.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine crc1 crc2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE) fc None m (seg_rom psegs)).

Definition crc32_combine_gen_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrP.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_gen len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_GEN) fc None m (seg_rom psegs)).

Definition crc32_combine_op_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp crc1 crc2 op lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrP.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_op crc1 crc2 op) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_CRC32_COMBINE_OP) fc None m (seg_rom psegs)).

Definition adler32_combine_evt_r2 : Prop := forall (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a1 a2 len2 lo : Z) (m : word -> option byte)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrP.img_hi <= lo -> lo <= usp ->
  evt psegs (ck_post ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_combine_model a1 a2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 DP_ADLER32_COMBINE) fc None m (seg_rom psegs)).

(** the twelve as ONE record (the arm takes it as ONE hypothesis CK, as the 11-15 arm took CkStmtDP.ck_libDP) *)
Record ck_callDP_r2 : Prop := mkCkCallDP_r2 {
  ckc_adler32_z : adler32_z_evt_r2;           ckc_adler32 : adler32_evt_r2;
  ckc_crc32_z : crc32_z_evt_r2;               ckc_crc32 : crc32_evt_r2;
  ckc_adler32_z_null : adler32_z_null_evt_r2; ckc_adler32_null : adler32_null_evt_r2;
  ckc_crc32_z_null : crc32_z_null_evt_r2;     ckc_crc32_null : crc32_null_evt_r2;
  ckc_crc32_combine : crc32_combine_evt_r2;   ckc_crc32_combine_gen : crc32_combine_gen_evt_r2;
  ckc_crc32_combine_op : crc32_combine_op_evt_r2;
  ckc_adler32_combine : adler32_combine_evt_r2 }.
