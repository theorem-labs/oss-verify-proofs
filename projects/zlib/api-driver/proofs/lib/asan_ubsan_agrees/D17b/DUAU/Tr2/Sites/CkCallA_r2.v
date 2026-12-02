(*                       SITE family CkCallA_r2 for the ASAN+UBSAN build (           ; the              's word       ;        
                    ), the AU TWIN of          's                                  REVISION 2 of the AU twin (          ,
         ,          's findings, mirrored from the ASan revision 3, md5         ): (1) in the ten non-leaf parts the stack floor
   is the 11-15 one, D17b/DUAU/Tr2/LayoutA.HIGHMEM_LO <= lo (in place of AddrAU.img_hi <= lo, which let the callee frame lie on
   shadow memory, so the register saves could overwrite a table's shadow byte; the asan-ubsan pin's crc32_z has the same 70
   shadow-checked report sites as the ASan pin's); the two leaves keep img_hi <= lo; (2) the buffer disjunction and the
   buffer's rng are unguarded (the 11-15 ck_buf form), only the shadow facts stay under 1 <= len. Revision 1 (d0086ec9) is in
                                                 Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.
   The text below is the ASan revision 3 with the image vocabulary only changed (                              ;                   
   shows no other difference): AddrA -> AddrAU, DAImg -> DAUImg, D17b.DUA -> D17b.DUAU (ShadowA, LayoutA), and the adler32_z frame
   160 -> 176 (the asan-ubsan pin's adler32_z frame = the 11-15 CK_ADLER32Z_STACK;                            ). The 11-15 source
   is             unreplayed D17b/Both/AU21e/CkA/CkAIface.v (crc32_z_stmtA .. adler32_combine_stmtA). Symbol plus offset only.
   Use as ONE Section hypothesis  CKA : ck_callA_r2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on the r2 ASan+UBSan pin *)
Definition A_CRC32_Z : Z := AddrAU.f_crc32_z.        Definition A_CRC32 : Z := AddrAU.f_crc32.
Definition A_CRC32_COMBINE : Z := AddrAU.f_crc32_combine.  Definition A_CRC32_COMBINE_GEN : Z := AddrAU.f_crc32_combine_gen.  Definition A_CRC32_COMBINE_OP : Z := AddrAU.f_crc32_combine_op.
Definition A_ADLER32_Z : Z := AddrAU.f_adler32_z.      Definition A_ADLER32 : Z := AddrAU.f_adler32.            Definition A_ADLER32_COMBINE : Z := AddrAU.f_adler32_combine.

(** the common post of a checksum call (CkCallDP_r2.ck_post over the ASan image) *)
Definition ck_postA (ra : word) (usp lo : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (res fr : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 res) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F ra fc None m' (seg_rom psegs)
    /\ munch [(usp - fr, usp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo usp.

(** the tables the crc functions read (their loads are instrumented): zero shadow over the objects *)
Definition ck_tabsA (m : mem) : Prop :=
  shz0 psegs m AddrAU.d_crc_table 1024 /\ shz0 psegs m AddrAU.d_crc_braid_table 4096 /\ shz0 psegs m AddrAU.d_x2n_table 128.

(** the buffer's shadow and footprint (a non-empty buffer): each byte addressable, the buffer and its shadow in RNG *)
Definition ck_shA (RNG : footprint) (m : mem) (adr len : Z) : Prop :=
  rng RNG adr len /\ (1 <= len -> shz psegs m adr len /\ rng RNG (shadow_of adr) (Z.of_nat (nshz adr len))).

(** the footprint every call needs: the image and its shadow (the tables, the shadow base's GOT word and variable), and
    the stack from the floor to the call's sp *)
Definition ck_rngA (RNG : footprint) (lo usp : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
  /\ rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo)
  /\ rng RNG lo (usp - lo).

Definition adler32_z_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a adr len lo : Z) (bs : list byte) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 176 <= usp -> usp < 2^64 ->
  (adr + len <= lo \/ (usp <= adr /\ adr + len <= 2^47)) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  shbase_ok psegs m -> ck_shA RNG m adr len -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 176 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_ADLER32_Z) fc None m (seg_rom psegs)).

Definition adler32_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a adr len v lo : Z) (bs : list byte) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= a < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 176 <= usp -> usp < 2^64 ->
  (adr + len <= lo \/ (usp <= adr /\ adr + len <= 2^47)) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  shbase_ok psegs m -> ck_shA RNG m adr len -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_z_model a (map bv_unsigned bs)) 176 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_ADLER32) fc None m (seg_rom psegs)).

Definition crc32_z_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp c adr len lo : Z) (bs : list byte) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 144 <= usp -> usp < 2^64 ->
  (adr + len <= lo \/ (usp <= adr /\ adr + len <= 2^47)) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  shbase_ok psegs m -> ck_tabsA m -> ck_shA RNG m adr len -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 144 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_CRC32_Z) fc None m (seg_rom psegs)).

Definition crc32_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp c adr len v lo : Z) (bs : list byte) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  bytes_at psegs m adr bs -> Z.of_nat (length bs) = len -> 1 <= adr -> adr + len < 2^64 -> 0 <= c < 2^64 ->
  0 <= v < 2^64 -> v mod 2^32 = len ->
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 144 <= usp -> usp < 2^64 ->
  (adr + len <= lo \/ (usp <= adr /\ adr + len <= 2^47)) ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra ->
  shbase_ok psegs m -> ck_tabsA m -> ck_shA RNG m adr len -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_z_model adr c (map bv_unsigned bs)) 144 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 adr) (Z_to_bv 64 v) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_CRC32) fc None m (seg_rom psegs)).

(** the NULL-buffer calls (the arm's adler32(0, NULL, 0) .. crc32_z(0, NULL, 0)): 1 for adler, 0 for crc *)
Definition adler32_z_null_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 176 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> shbase_ok psegs m -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 176 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_ADLER32_Z) fc None m (seg_rom psegs)).

Definition adler32_null_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a0w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 176 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> shbase_ok psegs m -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 1 176 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_ADLER32) fc None m (seg_rom psegs)).

Definition crc32_z_null_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 144 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 144 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_CRC32_Z) fc None m (seg_rom psegs)).

Definition crc32_null_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a0w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  stk psegs m lo usp -> HIGHMEM_LO <= lo -> lo + 144 <= usp -> usp < 2^64 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 0 144 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 a0w (Z_to_bv 64 0) a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_CRC32) fc None m (seg_rom psegs)).

Definition crc32_combine_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp crc1 crc2 len2 lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> HIGHMEM_LO <= lo ->
  lo + 16 <= usp -> shbase_ok psegs m -> ck_tabsA m -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine crc1 crc2 len2) 16 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_CRC32_COMBINE) fc None m (seg_rom psegs)).

Definition crc32_combine_gen_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp len2 lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> HIGHMEM_LO <= lo ->
  lo + 16 <= usp -> shbase_ok psegs m -> ck_tabsA m -> ck_rngA RNG lo usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_gen len2) 16 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 len2) a1w a2w a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_CRC32_COMBINE_GEN) fc None m (seg_rom psegs)).

Definition crc32_combine_op_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp crc1 crc2 op lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= crc1 < 2 ^ 32 -> 0 <= crc2 < 2 ^ 64 -> 0 <= op < 2 ^ 64 -> op mod 2 ^ 32 <> 0 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrAU.img_hi <= lo -> lo <= usp ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (crc32_combine_op crc1 crc2 op) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 crc1) (Z_to_bv 64 crc2) (Z_to_bv 64 op) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_CRC32_COMBINE_OP) fc None m (seg_rom psegs)).

Definition adler32_combine_evtA_r2 : Prop := forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32),
  forall (ra : word) (usp a1 a2 len2 lo : Z) (m : mem)
         (gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  0 <= a1 < 2 ^ 64 -> 0 <= a2 < 2 ^ 64 -> 0 <= len2 < 2 ^ 63 ->
  mem_inv psegs m -> Z_to_bv 64 (jalr_tgtZ ra 0) = ra -> usp < 2^64 -> stk psegs m lo usp -> AddrAU.img_hi <= lo -> lo <= usp ->
  (* revision 2 (         's finding,       ): adler32_combine loads a .rodata constant (auipc a3 ; ld a3,-724(a3) at
     adler32_combine+0x4 .. +0x1c, not instrumented): the image in the footprint, the 11-15 rng_aimg RNG *)
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
  evtF psegs RNG (ck_postA ra usp lo gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (adler32_combine_model a1 a2 len2) 0 m)
      (MS (mkR ra (Z_to_bv 64 usp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a1) (Z_to_bv 64 a2) (Z_to_bv 64 len2) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_ADLER32_COMBINE) fc None m (seg_rom psegs)).

(** the twelve as ONE record (the arm takes it as ONE hypothesis CKA, as the plain arm takes CkCallDP_r2.ck_callDP_r2) *)
Record ck_callA_r2 : Prop := mkCkCallA_r2 {
  cka_adler32_z : adler32_z_evtA_r2;           cka_adler32 : adler32_evtA_r2;
  cka_crc32_z : crc32_z_evtA_r2;               cka_crc32 : crc32_evtA_r2;
  cka_adler32_z_null : adler32_z_null_evtA_r2; cka_adler32_null : adler32_null_evtA_r2;
  cka_crc32_z_null : crc32_z_null_evtA_r2;     cka_crc32_null : crc32_null_evtA_r2;
  cka_crc32_combine : crc32_combine_evtA_r2;   cka_crc32_combine_gen : crc32_combine_gen_evtA_r2;
  cka_crc32_combine_op : crc32_combine_op_evtA_r2;
  cka_adler32_combine : adler32_combine_evtA_r2 }.
