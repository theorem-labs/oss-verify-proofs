(*                              SITE STATEMENT dsl_flag_spec_r2 (        R3,    ,    ,    ) = the 11-15 UBSan lemma
   dsl_flag_spec,                                                                   (its vocabulary: the same file,
   U_DSL_FLAG :24, flag_bits / flag_nbits / flag_pc / flag_val / flag_vmc :27-35, flag_ok :58, dsl_flag_post :61-71; read
   through the replay filter), carried to r2          UBSAN (pin                     , lps         ).
   r2 changes: none but the address table (U_DSL_FLAG = AddrU.f_dsl_flag of the r2 UBSan AddrU; obyte is the built
   D17b/DU/Sp/U_u32.obyte, the same text). Checked against the r2 UBSan pin (objdump, function-relative):
   dsl_flag+0x0..dsl_flag+0x5c is the 11-15 shape: frame 16 (ra +8, s0 +0); the UBSan alignment guard on V (andi 7 ->
   unimp at +0x5c); nbits at V+580: 0 -> jal dsl_u8 (ra dsl_flag+0x30), bits := byte, nbits := 8; bit = bits & 1;
   bits >>= 1 (srlw), nbits -= 1; ret. Writes V+16 (via dsl_u8), V+576 / V+580, the 16 bytes below sp.
   Callers on r2 UBSan: the arms 1, 2, 3, 8, 14, 24, 25, 27 (e.g. arm 3: target_run+0x1d54, ra target_run+0x1d58).
   Use: [Hypothesis dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.] (R3.2: the hypothesis carries the site name).
   Proof owner (   ):        (dsl_* helpers) unless the lead names another. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition U_DSL_FLAG : Z := AddrU.f_dsl_flag.

(** the reservoir after the optional refill, and the pc *)
Definition flag_bits (v : vmc) (payload : list byte) : Z :=
  if mv_nbits v =? 0 then fst (obyte (mv_frame_end v) payload (mv_pc v)) else mv_bits v.
Definition flag_nbits (v : vmc) : Z := if mv_nbits v =? 0 then 8 else mv_nbits v.
Definition flag_pc (v : vmc) (payload : list byte) : Z :=
  if mv_nbits v =? 0 then snd (obyte (mv_frame_end v) payload (mv_pc v)) else mv_pc v.
(** the bit returned and the record left *)
Definition flag_val (v : vmc) (payload : list byte) : Z := Z.land (flag_bits v payload) 1.
Definition flag_vmc (v : vmc) (payload : list byte) : vmc :=
  set_bits (set_pc v (flag_pc v payload)) (Z.shiftr (flag_bits v payload) 1) (flag_nbits v - 1).

(** the reservoir invariant every caller keeps (initially bits = nbits = 0): at most 8 pending bits of one byte *)
Definition flag_ok (v : vmc) : Prop := 0 <= mv_bits v < 256 /\ 0 <= mv_nbits v <= 8.

Definition dsl_flag_post (x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (flag_val v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 16, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (flag_vmc v payload) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp.

(** the 11-15 lemma [dsl_flag_spec] (H_flag.v:65-72), word for word over the r2 UBSan image *)
Definition dsl_flag_spec_stmt_r2 : Prop :=
  forall (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload -> flag_ok v ->
  stk psegs m lo sp -> lo + 16 <= sp ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (dsl_flag_post x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_FLAG) fc None m (seg_rom psegs)).
