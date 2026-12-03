(*                              SITE STATEMENT dsl_take_spec_r2 (        R3,    ,    ,    ,      UBSan-only,                  ) =
   the 11-15 UBSan lemma dsl_take_spec,                                                                   (its vocabulary: the
   same file, U_DSL_TAKE :28, U_EMPTY_STR :29, take_w / take_ptr / take_vmc :32-38, dsl_take_post :76-85; text taken from the
   plain-tactic source w2 D17b/DU/Sp/H_take.v, read through the replay filter), carried to r2          UBSAN (pin            
           , lps         ). r2 changes: none but the address table (U_DSL_TAKE = AddrU.f_dsl_take and U_EMPTY_STR =
   AddrU.a___init_libc_2 of the r2 UBSan AddrU: the "" dsl_take returns past the frame is the .rodata NUL right before
   target_run's "def_header wb=..." format, the same symbol name as 11-15). u16_pc / u16_val are the built w2 module
   D17b/DU/Sp/H_u16 (   ). Checked against the r2 UBSan pin (objdump, function-relative): dsl_take+0x0..dsl_take+0xd8 has the
   11-15 shape (two jal dsl_u8 for the u16 operand at +0x24 / +0x30, the "" literal by auipc at +0xb4, ret at +0xd8, the UBSan
   trap at +0xdc). Callers on r2 UBSan: arm 8 target_run+0x1734 (ra +0x1738, cap 256, n at SPF+1152) and dsl_cstr+0x24.
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsl_take_spec_r2.
   Use: [Hypothesis dsl_take_spec_r2 : dsl_take_spec_stmt_r2.] Proof owner (   ):        (dsl_* helpers), as dsl_flag_spec_r2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32 H_u16 H_bounded.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition U_DSL_TAKE : Z := AddrU.f_dsl_take.
Definition U_EMPTY_STR : Z := AddrU.a___init_libc_2.     (** the "" dsl_take returns past the frame (.rodata) *)

(** after the two operand bytes: pc1 = u16_pc; the slice *)
Definition take_w (v : vmc) (payload : list byte) (cap : Z) : Z :=
  let pc1 := u16_pc v payload in
  if pc1 <? mv_frame_end v then Z.min ((u16_val v payload) mod (cap + 1)) (mv_frame_end v - pc1) else 0.
Definition take_ptr (v : vmc) (payload : list byte) : Z :=
  let pc1 := u16_pc v payload in
  if pc1 <? mv_frame_end v then mv_prog v + pc1 else U_EMPTY_STR.
Definition take_vmc (v : vmc) (payload : list byte) (cap : Z) : vmc := set_pc v (u16_pc v payload + take_w v payload cap).

Definition dsl_take_post (x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x1 x11 x12 x13 x14 x15 : word) (m' : word -> option byte),
    ms' = MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (take_ptr v payload)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 48, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (take_vmc v payload cap) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp
    /\ rw_cells psegs m' OA [C8 (Z_to_bv 64 (take_w v payload cap))].

(** the 11-15 lemma [dsl_take_spec] (H_take.v:87), closed *)
Definition dsl_take_spec_stmt_r2 : Prop :=
  forall (sp vA OA : Z) (v : vmc) (payload : list byte) (cap lo : Z) (junk : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> u8_pre vA v payload ->
  0 <= cap <= 65535 ->
  rw_cells psegs m OA [C8 junk] -> OA mod 8 = 0 -> (OA + 8 <= vA \/ vA + VSIZE <= OA) -> (OA + 8 <= sp - 48 \/ sp <= OA) ->
  (OA + 8 <= mv_prog v \/ mv_prog v + mv_prog_len v <= OA) ->
  stk psegs m lo sp -> lo + 48 <= sp ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (dsl_take_post x3 x4 x5 x6 x7 x8 x9 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 cap) (Z_to_bv 64 OA) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_TAKE) fc None m (seg_rom psegs)).
