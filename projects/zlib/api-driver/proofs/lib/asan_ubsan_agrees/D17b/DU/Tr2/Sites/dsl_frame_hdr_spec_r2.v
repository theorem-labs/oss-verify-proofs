(*                               (             ) site dsl_frame_hdr_spec_r2; 11-15                                             (dsl_frame_hdr_spec), :73 (dsl_frame_hdr_post), :28 :32 :59 (hbyte, frame_hdr_fun, hdr_post_vmc);                         (fetch_pre). *)
(* The 11-15 UBSan contract of dsl_frame_hdr carried to r2 UBSan (api         , pin             ubsan         , lps         ):
   the entry is the r2 symbol (AddrU.f_dsl_frame_hdr of the r2 image, D17b/DU/DUImg in w2). The r2 code was read off the pin:
   dsl_frame_hdr+0x0..+0x94 (32-byte frame, saves ra s0 s1 s2, misaligned-V trap at +0x94, up to four [jal dsl_fetch], fe from
   prog_len - pc, returns raw in a0) and dsl_fetch+0x0..+0x4c (a leaf: a0..a3 only, traps at +0x4c): the 11-15 shape.
   ONE CHANGE from the 11-15 text: the post keeps ra (x1 = the caller's ra, which dsl_frame_hdr+0x7c reloads), as the plain 11-15
   P_frame_hdr.P_dsl_frame_hdr_post does; the 11-15 UBSan post had x1 existential. The r2 fixed statement U_S03_L wants
   x1 = P_HDR_RA after the call. The image-free helpers are the 11-15 texts renamed with _r2 (hbyte -> hbyte_r2, ...), copied
   here so that this file needs only modules built in w2.
   Module (   ,    ): OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_frame_hdr_spec_r2, file                  
   (UBSan-only: the plain r2 dsl_frame_hdr is a leaf, its contract is          's built H_frame_hdr2, no site).
   Use as a Section hypothesis: [Hypothesis dsl_frame_hdr_spec_r2 : dsl_frame_hdr_spec_r2_stmt.] Proof owner: a library seat
   (   ; dsl_* helper walks), to be named by the lead. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition U_DSL_FRAME_HDR_r2 : Z := AddrU.f_dsl_frame_hdr.

(** one header byte read at pc over (prog_len, payload): (byte, pc') *)
Definition hbyte_r2 (pl : Z) (payload : list byte) (pc : Z) : Z * Z :=
  if pc <? pl then (zbyte_at payload pc, pc + 1) else (0, pc).

(** dsl_frame_hdr as a function of (prog_len, payload, pc): (raw, pc', frame_end') ; op_off' = pc *)
Definition frame_hdr_fun_r2 (pl : Z) (payload : list byte) (pc0 : Z) : Z * Z * Z :=
  let '(raw, pc1) := hbyte_r2 pl payload pc0 in
  let '(lenb, pc2) := hbyte_r2 pl payload pc1 in
  let '(flen, pc4) :=
    (if lenb =? 255 then
       let '(lo, pc3) := hbyte_r2 pl payload pc2 in
       let '(hi, pc4) := hbyte_r2 pl payload pc3 in (lo + 256 * hi, pc4)
     else (lenb, pc2)) in
  let fe := (if flen <=? pl - pc4 then pc4 + flen else pl) in
  (raw, pc4, fe).

Definition hdr_raw_r2 pl payload pc0 : Z := let '(raw, _, _) := frame_hdr_fun_r2 pl payload pc0 in raw.
Definition hdr_pc_r2  pl payload pc0 : Z := let '(_, pc', _) := frame_hdr_fun_r2 pl payload pc0 in pc'.
Definition hdr_fe_r2  pl payload pc0 : Z := let '(_, _, fe) := frame_hdr_fun_r2 pl payload pc0 in fe.

(** the record after the call *)
Definition hdr_post_vmc_r2 (v : vmc) (payload : list byte) : vmc :=
  set_hdr v (mv_pc v) (hdr_pc_r2 (mv_prog_len v) payload (mv_pc v)) (hdr_fe_r2 (mv_prog_len v) payload (mv_pc v)).

(** what dsl_fetch (and so dsl_frame_hdr) needs about V and the payload: V 8-aligned (the UBSan alignment guard) *)
Definition fetch_pre_r2 (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ vA mod 8 = 0 /\ 0 < vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_prog_len v
  /\ 0 < mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Definition dsl_frame_hdr_post_r2 (x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte)
    : machine_state -> Prop :=
  fun ms' => exists (x11 x12 x13 : word) (m' : word -> option byte),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (hdr_raw_r2 (mv_prog_len v) payload (mv_pc v))) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(vA + 16, vA + 40); (sp - 32, sp)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ VAT psegs m' vA (hdr_post_vmc_r2 v payload) /\ u8ro psegs m' (mv_prog v) payload /\ stk psegs m' lo sp.

(** THE SITE STATEMENT *)
Definition dsl_frame_hdr_spec_r2_stmt : Prop :=
  forall (sp vA : Z) (v : vmc) (payload : list byte) (lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  VAT psegs m vA v -> u8ro psegs m (mv_prog v) payload -> mem_inv psegs m -> fetch_pre_r2 vA v payload ->
  stk psegs m lo sp -> lo + 32 <= sp ->
  sp <= vA -> mv_prog v + mv_prog_len v <= lo ->
  evt psegs (dsl_frame_hdr_post_r2 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA v payload lo m)
    (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_DSL_FRAME_HDR_r2) fc None m (seg_rom psegs)).
