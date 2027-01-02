(* reloc14 9996c636a9233cd005b34a7efb82e810 *)
(*                          (            ,        row 33): r2 port of         D17b/DUA/Zi/A_iinitStmt.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_iinitStmt. *)
(* pc-inflate (ASan (B),                      item 2): inflateInit_ on the dsl ASan image.
   zlib 1.4 (                 ; the     's        of         this statement is restated to the 1.4 code).
   Read off the 1.4 ASan image (                                , [a1115] .. [a1115]): inflateInit_ is FOUR
   instructions,
       mv a3,a2 ; mv a2,a1 ; li a1,15 ; j inflateInit2_
   (zlib 1.4's inflateInit_ is `return inflateInit2_(strm, DEF_WBITS, version, stream_size)`; the 1.3.1 image had
   inflateInit2_, inflateReset2, inflateReset and inflateResetKeep inlined here, 391 instructions). So the 1.3.1
   pieces of this text (aiiA_enter, aiiA_za0, aiiA_zaS over the frame aiiA_frame, with aiiA_geo / aiiA_fp / aiiA_fresh)
   have no code left to describe: what remains is the jump, [aiiA_jump]; everything after it is inflateInit2_'s
   pieces (A_i2Stmt: ai2A_enter / ai2A_za0 / ai2A_zaS / ai2A_zf / ai2A_ir) at windowBits 15.
   Kept for their citers: A_II, II_STATE_SIZE, aii_strm. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition A_II : Z := AddrA.f_inflateInit_.                      (** [a1115] *)
(** sizeof(struct inflate_state) on this image *)
Definition II_STATE_SIZE : Z := 7176.

(** the z_stream's fields 48 .. 88: msg, state, zalloc, zfree, opaque *)
Definition aii_strm (msg st zah zfh opq : Z) : list cell :=
  [C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)].

Section Stmts.
Context {rc : runConstT}.

(** [aiiA_jump]: inflateInit_(strm, version, stream_size) is inflateInit2_(strm, 15, version, stream_size): from
    inflateInit_'s entry (a0 = strm, a1 = version, a2 = stream_size) the four instructions reach inflateInit2_'s entry
    with a1 = 15, a2 = version, a3 = stream_size and every other register, the stack and the memory unchanged *)
Definition aiiA_jump : Prop :=
  forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (Q : machine_state -> Prop) (m : mem)
         (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
          x30 x31 : word),
    rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> mem_inv psegs m ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 15) x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrA.f_inflateInit2_) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
               x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 A_II) fc None m (seg_rom psegs)).
End Stmts.
