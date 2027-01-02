(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zi/A_iinitStmt.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zi/A_iinitStmt.v (            unreplayed edition, md5
   008739aaf9448ad3c0c88334ad397250) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_iinitStmt.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none.
   `aiiA_jump` IS OMITTED (my lead's ruling 1;               ): the both inflateInit_ is a body of its own, stated in
   the new text                         This twin keeps A_II, II_STATE_SIZE and aii_strm, which other texts cite by
   name. The comment below is the ASan template's and describes the ASan image. *)
(* reloc14 9996c636a9233cd005b34a7efb82e810 *)
(* pc-inflate (ASan (B),                      item 2): inflateInit_ on the dsl ASan image.
   zlib 1.4 (                 ; the     's        of         this statement is restated to the 1.4 code).
   Read off the 1.4 ASan image (                                ,         ..        ): inflateInit_ is FOUR
   instructions,
       mv a3,a2 ; mv a2,a1 ; li a1,15 ; j inflateInit2_
   (zlib 1.4's inflateInit_ is `return inflateInit2_(strm, DEF_WBITS, version, stream_size)`; the 1.3.1 image had
   inflateInit2_, inflateReset2, inflateReset and inflateResetKeep inlined here, 391 instructions). So the 1.3.1
   pieces of this text (aiiA_enter, aiiA_za0, aiiA_zaS over the frame aiiA_frame, with aiiA_geo / aiiA_fp / aiiA_fresh)
   have no code left to describe: what remains is the jump, [aiiA_jump]; everything after it is inflateInit2_'s
   pieces (A_i2Stmt: ai2A_enter / ai2A_za0 / ai2A_zaS / ai2A_zf / ai2A_ir) at windowBits 15.
   Kept for their citers: A_II, II_STATE_SIZE, aii_strm. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition A_II : Z := AddrAU.f_inflateInit_.                      (**         *)
(** sizeof(struct inflate_state) on this image *)
Definition II_STATE_SIZE : Z := 7176.

(** the z_stream's fields 48 .. 88: msg, state, zalloc, zfree, opaque *)
Definition aii_strm (msg st zah zfh opq : Z) : list cell :=
  [C8 (Z_to_bv 64 msg); C8 (Z_to_bv 64 st); C8 (Z_to_bv 64 zah); C8 (Z_to_bv 64 zfh); C8 (Z_to_bv 64 opq)].

(* aiiA_jump: omitted in the both layer (see the header) *)
