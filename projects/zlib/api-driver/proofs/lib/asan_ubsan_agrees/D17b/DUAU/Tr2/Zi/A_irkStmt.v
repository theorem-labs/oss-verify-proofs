(*                        (            ,                   ; api r2         , ASAN+UBSAN pin                     , lps
           ): D17b/DUAU/Tr2/Zi/A_irkStmt.v, the AU KIT port of the 11-15 ASan+UBSan text D17b/Both/DUA/Zi/A_irkStmt.v (            unreplayed edition, md5
   7beef14257e20900b7bb1edd5da5511c) by                                          e1 rules (module paths only: D17b/Both -> D17b/DUAU/Tr2,
   AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USp{Frame,Inv} -> DU/Tr2/PSp{Frame,Inv}) + the            kit path rule (Both/DUA/Sp/<kit> ->
   DUAU/Tr2/Sp/<kit>). Image values: see the RETARGET notes below this header (none = the 11-15 values). *)
(* RETARGET r1 (           ,                    +              ): rng RNG                  (the 11-15 image [img_lo, img_hi)) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). *)
(* RETARGET r1 G3 (                  ): R4: inflateResetKeep not in the r2 pin (no f_inflateResetKeep): Definition
   A_IRK and Section Stmts (the contract airkA) dropped; airkA_geo, airkA_fp, airk_state0, airk_state1 kept (A_irStmt
   uses airk_state0 / airk_state1). *)
(* reloc14 2a21dbac5332d337cb270c2ecc40dbad *)
(* BOTH-image text Both/DUA/Zi/A_irkStmt.v (b5 (                ), seat of             ,           ), handed in in
                     NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the both twin of                   , NOT built,
   NOT a delivery. Made by                     (rules                        ) from the ASan template:
   - the Require lines and module paths of bound texts gain `.Both.`; the image's length          ->         ;
   - A_IRK_RA_MS has NO both value and leaves: the both inflateResetKeep calls nothing (266 instructions, both listing
     l.111731-      ; the 16 bytes at strm + 40 are stored inline);
   - [airkA] (entry to return) KEEPS ITS TEXT, as              ruled for A_irStmt.airA (      ): its memset premises
     are no longer used and stay as premises a caller supplies; the stack bound stays 48 + AM_STK although the both
     frame is 16 bytes with only ra saved (l.111731-      ): a bound above what the code uses, JUDGED and KEPT so
     that airkA_geo / airkA_fp and every caller keep their form (A_irwStmt.IRK_STACK_A is kept the same way).
   The comment below is the ASan template's and describes the ASan image. *)
(* pc-inflate (ASan inflate API ring,           item 2): inflateResetKeep on the set-16 dsl ASan image (       , 241
   instructions) as one machine piece in evtF, in inflateInit_'s cut (A_iinitStmt: concrete cells, the shadow checks,
   __asan_memset taken by mmap-port's footprint contract CalleeF6a.asan_memset_run6aF). The body (asanB/A-inflateResetKeep.s):
   - inflateStateCheck (strm, zalloc, zfree, state non-NULL; state->strm = strm; HEAD <= mode <= SYNC), each 8-byte
     field read through its shadow byte, the mode through the 4-byte check (lb; its slow path);
   - total_in := 0, state->total := 0, then one __asan_memset of 16 bytes (total_out and msg);
   - if wrap: adler := wrap & 1;
   - mode HEAD, last 0, havedict 0, flags -1, dmax 32768, head NULL, hold 0, bits 0, lencode / distcode / next := codes,
     sane 1, back -1; return Z_OK.
   The piece takes the stream as a live one (every check passes); a failing check returns Z_STREAM_ERROR, which no caller
   on a represented stream reaches (srep_infA gives the facts).
   zlib 1.4 (                 , read off the 1.4 ASan image,                                          ..        ):
   - the struct's 1.4 layout (J6S/ISLayout): wrap 16, havedict 24, flags 28, dmax 32, total 48, head 56, hold 96,
     bits 104, lencode 120, distcode 128, next 160, codes 1384, sane 7160, back 7164;
   - one more store: strm->data_type := 0 (        ..        : the 4-byte check on strm + 88, then sw zero), as the
     model's inflateResetKeep has it (spec/zmodel/Inflate.v, zs_set_data_type 0);
   - `jal __asan_memset` at + 0x12c (1.3.1: + 0x114). *)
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
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.


(** where things lie: the 48-byte frame and __asan_memset's stack window below it on the thread stack; the z_stream and
    the state apart from both and from each other (application memory above the image) *)
Definition airkA_geo (sp lo pv S : Z) : Prop :=
  lo + 48 + AM_STK <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 48 - AM_STK
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAU.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAU.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAU.img_hi <= lo.

(** the footprint: the image, the frame with the memset stack window, the z_stream and the state with their shadow *)
Definition airkA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 48 - AM_STK) (48 + AM_STK)
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

(** the state fields inflateResetKeep reads or writes, as it finds them and as it leaves them *)
Definition airk_state0 (m : mem) (pv S mode last wrap hd fl dm tot head hold bits lc dc nx sane back : Z) : Prop :=
  rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap)]
  /\ rw_cells psegs m (S + 24) [C4 (Z_to_bv 64 hd); C4 (Z_to_bv 64 fl); C4 (Z_to_bv 64 dm)]
  /\ rw_cells psegs m (S + 48) [C8 (Z_to_bv 64 tot); C8 (Z_to_bv 64 head)]
  /\ rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 hold); C4 (Z_to_bv 64 bits)]
  /\ rw_cells psegs m (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]
  /\ rw_cells psegs m (S + 160) [C8 (Z_to_bv 64 nx)]
  /\ rw_cells psegs m (S + 7160) [C4 (Z_to_bv 64 sane); C4 (Z_to_bv 64 back)].
Definition airk_state1 (m : mem) (pv S wrap : Z) : Prop :=
  airk_state0 m pv S 16180 0 wrap 0 (-1) 32768 0 0 0 0 (S + 1384) (S + 1384) (S + 1384) 1 (-1).

