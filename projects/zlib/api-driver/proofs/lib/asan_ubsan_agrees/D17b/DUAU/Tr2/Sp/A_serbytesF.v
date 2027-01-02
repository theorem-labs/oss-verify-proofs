(*                      (               , the dsl_ser_bytes part;            's assignment           and YES          ; api r2
           , ASAN+UBSAN pin             82286177, lps         ):                               , the AU twin of the 11-15 Both text
   below, by the shared                (                               +                , then                +                ).
   BYTECMP (                   , api-driver.asan-ubsan vs                          ): dsl_ser_bytes@dsl.c EQUAL 80/80, so the
   11-15 symbol + offset facts about it carry over unchanged. RETARGET r1: none (retarget_r5's .rt identical to the port).
   Every import is placed in       or is a sibling of this group (no PROVISIONAL). *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        DRAFT r1, UNBUILT (          ; S5, a subagent of              lent to             's Both/ layer): a NEW
   statement text of the both layer (no ASan text of this name; seat b6's proposal                     section 5,
          's finding): the contract of dsl_ser_bytes, a function the both image has where the ASan image runs the
   FNV loop inline at 23 places (dsl_serialize 12, ser_gzhead 9, dsl_ser_str 1, dsl_ser_u32 1). This text holds the
   STATEMENT's pieces (the entry constant, the cells after the call, the post); the statement itself and its walk
   are in A_serbytesFW.v.
   dsl_ser_bytes(S, P, n) on the both image (       , 80 instructions, frame 16, saves ra, no callee; listing
                                                      l.89799-     ): for each of the n bytes at P it folds the byte
   into the FNV-1a hash at S, counts it at S + 8, and at the 4 MiB cap sets the truncation flag at S + 16 and
   returns. It reads the shadow of S, S + 8 and S + 16 and of every byte at P + i, the shadow base through its GOT
   cell, and saves ra at sp - 8.
   FORM: the ASan layer's leaf contract (DUA/Sp/A_u16f.dsl_u16_postA, Both/DUA/Sp/dsl_u8_specA_r2.dsl_u8_postA: sp named and
   kept, the frame window in the munch list, the stack and shadow facts kept). CONTENT: DU/Sp/H_serbytes
   (ser_loop_post: the cells over an ABSTRACT accepted prefix, so that the 4 MiB cap is never computed) and
   DUA/Sp/A_serBytesA.ser_cellsA, whose body [ser_cellsF] repeats word for word.
   THE CLOBBER LIST is the both code's own: on a returning path it writes ra (reloaded), a0 (S + 16 on the cap
   path, S otherwise: so a0 is NOT stated), a1 .. a7, t0 .. t6; gp, tp, s0 .. s11 are kept.
   Every name of another text is written by its WHOLE path; the paths are read off the texts and are to be checked
   against `Locate` at the first build. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Arr Mem Cells Step Frame MState PropExec RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
Import ListNotations.
Open Scope Z_scope.

Definition A_DSL_SER_BYTESF : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_ser_bytes.

(* what the call leaves in the context's three cells (the hash, the count, the truncation flag) over an abstract
   accepted prefix [acc] with flag [tr] before the call: every byte taken, or the cap reached after j bytes with the
   flag set. The body of DUA/Sp/A_serBytesA.ser_cellsA. *)
Definition ser_cellsF (m : word -> option byte) (S : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) : Prop :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + n <= 4194304
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S
        [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
           (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 (acc ++ bz)));
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
           (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + n));
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 tr)])
  \/ (exists j, 0 <= j < n /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + j = 4194304
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S
           [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
              (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64
                             (acc ++ firstn (Z.to_nat j) bz)));
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8
              (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc + j));
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 1)]).

(* the post of dsl_ser_bytes: the registers it writes on a returning path are x1 (ra), x5 .. x7 (t0 .. t2),
   x10 .. x17 (a0 .. a7) and x28 .. x31 (t3 .. t6); the memory it writes is the context's 20 bytes and its own
   16-byte frame; the payload, its shadow (stated for n > 0 only: with n = 0 the code reads nothing at P), the
   context's shadow and the shadow base are as before *)
Definition dsl_ser_bytes_postA (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp S P n : Z) (acc : list Z) (tr : Z) (bs : list byte) (lo : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : word -> option byte),
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S, S + 20); (sp - 16, sp)] m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ ser_cellsF m' S acc tr (map bv_unsigned bs) n
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P bs
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) (repeat (Z_to_bv 8 0) 3)
    /\ (0 < n ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P n).
