(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (                    ,                    ,            's APPROVAL       ; retarget          ,          
   a6ae4f0b): PATHS ONLY (A_DSL_FILLF := AddrAU.f_dsl_fill by name; port_r4's NAME rule put dsl_u8_postA on
   Sites.dsl_u8_specA_r2). retarget_r5: no literal; namecheck / decscan / codebound clean; addr-audit v3 OK. dsl_fill is
   BYTE-EQUAL to 11-15 on the AU pin (BYTECMP asan-ubsan dsl_fill 49/49). Nothing else differs. *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 3 line(s) changed; nothing else differs *)
(*        DRAFT (          ;             's seat s3, lent to the Both/ layer; walker-3): a NEW statement text of the
   both layer (no ASan text of this name): the contract of dsl_fill, a function the both image has where the ASan
   image runs the fill loop inline (DUA/Sp/A27_fillA.a27A_floop in arm 27, DUA/Sp/A_stgFA.tr_fillA in stage_bytes).
   This text holds the STATEMENT's pieces (the entry constant, the write set, the post); the statement itself and
   its walk are in A_fillFW.v.
   dsl_fill on the both image (       , 49 instructions, frame 16, saves ra, no callee; listing
                                             l.92697-     ): dsl_fill(V, q, n) writes n bytes at q, each
   (xorshift(rng) * 0x4f6cdd1d) >> 24, and leaves the last rng word in V's rng field (V + 168). With n = 0 it returns
   at once. Two UBSan checks: V 8-aligned (+ 0x10), q + i does not wrap (+ 0x68).
   Form: the laid Both/DUA/Sp/dsl_u8_specA_r2.dsl_u8_postA (the ASan leaf contract's form). Content: DU/Sp/H_fill
   (fb_list, fb_last: the UBSan twin's model of the bytes and of the last rng word).
   The clobber list is the both code's own: on a returning path it writes a0 .. a7 (x10 .. x17), t0 .. t2 (x5 .. x7),
   t3 (x28, only on a partial last granule) and ra (x1, read back from its slot). a0 is NOT kept: with n > 0 the
   code leaves a0 = V + 168 (+ 0x20 `add a0,a0,168`); the UBSan twin's post has a0 = V.
   Every name of another text is written by its WHOLE path. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Arr Mem Frame MState PropExec RunConst Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_fill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require dsl_u8_specA_r2.
Import ListNotations.
Open Scope Z_scope.

Definition A_DSL_FILLF : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_fill.

(* what dsl_fill writes: V's rng field, the nb bytes at qA, its own 16-byte frame *)
Definition fillWA (sp vA qA nb : Z) : list (Z * Z) := [(vA + 168, vA + 176); (qA, qA + nb); (sp - 16, sp)].

(* the post of dsl_fill: the registers it writes on a returning path are x1 (ra), x5 .. x7 (t0 .. t2), x10 .. x17
   (a0 .. a7) and x28 (t3); the memory it writes is fillWA *)
Definition dsl_fill_postA (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp vA : Z)
    (v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (qA nb lo : Z)
    (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 : word) (m' : word -> option byte),
    ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9
               x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None m'
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch (fillWA sp vA qA nb) m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_rng v
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_last (Z.to_nat nb)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_rng v)))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' qA
         [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat nb)
            (map (Z_to_bv 8)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_fill.fb_list (Z.to_nat nb)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_rng v)))]
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' vA
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE
    /\ (0 < nb ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' qA nb).
