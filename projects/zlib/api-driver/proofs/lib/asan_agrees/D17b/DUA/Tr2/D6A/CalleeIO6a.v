(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 f9a9f8f9ed8840997349c9c230b2d399 *)
(* RETARGET (                              ,             ; retarget_r5       AddrA ->       AddrA, qualifier AddrA): the
   11-15 image literals written as AddrA names, each checked against the 11-15 AddrA (      l.38-39, l.2021):         =
   img_lo,          = img_hi,         = d__ZN11__sanitizerL26internal_alloc_placeholderE (the form of the published r2
   I_read f62ffc9b, SEPE). l.62 B above the image, l.66 errno's TLS slot inside [placeholder, img_hi), l.67 the image range
   in           's approved form rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo). Names only *)
(* mmap-port (A-RT part 4, ASan line,           ;          's              , option (a)): the call contracts of the
   program's read / fwrite through the ASan interceptors, over the set-16 dsl ASan image, in the u2 tree's evt form
   (LibA.SysStepF.implA over the kit's machine state, the kernel's answer a parameter of the post), so the spine's
   syscall walks carry over from U. The premises are Callee6a r3's runtime premises (rt_cellsA, mem_inv, the stack in
   HighMem below 2^47 with its shadow zero and its window mapped), this file's slots predicate, and for each checked
   range shz plus asan_win. The program calls __interceptor_trampoline_<f>, one `j` into ___interceptor_<f>.
   r2 (          ,          's footprint rule): the footprint holds the shadow of the buffer's 64-byte-aligned window,
   not the whole shadow band. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require I_read.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Cells Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Abbreviation A6A_READ_TR := AddrA.f___interceptor_trampoline_read%Z.

(* REAL(read) holds musl's read; asan_inited and replace_intrin_cached are 1 (TryAsanInitFromRtl's cells) *)
Definition rt_io_slots (m : word -> option byte) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs m AddrA.d__ZN14__interception9real_readE
    [Cells.C8 (Z_to_bv 64 AddrA.f_read)]
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs m AddrA.d__ZN6__asanL11asan_initedE
       [Cells.C1 (Z_to_bv 8 1); Cells.C1 (Z_to_bv 8 1)].

Section CANSEC1. Context {rc : runConstT}.

(* the u2 tree's post (memory changes only in the stack window, the buffer and errno; the answer's bytes, or errno)
   and the stack window's shadow still zero *)
Definition read6a_post (RNG : ExecF.footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z)
    (m : word -> option byte) (a : read_ans) (RNG' : ExecF.footprint) : machine_state -> Prop :=
  fun ms' => I_read.read_i_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B n junk errv lo m a RNG' ms'
             /\ stk_shz0 s6a_segs (ms_mem ms') (bv_unsigned sp) AM_STK.

(** read(fd, B, count) through the interceptor: the read check of [B, B + count), then REAL(read) = musl's read, one
   kernel read node; on data the buffer holds the answer's bytes, on error errno *)
Definition read_run6a : Prop :=
  forall (RNG : ExecF.footprint) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (fd B count : Z) (junk : list byte) (errv : word),
    rt_cellsA m -> rt_io_slots m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs m ->
    HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
    stk_shz0 s6a_segs m (bv_unsigned sp) AM_STK -> MemRel.mapped m (bv_unsigned sp - AM_STK) AM_STK ->
    a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 B -> a2 = Z_to_bv 64 count ->
    3 <= fd < 2 ^ 32 -> 1 <= count <= 16777216 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs m B [Cells.CB (Z.to_nat count) junk] ->
    AddrA.img_hi <= B -> B + count <= bv_unsigned sp - AM_STK ->
    shz s6a_segs m B count -> asan_win m B count ->
    (* errno, in the image's TLS block *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Step.rw_cells s6a_segs m (bv_unsigned tp - 164) [Cells.C4 errv] ->
    AddrA.d__ZN11__sanitizerL26internal_alloc_placeholderE <= bv_unsigned tp - 164 -> bv_unsigned tp - 160 <= AddrA.img_hi ->
    ExecF.rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
    ExecF.rng RNG (bv_unsigned tp - 164) 4 -> ExecF.rng RNG B count ->
    (* the shadow of the 64-byte-aligned window around the buffer: the region check loads aligned shadow words *)
    ExecF.rng RNG (AsanEmbed.shad (64 * (B / 64)))
                  (AsanEmbed.shad (64 * ((B + count + 63) / 64)) - AsanEmbed.shad (64 * (B / 64))) ->
    implA asegs RNG (enode (NRead fd B count) (dec_read B count))
      (ITreeAU2.epostF (read6a_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B (Z.to_nat count) junk errv
                          (bv_unsigned sp - AM_STK) m))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A6A_READ_TR) fc None m (seg_rom asegs)).

End CANSEC1.
