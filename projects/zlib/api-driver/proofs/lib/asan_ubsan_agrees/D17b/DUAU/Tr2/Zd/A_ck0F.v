(*                      (                  helper line;                          ): D17b/DUAU/Tr2/Zd/A_ck0F.v, the AU port by the 11-15 Both route: the Both text D17b/Both/DUA/Zd/A_ck0F.v (             , unreplayed, five-pattern guard OK) by the shared bundle                                       +                , then                +                 (byte-identical, 0 REVIEW),            read by hand; built over                     Names and statements kept. Hand changes: none. Speed edits (proof only): the frame stores as two sentences; each marked inline by a `               ` comment. *)
(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 bb7e61569d3f1ea394f7d8c0814e213c *)
(*                    (      's cut): the BOTH re-walk of DUA/Zd/A_ck0F.v (template md5         ) against b5's
   Both/DUA/Zd/A_drkStmt (adler0_runA's frame 176, crc0_runA's 144). crc32 / adler32 and crc32_z's Z_NULL path are as in
   the ASan image; adler32_z saves into a 176-byte frame and runs one more instruction (mv t1,a2) before its len test.
   The comment below is the ASan template's and describes the ASan image. *)
(*              (ASan deflate,                      item 5): A_drkStmt's null checksum contracts on the set-16 dsl ASan
   image in the footprint form. adler32 (<11-15 addr>) and crc32 (<11-15 addr>) zero-extend len and tail-call adler32_z / crc32_z;
   with buf = Z_NULL those save s0 - s11 and ra in their frame (160 / 144 bytes), return 1 / 0 and restore them.
   adler32_z reads the shadow base on the way (rt_cellsA's .got slot and variable). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.   (* rt_cellsA_hi *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section Walk.
Context {rc : runConstT}.

Lemma crc0_runA_ok : crc0_runA.
Proof.
  unfold crc0_runA.
  intros RNG F fc sp lo Q m x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LO SP16 SPH SPL ST MI RT RIMG RSTK K.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 144, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* crc32: slli ; srli ; j crc32_z *)
  zstep. zstep. zstep.
  (* crc32_z: addi sp,-144 ; the 13 saves ; beqz a1 (taken: buf = Z_NULL) *)
  zstep. carve_frame 144%nat ST. do 7 zstep. do 6 zstep.
  zstep. brF_t K0. clear K0.
  (* li a0,0 ; j ; the 13 restores ; addi sp,144 *)
  do 16 zstep. release_frame FR ST sp.
  (* ret *)
  zstep.
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  try (match goal with |- context [Z_to_bv 64 (?a + 144)] => replace (a + 144) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST].
Qed.

Lemma adler0_runA_ok : adler0_runA.
Proof.
  unfold adler0_runA.
  intros RNG F fc sp lo Q m x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    x28 x29 x30 x31 LO SP16 SPH SPL ST MI RT RIMG RSTK K.
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 176, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* adler32: slli ; srli ; j adler32_z *)
  zstep. zstep. zstep.
  (* adler32_z: addi sp,-176 ; the 13 saves (both image: frame 176) *)
  zstep. carve_frame 176%nat ST. do 7 zstep. do 6 zstep.
  (* both image: mv t1,a2 ; auipc ; ld GOT ; ld t0 = SHB ; srlw ; sll ; li a0,1 ; srl ; bne t1,a0 (taken: len = 0) *)
  do 9 zstep. brF_t K0. clear K0.
  (* beqz a1 (taken: buf = Z_NULL) *)
  zstep. brF_t K1. clear K1.
  (* the 13 restores ; addi sp,176 *)
  do 14 zstep. release_frame FR ST sp.
  (* ret *)
  zstep.
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  try (match goal with |- context [Z_to_bv 64 (?a + 176)] => replace (a + 176) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST].
Qed.

End Walk.
