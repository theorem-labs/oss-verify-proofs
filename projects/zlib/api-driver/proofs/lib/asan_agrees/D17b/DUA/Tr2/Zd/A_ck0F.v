(* reloc14 bb7e61569d3f1ea394f7d8c0814e213c *)
(*              (ASan deflate,                      item 5): A_drkStmt's null checksum contracts on the set-16 dsl ASan
   image in the footprint form. adler32 ([a1115]) and crc32 ([a1115]) zero-extend len and tail-call adler32_z / crc32_z;
   with buf = Z_NULL those save s0 - s11 and ra in their frame (160 / 144 bytes), return 1 / 0 and restore them.
   adler32_z reads the shadow base on the way (rt_cellsA's .got slot and variable). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_drkStmt A_dkitF.   (* rt_cellsA_hi *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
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
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold HIGHMEM_LO in SPL.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (munch_refl [(sp - 160, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* adler32: slli ; srli ; j adler32_z *)
  zstep. zstep. zstep.
  (* adler32_z: addi sp,-160 ; the 13 saves *)
  zstep. carve_frame 160%nat ST. do 7 zstep. do 6 zstep.
  (* auipc ; ld GOT ; ld a6 = SHB ; srliw ; slli ; li a0,1 ; srli ; bne a2,a0 (taken: len = 0) *)
  do 8 zstep. brF_t K0. clear K0.
  (* beqz a1 (taken: buf = Z_NULL) *)
  zstep. brF_t K1. clear K1.
  (* the 13 restores ; addi sp,160 *)
  do 14 zstep. release_frame FR ST sp.
  (* ret *)
  zstep.
  pose proof (rt_cellsA_hi _ _ m _ RT MU WM ltac:(lia)) as RT1.
  try (match goal with |- context [Z_to_bv 64 (?a + 160)] => replace (a + 160) with sp by lia end).
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST].
Qed.

End Walk.
