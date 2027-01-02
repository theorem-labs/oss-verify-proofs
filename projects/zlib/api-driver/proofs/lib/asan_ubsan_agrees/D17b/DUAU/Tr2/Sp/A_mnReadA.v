(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET r1 (         ,               M2,           ;            retarget_r5 +            , REVIEW lines decided in                    ): retarget_r5 changed nothing (no image literal, or only names). *)
(*        (J2-W, main() on ASan, r0,           ): read(fd, read_stage + .., count) through the interceptor, the
   twin of                              for a buffer in cli.c's static read_stage (AddrAU.d_read_stage, 64 KiB) rather
   than above the image: AsanW/I_read.read_i_spec allows both (its right disjunct is the stage); the proof is
   AsanRead6a's with that disjunct. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require I_read.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeIO6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemset6a.

Section CANSEC1. Context {rc : runConstT}.

(** read_run6a with the buffer in read_stage, below errno *)
Theorem read_stage_run6a : forall (RNG : ExecF.footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (fd B count : Z) (junk : list byte) (errv : word),
  rt_cellsA m -> rt_io_slots m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv s6a_segs m ->
  HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
  stk_shz0 s6a_segs m (bv_unsigned sp) AM_STK -> MemRel.mapped m (bv_unsigned sp - AM_STK) AM_STK ->
  a0 = Z_to_bv 64 fd -> a1 = Z_to_bv 64 B -> a2 = Z_to_bv 64 count ->
  3 <= fd < 2 ^ 32 -> 1 <= count <= 16777216 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m B [Cells.CB (Z.to_nat count) junk] ->
  AddrAU.d_read_stage <= B -> B + count <= AddrAU.d_read_stage + AddrAU.dz_read_stage -> B + count <= bv_unsigned tp - 164 ->
  shz s6a_segs m B count -> asan_win m B count ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells s6a_segs m (bv_unsigned tp - 164) [Cells.C4 errv] ->
  AddrAU.d__ZN11__sanitizerL26internal_alloc_placeholderE <= bv_unsigned tp - 164 -> bv_unsigned tp - 160 <= AddrAU.img_hi ->
  ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
  ExecF.rng RNG (bv_unsigned tp - 164) 4 -> ExecF.rng RNG B count ->
  ExecF.rng RNG (AsanEmbed.shad (64 * (B / 64)))
                (AsanEmbed.shad (64 * ((B + count + 63) / 64)) - AsanEmbed.shad (64 * (B / 64))) ->
  implA asegs RNG (enode (NRead fd B count) (dec_read B count))
    (ITreeAU2.epostF (read6a_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc B (Z.to_nat count) junk errv
                        (bv_unsigned sp - AM_STK) m))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 A6A_READ_TR) fc None m (seg_rom asegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd B count junk errv
    RTC SLOTS MI SPLO SPHI SZ0 MAPS A0 A1 A2 FD CNT BUF BLO BHI BER SHZ WIN ERR E1 E2 RI RSTK RERR RB RSH.
  destruct RTC as ((_ & SB2) & _ & _ & _ & (LG1 & LG2)).
  destruct SLOTS as (RREAD & INI).
  destruct WIN as (AMR & NSZ & WIN).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO. unfold amem_rng, SHB, HIGHMEM_LO in AMR.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (STK : Frame.stk asegs m (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia.
    apply MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
  destruct (MS6.am_win m B count ltac:(lia) ltac:(lia) ltac:(lia) WIN) as (R2W & WR2).
  change s6a_segs with asegs in *.
  (* the trampoline's j, then the walk *)
  eapply ITreeAU2.implF_evtF with
    (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             F (Z_to_bv 64 AddrAU.f___interceptor_read) fc None m (seg_rom asegs)).
  { zstep. apply evtF_done. reflexivity. }
  intros ms' ->.
  eapply ITreeAU2.implF_epost_mono.
  - subst a0 a1 a2.
    pose proof (I_read.read_i_spec RNG ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 fd) (Z_to_bv 64 B) (Z_to_bv 64 count)
                  a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m (bv_unsigned sp - 4096) fd count junk errv
                  (64 * (B / 64)) (64 * ((B + count + 63) / 64))) as K.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit B) in K by lia.
    eapply K;
      first [ exact MI | exact STK | exact LG1 | exact SB2 | exact INI | exact LG2 | exact RREAD | exact BUF | exact ERR
            | reflexivity | exact R2W | exact WR2 | exact RI | exact RERR | exact RB | exact RSH
            | (right; try unfold errno_addr; lia)
            | apply MS6.am_app_blk; [lia | unfold amem_rng, SHB, HIGHMEM_LO; lia]
            | apply MS6.am_unpoisoned_of_shz; [lia | lia | lia | exact SHZ]
            | replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK
            | unfold KHIGH; lia | lia ].
  - intros ans RNG' ms2 POST. split; [exact POST|].
    unfold I_read.read_i_post in POST.
    destruct POST as (_ & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & _).
    cbn [ms_mem MS]. unfold AM_STK.
    unfold stk_shz0, shz0 in SZ0 |- *.
    eapply Arr.u8ro_transport; [exact SZ0 | exact MUB |].
    rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    cbn [Frame.disjoint_from]. rewrite ?Z2Nat.id by lia.
    split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|]. split; [|exact I].
    Z.div_mod_to_equations; lia.
Qed.
End CANSEC1.
