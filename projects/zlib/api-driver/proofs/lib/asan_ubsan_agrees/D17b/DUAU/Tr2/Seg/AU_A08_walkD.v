(*                      (             ): the MACHINE WALK of AU arm 8, part D: the note after deflateSetHeader and the exit
   (see AU_A08_walkA's header for the pin, the route and the register roles; part B for hblk8).
     au8_nt   +0x3294  (a0 = rc) four shadow checks (h+32, h+40, h+56, h+68: each 0, not taken), wb = (hn & 255) - 64, xlen,
                       name / comment non-null, hcrc, rewound, rc on the stack at SB-16 ; dsl_note(V, fmt, ...)
     au8_ntr  +0x3318  sp += 16 ; s4 := (rc <> 0) ; s5 := the F + 160 slot (SB+368) ; s8 := 1 ; s6 := op ; j the tail +0x35e4
   The note's format: .str.50 by the r2 AU code (target_run+0x3300 auipc / +0x3304 add a1;             dis/target_run.rel.dis)
   = AddrAU.d___str__50 ("def_header wb=%d xlen=%u name=%d comm=%d hcrc=%d rw=%d rc=%d\n", 11-15 .str.51). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Seg Require Import AU_A08_walkA AU_A08_walkB AU_A08_walkC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Definition P8_RET_NT : Z := (addr! (AddrAU.f_target_run + 0x3318)).   (** ra of jal dsl_note *)
Definition P8_FMT    : Z := AddrAU.d___str__50.                       (** "def_header wb=%d xlen=%u ... rc=%d\n" *)

(** lbu of the low byte of an le8 cell, as the footprint stepper leaves it (11-15 A8_segA.lbu_le8_0A,    ) *)
Lemma lbu_le8_0A8 : forall hn,
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (le8 (wz hn))))))) = hn mod 256.
Proof.
  intros hn. rewrite CellBridge.le8_Z_to_bv. cbn [Z_to_le_bytes skipn firstn]. rewrite Mem.zext_extract_byte. unfold zxb.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8. change (Z.of_N 64) with 64.
  rewrite (Z.mod_small (hn mod 2 ^ 8) (2 ^ 64)) by (pose proof (Z.mod_pos_bound hn (2 ^ 8) ltac:(lia)); lia).
  reflexivity.
Qed.

Section SegD.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  (** [au8_nt] +0x3294 (a0 = rc): ld a4,360(s1) ; srl a1,a4,3 ; add a1,a1,s4 ; lb a2,0(a1) ; lbu a1,504(s1) ; mv a3,s4 ;
      mv s4,a0 ; bnez a2 ; srl a0,s3,3 ; add a0,a0,a3 ; lbu a0,0(a0) ; bnez a0 ; srl a0,s9,3 ; add a0,a0,a3 ; lbu a0,0(a0) ;
      bnez a0 ; lw a3,32(s6) ; ld a0,168(s1) ; lb a2,0(a0) ; ld a0,0(s3) ; ld a5,0(s9) ; bnez a2 ; lw a6,0(s5) ;
      add a2,a1,-64 ; snez a4,a0 ; snez a5,a5 ; add sp,sp,-16 ; auipc a0 ; add a1,a0,(.str.50) ; sd s4,0(sp) ; mv a0,s10 ;
      ld a7,232(s1) ; jal dsl_note *)
  Lemma au8_nt : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB V h sho hn el nm cm hc rw : Z)
      (rcw : word) (j16 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x23 x24 x27 x28 x29 x30 x31 : word),
    16 <= SB -> SB + 536 <= 2^64 -> hblk8 SB sho h -> (h + 80 <= SB - 16 \/ SB <= h) ->
    (Z.shiftr h 3 + sho + 10 <= SB - 16 \/ SB <= Z.shiftr h 3 + sho) -> 0 <= hn < 2^64 ->
    0 <= el < 2^31 -> 0 <= nm < 2^64 -> 0 <= cm < 2^64 -> 0 <= hc < 2^31 -> 0 <= rw < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 168) [C8 (wz (Z.shiftr (h + 68) 3 + sho))] -> rw_cells psegs m (SB + 232) [C8 (wz rw)] ->
    rw_cells psegs m (SB + 360) [C8 (wz (h + 32))] -> rw_cells psegs m (SB + 504) [CB 8 (le8 (wz hn))] ->
    rw_cells psegs m (h + 32) [C4 (wz el)] -> rw_cells psegs m (h + 40) [C8 (wz nm)] ->
    rw_cells psegs m (h + 56) [C8 (wz cm)] -> rw_cells psegs m (h + 68) [C4 (wz hc)] ->
    u8ro psegs m (Z.shiftr (h + 32) 3 + sho) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (h + 40) 3 + sho) [Z_to_bv 8 0] ->
    u8ro psegs m (Z.shiftr (h + 56) 3 + sho) [Z_to_bv 8 0] -> u8ro psegs m (Z.shiftr (h + 68) 3 + sho) [Z_to_bv 8 0] ->
    rw_cells psegs m (SB - 16) [CB 8 j16] ->
    LibA.ExecF.rng RNG (SB + 168) 8 -> LibA.ExecF.rng RNG (SB + 232) 8 -> LibA.ExecF.rng RNG (SB + 360) 8 ->
    LibA.ExecF.rng RNG (SB + 504) 8 -> LibA.ExecF.rng RNG (h + 32) 40 -> LibA.ExecF.rng RNG (Z.shiftr h 3 + sho) 10 ->
    LibA.ExecF.rng RNG (SB - 16) 8 ->
    (forall m', munch [(SB - 16, SB - 8)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> rw_cells psegs m' (SB - 16) [C8 rcw] ->
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P8_RET_NT) (wz (SB - 16)) x3 x4 x5 x6 x7 x8 (wz SB) (wz V)
                                 (wz P8_FMT) (wz (hn mod 256 - 64)) (wz el) (wz (Z.b2z (0 <? nm))) (wz (Z.b2z (0 <? cm)))
                                 (wz hc) (wz rw) x18 (wz (h + 40)) rcw (wz (h + 68)) (wz h) x23 x24 (wz (h + 56)) (wz V)
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_dsl_note) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 (wz SB) rcw x11 x12 x13 x14 x15 x16 x17
                              x18 (wz (h + 40)) (wz sho) (wz (h + 68)) (wz h) x23 x24 (wz (h + 56)) (wz V) x27 x28 x29 x30 x31)
                         F (wz P8_RET_SH) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB16 SBB HB SPH SPHS HR ELR NMR CMR HCR RWR MI C168 C232 C360 C504 C32 C40 C56 C68
      SH32 SH40 SH56 SH68 C16 R168 R232 R360 R504 R32 RSH R16 K.
    unfold P8_RET_SH, P8_RET_NT, P8_FMT in *.
    destruct HB as (H0 & HB & SH0 & SHB & SEP1 & SEP2 & SEP3).
    pose proof (shr3_leA8 (h + 32) ltac:(lia)) as Q32. pose proof (shr3_rngA8 h 32 ltac:(lia) ltac:(lia)) as G32.
    pose proof (shr3_leA8 (h + 40) ltac:(lia)) as Q40. pose proof (shr3_rngA8 h 40 ltac:(lia) ltac:(lia)) as G40.
    pose proof (shr3_leA8 (h + 56) ltac:(lia)) as Q56. pose proof (shr3_rngA8 h 56 ltac:(lia) ltac:(lia)) as G56.
    pose proof (shr3_leA8 (h + 68) ltac:(lia)) as Q68. pose proof (shr3_rngA8 h 68 ltac:(lia) ltac:(lia)) as G68.
    sh1A SH32. sh1A SH40. sh1A SH56. sh1A SH68.
    pose proof (munch_refl [(SB - 16, SB - 8)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* ld a4,360(s1) ; srl a1,a4,3 ; add a1,a1,s4 ; lb a2,0(a1) ; lbu a1,504(s1) ; mv a3,s4 ; mv s4,a0 ; bnez a2 *)
    zstep. zstep. zstep. first [ zstep | au8_probe 70 ]. rewrite ?au8_sxb0. first [ zstep | au8_probe 71 ]. zstep. zstep. zstep. brF_f0 G0.
    (* srl a0,s3,3 ; add a0,a0,a3 ; lbu a0,0(a0) ; bnez a0 *)
    zstep. zstep. first [ zstep | au8_probe 72 ]. zstep. brF_f0 G1.
    (* srl a0,s9,3 ; add a0,a0,a3 ; lbu a0,0(a0) ; bnez a0 *)
    zstep. zstep. first [ zstep | au8_probe 73 ]. zstep. brF_f0 G2.
    (* lw a3,32(s6) ; ld a0,168(s1) ; lb a2,0(a0) ; ld a0,0(s3) ; ld a5,0(s9) ; bnez a2 *)
    first [ zstep | au8_probe 74 ]. zstep. first [ zstep | au8_probe 75 ]. rewrite ?au8_sxb0. zstep. zstep. zstep. brF_f0 G3.
    (* lw a6,0(s5) ; add a2,a1,-64 ; snez a4,a0 ; snez a5,a5 ; add sp,sp,-16 ; auipc ; add a1 ; sd s4,0(sp) ;
       mv a0,s10 ; ld a7,232(s1) ; jal dsl_note *)
    replace (SB - 16) with (SB + -16) in C16, MU by lia.
    first [ do 11 zstep | au8_probe 76 ].
    rewrite ?lbu_le8_0A8.
    rewrite ?(sx32_small el) by lia. rewrite ?(sx32_small hc) by lia.
    replace (hn mod 256 + -64) with (hn mod 256 - 64) by lia.
    replace (SB + -16) with (SB - 16) in * by lia.
    first [ eapply K; eassumption | au8_probe 77 ].
  Qed.

  (** [au8_ntr] +0x3318 (back from dsl_note): add sp,sp,16 ; snez s4,s4 ; ld s5,368(s1) ; li s8,1 ; mv s6,s2 ; j +0x35e4 *)
  Lemma au8_ntr : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB s5v : Z) (rcw : word)
      (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    16 <= SB -> SB + 536 <= 2^64 -> 0 <= s5v < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (SB + 368) [C8 (wz s5v)] -> LibA.ExecF.rng RNG (SB + 368) 8 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz SB) x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 (wz (Z.b2z (0 <? bv_unsigned rcw))) (wz s5v) x18 x23 (wz 1) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P8_ACCT) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 (wz (SB - 16)) x3 x4 x5 x6 x7 x8 (wz SB) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 rcw x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz P8_RET_NT) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SB16 SBB S5R MI C368 R368 K. unfold P8_RET_NT, P8_ACCT in *.
    (* add sp,sp,16 ; snez s4,s4 ; ld s5,368(s1) ; li s8,1 ; mv s6,s2 ; j +0x35e4 *)
    do 6 zstep.
    replace (SB - 16 + 16) with SB by lia.
    first [ exact K | au8_probe 78 ].
  Qed.
End SegD.
