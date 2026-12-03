(*                       module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf.AU_A10_walkS5c = my walk text au/AU10_s5c.v (md5                                 ) with only its AU10Base import re-pointed to Pf.AU_A10_base. *)
(*                      (             ): AU arm 10 piece au10_s5c (+0x1e4c .. jal dsl_note), r2 ASAN+UBSAN pin         ;
   symbol + offset only. wb = (u8) hn - 64 ; a7 := avail_in (lwu) ; s4 := produced = cap - avail_out (subw ; sll 32 ; srl 32) ;
   dsl_note(V, "def_push wb=%d flush=%d in=%lu cap=%lu rc=%d left=%lu\n", wb, flush, n_in, cap, rc, avail_in). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_A10_base.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  Lemma au10_s5c : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (V pv hn nin cap ao ai fl : Z) (rcw : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x15 x16 x17 x20 x21 x23 x27 x28 x29 x30 x31 : word),
    0 < pv -> pv + 112 <= 2^64 -> 0 <= hn < 2^64 -> 0 <= ao <= cap -> cap < 2^31 -> 0 <= ai < 2^32 -> 0 <= fl < 7 ->
    0 <= nin < 2^64 -> mem_inv psegs m ->
    rw_cells psegs m (pv + 8) [C4 (wz ai)] -> LibA.ExecF.rng RNG (pv + 8) 4 ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz P10_FMT_PUSH) (wz (hn mod 256 - 64))
                              (wz fl) (wz nin) (wz cap) rcw (wz ai)
                              (wz pv) (wz cap) (wz (cap - ao)) x21 (wz nin) x23 rcw (wz fl) (wz V) x27 x28 x29 x30 x31)
                         F (wz AddrAU.f_dsl_note) fc None m (seg_rom psegs)) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz ao) x12 x13 (wz (hn mod 256)) x15 x16 x17
                              (wz pv) (wz cap) x20 x21 (wz nin) x23 rcw (wz fl) (wz V) x27 x28 x29 x30 x31)
                         F (wz P10_J5) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros P0 PB HR AOR CPR AIR FLR NR MI C8' R8 K.
    unfold P10_J5, P10_RET_NOTE, P10_FMT_PUSH in *.
    (* add a2,a4,-64 ; lwu a7,8(s2) ; subw a0,s3,a1 ; sll a0,a0,32 ; srl s4,a0,32 ; auipc a0 ; add a1,a0,-1148 ;
       mv a0,s10 ; mv a3,s9 ; mv a4,s6 ; mv a5,s3 ; mv a6,s8 ; jal dsl_note *)
    zstep. first [ zstep | au10_probe 80 ]. do 11 zstep.
    rewrite (au10_zx32 ai) by lia. rewrite (au10_prod cap ao) by lia.
    replace (hn mod 256 + -64) with (hn mod 256 - 64) by lia.
    first [ exact K | au10_probe 81 ].
  Qed.
End Seg.
