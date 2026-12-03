(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).


Definition char_save (saved : list word) (junk : list byte) : list cell :=
  [C8 (wz 0); CB 16 junk] ++ map C8 saved.

Section Frame.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).

  Lemma enter :
    mem_inv psegsAUS m -> stk psegsAUS m lo sp -> lo + 96 <= sp -> sp <= 2^47 -> sp mod 16=0 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (sp-96) 96 ->
    (forall m' junk, munch [(sp-96,sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp-96) ->
       rw_cells psegsAUS m' (sp-96) (char_save [x23;x22;x21;x20;x19;x18;x9;x8;x1] junk) ->
       ev m' (pc 48) (mkR x1 (wz (sp-96)) x3 x4 x5 x6 x7 (wz sp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
         x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (wz AddrAUS.f_gzputc) (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI ST LO HI ALIGN RIMG RS K.
    pose proof (munch_refl [(sp-96,sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    assert (LO0:0<=lo) by (destruct ST as [? _];assumption).
    unfold char_save in *;cbn [map app] in *.
    zstep. carve_frame 96%nat ST. do 11 zstep.
    eapply K;first [eassumption|match goal with H:rw_cells _ _ _ _ |- _ => exact H end].
  Qed.
  Lemma leave junk (sra ss0 ss1 ss2 ss3 ss4 ss5 ss6 ss7:word) :
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp-96) -> lo+96<=sp -> sp<=2^47 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (sp-96) 96 ->
    rw_cells psegsAUS m (sp-96) (char_save [ss7;ss6;ss5;ss4;ss3;ss2;ss1;ss0;sra] junk) ->
    (stk psegsAUS m lo sp -> ev m (ret_pc sra) (mkR sra (wz sp) x3 x4 x5 x6 x7 ss0 ss1 x10 x11 x12 x13 x14 x15 x16 x17
      ss2 ss3 ss4 ss5 ss6 ss7 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 0x378) (mkR x1 x2 x3 x4 x5 x6 x7 (wz sp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI ST LO HI RIMG RS FR K. unfold char_save in FR;cbn [map app] in FR.
    assert (LO0:0<=lo) by (destruct ST as [? _];assumption).
    replace (sp-96) with (sp + -96) in * by lia.
    do 11 zstep. release_frame FR ST sp. zstep. exact (K ST).
  Qed.
  Local Notation aligned := (wz (Z.land (sp-96) (2^64-32))).
  Lemma request_frame :
    96<=sp<2^47 -> mem_inv psegsAUS m -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    rw_cells psegsAUS m AddrAUS.a_gzputc_1 [C8 (wz AddrAUS.d___asan_option_detect_stack_use_after_return)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_option_detect_stack_use_after_return [C4 (wz 1)] ->
    rw_cells psegsAUS m AddrAUS.a_gzputc_2 [C8 (wz AddrAUS.d___asan_shadow_memory_dynamic_address)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (wz SHB)] ->
    ev m (wz AddrAUS.f___asan_stack_malloc_0) (mkR (pc 100) aligned x3 x4 x5 x6 x7 (wz sp) aligned (wz 64) (wz
      AddrAUS.d___asan_shadow_memory_dynamic_address) (wz 1) x13 x14 x15 x16 x17 x18 x11 x10 x21 x22 (wz SHB) x24 x25
      x26 x27 x28 x29 x30 x31) ->
    ev m (pc 48) (mkR x1 (wz (sp-96)) x3 x4 x5 x6 x7 (wz sp) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros B MI RI UAR UARM SHV SHVM K.
    do 11 zstep. replace (bv_eqb (sx32 (wz 1)) (wz 0)) with false by reflexivity. do 2 zstep. exact K.
  Qed.

  Lemma granted (fb:Z): 0 < fb < 2^47 -> rng R AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    ev m (pc 156) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fb) x11 x12 x13 x14 x15 x16 x17 (wz fb) x19 x20 (wz fb) x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31) -> ev m (pc 100) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz fb) x11 x12 x13 x14 x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros FB RI K. do 3 zstep. brF_t B. exact K.
  Qed.

  Lemma exhausted (top:Z) (old:word): 4096<=top<2^47 -> top mod 32=0 -> mem_inv psegsAUS m ->
    rw_cells psegsAUS m (top-4096) [C8 old] -> rng R (top-4096) 8 ->
    rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (forall m', munch [(top-4096,top-4096+8)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
      rw_cells psegsAUS m' (top-4096) [C8 (wz 0)] -> ev m' (pc 156) (mkR x1 (wz (top-64)) x3 x4 x5 x6 x7 x8 x9 (wz 4096)
        x11 x12 x13 x14 x15 x16 x17 (wz 0) x19 x20 (wz (top-64)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (pc 100) (mkR x1 (wz top) x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros SP AL MI WR RF RI K.
    pose proof (munch_refl [(top-4096,top-4096+8)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    do 3 zstep. if_false. do 4 zstep.
    assert (DOWN: Z.land (top + -64) 18446744073709551584=top-64).
    { rewrite ShadowKitA.land_m32 by lia. Z.div_mod_to_equations;lia. }
    assert (A8 : (top-4096) mod 8=0) by (Z.div_mod_to_equations;lia).
    rewrite DOWN. do 3 zstep. match goal with |- context[if ?b then _ else _] =>
      assert (B : b=false) by (unfold bv_lts;rewrite !PropExec.bv_signed_small by (rewrite unsigned_lit by
        lia;lia);rewrite !unsigned_lit by lia;apply Z.ltb_ge;lia);
      rewrite B end. zstep. eapply K;eassumption.
  Qed.
End Frame.
Section Entry.
  Context {rc : runConstT}.
  Variables (R : footprint) (Q : machine_state -> Prop) (sp lo : Z)
    (m : mem) (F : bvmap 5 word) (fc : bv 32).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word.
  Local Notation ev M pc regs := (evtF psegsAUS R Q (MS regs F pc fc None M (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc + ofs))).


  Lemma entry :
    mem_inv psegsAUS m -> stk psegsAUS m lo sp -> lo+96<=sp -> sp<2^47 -> sp mod 16=0 ->
    AddrAUS.img_hi+96<=sp -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) -> rng R (sp-96) 96 ->
    rw_cells psegsAUS m AddrAUS.a_gzputc_1 [C8 (wz AddrAUS.d___asan_option_detect_stack_use_after_return)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_option_detect_stack_use_after_return [C4 (wz 1)] ->
    rw_cells psegsAUS m AddrAUS.a_gzputc_2 [C8 (wz AddrAUS.d___asan_shadow_memory_dynamic_address)] ->
    rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (wz SHB)] ->
    (forall m' junk, munch [(sp-96,sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp-96) ->
       rw_cells psegsAUS m' (sp-96) (char_save [x23;x22;x21;x20;x19;x18;x9;x8;x1] junk) ->
       ev m' (wz AddrAUS.f___asan_stack_malloc_0) (mkR (pc 100) (wz (Z.land (sp-96) (2^64-32))) x3 x4 x5 x6 x7 (wz sp)
         (wz (Z.land (sp-96) (2^64-32))) (wz 64) (wz AddrAUS.d___asan_shadow_memory_dynamic_address) (wz 1) x13 x14 x15
         x16 x17 x18 x11 x10 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev m (wz AddrAUS.f_gzputc) (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
      x23 x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros MI ST LOW HI AL TOP IMAGE STACK GOT MODE SHG SH K.
    eapply enter;try solve [eassumption|lia].
    intros mx j MU WM MIX STX FR.
    eapply request_frame;try solve [eassumption|lia|eapply K;eassumption].
    all: eapply rw_cells_transport;[eassumption|exact MU|exact WM|];
      cbn [disjoint_from fst snd cells_size csize] in *;lia.
  Qed.
End Entry.
