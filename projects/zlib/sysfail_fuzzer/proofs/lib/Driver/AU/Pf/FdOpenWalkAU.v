(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Tac Image ZBridge Walk Arr Bytes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdCloseWalkAU.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation E := RERRNO_A.
Local Notation ES := (addr! (shadow_of RERRNO_A)).
Definition ret_open := 0x8ce6c.
Definition ret_good := 0x8ce98.
Definition ret_bad := 0x8f284.
Definition ret_hput := 0x8fedc.
Definition entry := 0x8cdd0.
Definition ret_byte1 := 0x8cdd8.
Definition ret_byte2 := 0x8cde8.
Definition fmt := 0x23340.
Local Ltac taken := lazymatch goal with |- evtF ?sg ?r ?q (MS ?regs ?fr (if ?c then ?pc else ?pf) ?fc ?rv ?m ?ro) => first [replace c with true by (vm_compute;reflexivity);change (evtF sg r q (MS regs fr pc fc rv m ro))|replace c with false by (vm_compute;reflexivity);change (evtF sg r q (MS regs fr pf fc rv m ro))] end.

Lemma first_byte (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAUS RNG Q (MS (mkR (wz (ret_byte1)) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_u8)) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (entry)) fc None m (seg_rom psegsAUS)).
Proof. intro K. zrun_toA K. Qed.

Lemma second_byte (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAUS RNG Q (MS (mkR (wz (ret_byte2)) x2 x3 x4 x5 x6 x7 x8 x9 x27 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x10 x23 x24 x27 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_u8)) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_byte1)) fc None m (seg_rom psegsAUS)).
Proof. intro K. zrun_toA K. Qed.

Lemma open_args (RNG:footprint) (Q:machine_state->Prop) (b1 b2:Z) (old:word) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31:word) :
 0<=b1<256 -> 0<=b2<256 -> rng RNG E 4 -> rng RNG ES 1 -> shz0 psegsAUS m E 4 ->
 rw_cells psegsAUS m E [C4 old] -> mem_inv psegsAUS m ->
 (forall mz (y11 y12 y13:word), rw_cells psegsAUS mz E [C4 (wz 0)] -> munch [(E,E+4)] m mz -> wmono psegsAUS m mz -> mem_inv psegsAUS mz -> evtF psegsAUS RNG Q (MS (mkR (wz (ret_open)) x2 x3 (wz (RATP_A)) x5 x6 x7 x8 x9 (wz (SysArmsS.fd_open_flags (b1 mod 3) (Z.land b2 63))) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 (wz (E)) (wz (b1)) (wz (Z.land b2 63)) (wz (b1 mod 3)) x25 (wz (ES)) x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_tramp_sysm_open)) fc None mz (seg_rom psegsAUS))) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 (wz (RATP_A)) x5 x6 x7 x8 x9 (wz (b2)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (b1)) x23 x24 x25 (wz (SHB)) x27 x28 x29 x30 x31) FR (wz (ret_byte2)) fc None m (seg_rom psegsAUS)).
Proof. intros B1 B2 RE RS SH CE MI K. pose proof (FdCloseWalkAU.errno_shadow m SH) as RD. clear SH.
 pose proof (munch_refl [(E,E+4)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM. unfold ret_byte2,RERRNO_A,RATP_A,SHB in *.
 do 6 zstep. try taken. do 3 zstep. try taken. do 4 zstep. try taken. do 20 zstep.
 SU_A33_walk.byte_mod33 b1 3 B1. SU_A33_walk.flag_bits33 (b1 mod 3) b2 B2. rewrite SU_A33_walk.fd_open_flags_lor33. eapply K;eassumption. Qed.

Lemma success (RNG:footprint) (Q:machine_state->Prop) (fd:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=fd<128 ->
 evtF psegsAUS RNG Q (MS (mkR (wz (ret_good)) x2 x3 x4 x5 x6 x7 x8 x9 x25 (wz (fmt)) x24 x23 (wz (fd)) (wz (0)) x16 x17 x18 x19 x20 x21 (wz (fd)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_note)) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (fd)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_open)) fc None m (seg_rom psegsAUS)).
Proof. intros FD K. unfold ret_open. do 2 zstep. first [brF_t B|brF_f B|if_true|if_false]. zrun_toA K. Qed.

Lemma failure (RNG:footprint) (Q:machine_state->Prop) (en:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31:word) :
 0<=en<256 -> rng RNG E 4 -> rng RNG ES 1 -> shz0 psegsAUS m E 4 -> rw_cells psegsAUS m E [C4 (wz en)] ->
 evtF psegsAUS RNG Q (MS (mkR (wz (ret_bad)) x2 x3 x4 x5 x6 x7 x8 x9 x25 (wz (fmt)) x24 x23 (wz (-1)) (wz (en)) x16 x17 x18 x19 x20 (wz (E)) (wz (-1)) x23 x24 x25 (wz (ES)) x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_note)) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (E)) x22 x23 x24 x25 (wz (ES)) x27 x28 x29 x30 x31) FR (wz (ret_open)) fc None m (seg_rom psegsAUS)).
Proof. intros ER RE RS SH CE K. pose proof (FdCloseWalkAU.errno_shadow m SH) as RD. unfold RERRNO_A in *. do 2 zstep. try taken. zstep. do 2 zstep. try taken. zstep. rewrite sx32_small by lia. zrun_toA K. Qed.

Lemma insert_args (RNG:footprint) (Q:machine_state->Prop) (fd:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=fd<128 ->
 evtF psegsAUS RNG Q (MS (mkR (wz (ret_hput)) x2 x3 x4 x5 x6 x7 x8 x9 x25 (wz (6)) (wz (fd+1)) (wz (fd)) x14 x15 x16 x17 x18 x19 x20 x21 (wz (fd)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAUS.f_dsl_hput)) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (fd)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_good)) fc None m (seg_rom psegsAUS)).
Proof. intros FD K. zstep. rewrite (SU_A33_walk.bv_swrap_small32 (fd+1)) by lia. zstep. assert (LT:bv_lts (wz (fd+1)) (wz fd)=false) by (unfold bv_lts; rewrite !SU_A33_walk.signed_lit33 by lia; apply Z.ltb_ge;lia). rewrite LT. cbn [negb]. zrun_toA K. Qed.

Lemma return_ok (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (0)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (SAU_DEPI)) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_hput)) fc None m (seg_rom psegsAUS)).
Proof. intro K. zrun_toA K. Qed.

Lemma return_error (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (SAU_DEPI)) fc None m (seg_rom psegsAUS)) ->
 evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_bad)) fc None m (seg_rom psegsAUS)).
Proof. intro K. zrun_toA K. Qed.
