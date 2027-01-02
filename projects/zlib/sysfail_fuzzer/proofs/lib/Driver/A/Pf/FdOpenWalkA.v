(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Step Tac Image ZBridge Walk Arr Bytes AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA RTlsA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import AZrunA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A34_errno.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation E := RERRNO_A.
Local Notation ES := (addr! (shadow_of RERRNO_A)).
Definition ret_open := 0x8f7e8.
Definition ret_good := 0x8f810.
Definition ret_bad := 0x9026c.
Definition ret_hput := 0x918d8.
Definition ret_byte2 := 0x8f79c.
Definition fmt := 0x23300.
Local Ltac taken := lazymatch goal with |- evtF ?sg ?r ?q (MS ?regs ?fr (if ?c then ?pc else ?pf) ?fc ?rv ?m ?ro) => first [replace c with true by (vm_compute;reflexivity);change (evtF sg r q (MS regs fr pc fc rv m ro))|replace c with false by (vm_compute;reflexivity);change (evtF sg r q (MS regs fr pf fc rv m ro))] end.

Lemma open_args (RNG:footprint) (Q:machine_state->Prop) (b1 b2:Z) (old:word) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31:word) :
 0<=b1<256 -> 0<=b2<256 -> rng RNG E 4 -> rng RNG ES 1 -> shz0 psegsAS m E 4 ->
 rw_cells psegsAS m E [C4 old] -> mem_inv psegsAS m ->
 (forall mz (y11 y12 y13:word), rw_cells psegsAS mz E [C4 (wz 0)] -> munch [(E,E+4)] m mz -> wmono psegsAS m mz -> mem_inv psegsAS mz -> evtF psegsAS RNG Q (MS (mkR (wz (ret_open)) x2 x3 (wz (RATP_A)) x5 x6 x7 x8 x9 (wz (SysArmsS.fd_open_flags (b1 mod 3) (Z.land b2 63))) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 (wz (b1 mod 3)) (wz (E)) (wz (Z.land b2 63)) (wz (b2)) x25 x26 (wz (ES)) x28 x29 x30 x31) FR (wz (AddrAS.f_tramp_sysm_open)) fc None mz (seg_rom psegsAS))) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 (wz (RATP_A)) x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (b1 mod 3)) x22 x23 (wz (b2)) x25 x26 (wz (SHB)) x28 x29 x30 x31) FR (wz (ret_byte2)) fc None m (seg_rom psegsAS)).
Proof. intros B1 B2 RE RS SH CE MI K. pose proof (SA_A34_errno.sa34_errno_shadow_read m SH) as RD. clear SH.
 pose proof (munch_refl [(E,E+4)] m) as MU. pose proof (wmono_refl psegsAS m) as WM. unfold ret_byte2,RERRNO_A,RATP_A,SHB in *.
 zrun_brA. taken. do 12 zstep.
 rewrite Z.lor_assoc. SU_A33_walk.flag_bits33 (b1 mod 3) b2 B2. rewrite SU_A33_walk.fd_open_flags_lor33. eapply K;eassumption. Qed.

Lemma success (RNG:footprint) (Q:machine_state->Prop) (fd:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=fd<128 ->
 evtF psegsAS RNG Q (MS (mkR (wz (ret_good)) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz (fmt)) x21 x23 (wz (fd)) (wz (0)) x16 x17 x18 x19 x20 x21 x22 x23 (wz (fd)) x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAS.f_dsl_note)) fc None m (seg_rom psegsAS)) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (fd)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_open)) fc None m (seg_rom psegsAS)).
Proof. intros FD K. unfold ret_open. do 2 zstep. first [brF_t B|brF_f B|if_true|if_false]. zrun_toA K. Qed.

Lemma failure (RNG:footprint) (Q:machine_state->Prop) (en:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 0<=en<256 -> rng RNG E 4 -> rng RNG ES 1 -> shz0 psegsAS m E 4 -> rw_cells psegsAS m E [C4 (wz en)] ->
 evtF psegsAS RNG Q (MS (mkR (wz (ret_bad)) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz (fmt)) x21 x23 (wz (-1)) (wz (en)) x16 x17 x18 x19 x20 x21 (wz (E)) x23 (wz (-1)) x25 x26 (wz (ES)) x28 x29 x30 x31) FR (wz (AddrAS.f_dsl_note)) fc None m (seg_rom psegsAS)) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz (E)) x23 x24 x25 x26 (wz (ES)) x28 x29 x30 x31) FR (wz (ret_open)) fc None m (seg_rom psegsAS)).
Proof. intros ER RE RS SH CE K. pose proof (SA_A34_errno.sa34_errno_shadow_read m SH) as RD. unfold RERRNO_A in *. do 2 zstep. try taken. do 2 zstep. try taken. zstep. rewrite sx32_small by lia. zrun_toA K. Qed.

Lemma insert_args (RNG:footprint) (Q:machine_state->Prop) (fd:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31:word) :
 0<=fd<128 ->
 evtF psegsAS RNG Q (MS (mkR (wz (ret_hput)) x2 x3 x4 x5 x6 x7 x8 x9 x20 (wz (6)) (wz (fd+1)) (wz (fd)) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (fd)) x25 x26 x27 x28 x29 x30 x31) FR (wz (AddrAS.f_dsl_hput)) fc None m (seg_rom psegsAS)) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (fd)) x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_good)) fc None m (seg_rom psegsAS)).
Proof. intros FD K. zstep. rewrite (SU_A33_walk.bv_swrap_small32 (fd+1)) by lia. zrun_toA K. Qed.

Lemma return_ok (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (0)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (SA_DEPI)) fc None m (seg_rom psegsAS)) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_hput)) fc None m (seg_rom psegsAS)).
Proof. intro K. zrun_toA K. Qed.

Lemma return_error (RNG:footprint) (Q:machine_state->Prop)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (1)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (SA_DEPI)) fc None m (seg_rom psegsAS)) ->
 evtF psegsAS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz (ret_bad)) fc None m (seg_rom psegsAS)).
Proof. intro K. zrun_toA K. Qed.
