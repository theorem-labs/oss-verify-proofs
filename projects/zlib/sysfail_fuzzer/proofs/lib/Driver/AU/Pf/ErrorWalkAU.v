(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import InitMem CellBridge.
Import ListNotations. Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Definition pc_entry := (addr! (AddrAUS.f_dsl_step + 0x27fc)).
Definition pc_hget := (addr! (AddrAUS.f_dsl_step + 0x2810)).
Definition pc_clear := (addr! (AddrAUS.f_dsl_step + 0x2818)).
Definition pc_branch := (addr! (AddrAUS.f_dsl_step + 0x281c)).
Definition pc_err := (addr! (AddrAUS.f_dsl_step + 0x2828)).
Definition pc_note := (addr! (AddrAUS.f_dsl_step + 0x2840)).
Definition pc_strlen := (addr! (AddrAUS.f_dsl_step + 0x2850)).
Definition pc_report := (addr! (AddrAUS.f_dsl_step + 0x286c)).
Definition pc_close := (addr! (AddrAUS.f_dsl_step + 0x2f88)).
Definition fmt_addr : Z := AddrAUS.d___str__122.
Definition tag_addr : Z := AddrAUS.d___str__123.
Lemma entry_address : SAU_ARM_ENTRY 57=pc_entry. Proof. reflexivity. Qed.

Lemma entry {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (v fb:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  x27=wz v ->
  evtF psegsAUS RNG Q (MS (mkR (wz pc_hget) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) (wz 5) (wz 0) x13 x14 x15 x16 x17 (wz fb) x19 x20 (wz (fb+832)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hget) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz fb) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_entry) fc None m (seg_rom psegsAUS)).
Proof.
  intros -> K. unfold pc_entry,pc_hget in *. do 5 zstep. exact K.
Qed.

Lemma open_errno {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (sh:Z) (sb:byte) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=sh ->
  sh+128<=2^64 ->
  mem_inv psegsAUS m ->
  rw_cells psegsAUS m (sh+104) [C1 sb] ->
  rng RNG (sh+104) 1 ->
  (forall m', munch [(sh+104,sh+105)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (sh+104) [C1 (Z_to_bv 8 4)] ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (wz 4) x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_clear) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_hget) fc None m (seg_rom psegsAUS)).
Proof.
  intros S T MI C R K. unfold pc_hget,pc_clear in *. pose proof (munch_refl [(sh+104,sh+105)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM. do 2 zstep. eapply K;eassumption.
Qed.

Lemma clear_errno {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (fb:Z) (w:word) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=fb ->
  fb+1024<=2^64 ->
  fb mod 8=0 ->
  mem_inv psegsAUS m ->
  rw_cells psegsAUS m (fb+832) [C4 w] ->
  rng RNG (fb+832) 4 ->
  (forall m', munch [(fb+832,fb+836)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (fb+832) [C4 (wz 0)] ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (fb+832)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_branch) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (fb+832)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_clear) fc None m (seg_rom psegsAUS)).
Proof.
  intros F0 F1 F8 MI C R K. unfold pc_clear,pc_branch in *. assert (A4:(fb+832) mod 4=0) by (Z.div_mod_to_equations;lia). pose proof (munch_refl [(fb+832,fb+836)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM. zstep. eapply K;eassumption.
Qed.

Lemma branch {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (p:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=p<2^64 ->
  (p=0 -> evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_close) fc None m (seg_rom psegsAUS))) ->
  (p<>0 -> evtF psegsAUS RNG Q (MS (mkR (wz pc_err) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x21 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_gzerror) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_branch) fc None m (seg_rom psegsAUS)).
Proof.
  intros P K0 K. unfold pc_branch,pc_close,pc_err in *. zstep. destruct (Z.eq_dec p 0) as [->|N];[brF_t B;zstep;exact (K0 eq_refl)|brF_f B;do 2 zstep;exact (K N)].
Qed.

Lemma format_note {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (fb v e:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  x27=wz v ->
  0<=fb ->
  fb+1024<=2^64 ->
  fb mod 8=0 ->
  -2^31<=e<2^31 ->
  rw_cells psegsAUS m (fb+832) [C4 (wz e)] ->
  rng RNG (fb+832) 4 ->
  evtF psegsAUS RNG Q (MS (mkR (wz pc_note) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) (wz fmt_addr) (wz e) x13 x14 x15 x16 x17 x18 x19 x20 (wz (fb+832)) x10 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (fb+832)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_err) fc None m (seg_rom psegsAUS)).
Proof.
  intros -> F0 F1 F8 ER C R K. unfold pc_err,pc_note,fmt_addr in *. assert (A4:(fb+832) mod 4=0) by (Z.div_mod_to_equations;lia). do 6 zstep. rewrite ?(sx32_small e) by lia. exact K.
Qed.

Lemma strlen {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (fb e a:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<a<2^64 ->
  0<=fb ->
  fb+1024<=2^64 ->
  fb mod 8=0 ->
  -2^31<=e<2^31 ->
  rw_cells psegsAUS m (fb+832) [C4 (wz e)] ->
  rng RNG (fb+832) 4 ->
  evtF psegsAUS RNG Q (MS (mkR (wz pc_strlen) x2 x3 x4 x5 x6 x7 x8 x9 (wz a) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz e) (wz a) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f___wrap_strlen) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (fb+832)) (wz a) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_note) fc None m (seg_rom psegsAUS)).
Proof.
  intros P F0 F1 F8 ER C R K. unfold pc_note,pc_strlen in *. assert (A4:(fb+832) mod 4=0) by (Z.div_mod_to_equations;lia). zstep. brF_f B. do 3 zstep. rewrite ?(sx32_small e) by lia. exact K.
Qed.

Lemma report {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (v:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  x27=wz v ->
  evtF psegsAUS RNG Q (MS (mkR (wz pc_report) x2 x3 x4 x5 x6 x7 x8 x9 (wz v) (wz tag_addr) x21 x22 x10 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_report) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_strlen) fc None m (seg_rom psegsAUS)).
Proof.
  intros -> K. unfold pc_strlen,pc_report,tag_addr in *. do 7 zstep. exact K.
Qed.

Lemma success {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint)  (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_close) fc None m (seg_rom psegsAUS)) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_report) fc None m (seg_rom psegsAUS)).
Proof.
  intro K. unfold pc_close,pc_report in *. do 2 zstep;exact K.
Qed.

Lemma close_errno {rc:runConstT} (Q:machine_state->Prop) (RNG:footprint) (sh:Z) (m:word->option byte) (FR:bvmap 5 word) (fc:bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
  0<=sh ->
  sh+128<=2^64 ->
  mem_inv psegsAUS m ->
  rw_cells psegsAUS m (sh+104) [C1 (Z_to_bv 8 4)] ->
  rng RNG (sh+104) 1 ->
  (forall m', munch [(sh+104,sh+105)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (sh+104) [C1 (Z_to_bv 8 (-8))] ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-8)) x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz sh) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz pc_close) fc None m (seg_rom psegsAUS)).
Proof.
  intros S T MI C R K. unfold pc_close,SAU_DEPI in *. pose proof (munch_refl [(sh+104,sh+105)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM. zstep. replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq;reflexivity). do 2 zstep. replace (wz (-8)) with (wz 18446744073709551608) in K by (apply bv_eq;reflexivity). assert (E1:Z_to_bv 8 18446744073709551608=Z_to_bv 8 (-8)) by (apply bv_eq;reflexivity). assert (E2:Z_to_bv 8 248=Z_to_bv 8 (-8)) by (apply bv_eq;reflexivity). eapply K;first [eassumption|rewrite <- E1;assumption|rewrite <- E2;assumption].
Qed.
