(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz z := (Z_to_bv 64 z).

Definition GW_4 : Z := (addr! (AddrPS.f_gzwrite + 0x4)).
Definition GW_24 : Z := (addr! (AddrPS.f_gzwrite + 0x24)).
Definition GW_38 : Z := (addr! (AddrPS.f_gzwrite + 0x38)).
Definition GW_50 : Z := (addr! (AddrPS.f_gzwrite + 0x50)).    
Definition GW_64 : Z := (addr! (AddrPS.f_gzwrite + 0x64)).    
Definition GW_68 : Z := (addr! (AddrPS.f_gzwrite + 0x68)).    
Definition GW_6c : Z := (addr! (AddrPS.f_gzwrite + 0x6c)).    
Definition GW_88 : Z := (addr! (AddrPS.f_gzwrite + 0x88)).    
Definition GW_8c : Z := (addr! (AddrPS.f_gzwrite + 0x8c)).    

 
Lemma sextw_small_p : forall r, -2^31 <= r < 2^31 -> wz (bv_swrap 32 (r mod 18446744073709551616 + 0)) = wz r.
Proof.
  intros r R. f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Section GwWalkP.

   
  Lemma gw_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_6c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gzwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GW_6c in *.
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma gw_ptr : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p < 2^64 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_4) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gzwrite) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros PR K. unfold GW_4 in *.
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma gw_mode : forall (Q : machine_state -> Prop) (p mode : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= mode < 2^31 -> mode <> 31153 ->
    rw_cells psegsS m (p + 24) [C4 (wz mode)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 (wz mode) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_68) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB MR MW CM K. unfold GW_4, GW_68 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small mode MR).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma gw_errE : forall (Q : machine_state -> Prop) (p err : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 ->
    rw_cells psegsS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsS m (p + 120) [C4 (wz err)] -> rw_cells psegsS m (p + 76) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 (wz 0) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_68) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB ER EN CM CE CA K. unfold GW_4, GW_68 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma gw_pass0 : forall (Q : machine_state -> Prop) (p : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 ->
    rw_cells psegsS m (p + 24) [C4 (wz 31153)] -> rw_cells psegsS m (p + 120) [C4 (wz 0)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 (wz 0) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_24) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB CM CE K. unfold GW_4, GW_24 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small 0 ltac:(lia)).
    zstep. first [br_t G; try clear G | if_true].
    exact K.
  Qed.

   
  Lemma gw_pass1 : forall (Q : machine_state -> Prop) (p err again : Z) (m : word -> option byte) (F : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> err <> 0 -> -2^31 <= again < 2^31 -> again <> 0 ->
    rw_cells psegsS m (p + 24) [C4 (wz 31153)] ->
    rw_cells psegsS m (p + 120) [C4 (wz err)] -> rw_cells psegsS m (p + 76) [C4 (wz again)] ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 (wz again) (wz 31153) x15 x16 x17 x18 x19 x20 x21 x22
                          x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_24) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_4) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros P0 PB ER EN AR AN CM CE CA K. unfold GW_4, GW_24 in *.
    zstep. zstep. zstep.
    rewrite (sx32_small 31153 ltac:(lia)).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small err ER).
    zstep. first [br_f G; try clear G | if_false].
    zstep. rewrite (sx32_small again AR).
    zstep. first [br_f G; try clear G | if_false].
    exact K.
  Qed.

   
  Lemma gw_pro : forall (Q : machine_state -> Prop) (SP lo : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 32 ->
    (forall (m' : word -> option byte),
       munch [(SP + -32, SP)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (SP + -32) ->
       rw_cells psegsS m' (SP + -32) [C8 x18; C8 x9; C8 x8; C8 x1] ->
       evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                             x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (wz GW_38) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31)
           F (wz GW_24) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO K. unfold GW_24, GW_38 in *.
    pose proof (munch_refl [(SP + -32, SP)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    carve_frame 32%nat ST.
    do 5 zstep.
    eapply K; eassumption.
  Qed.

   
  Lemma gw_clr : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evt psegsS Q (MS (mkR (wz GW_50) x2 x3 x4 x5 x6 x7 x10 x11 x10 (wz 0) (wz 0) x13 x14 x15 x16 x17 x12 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_38) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GW_38, GW_50 in *.
    do 6 zstep.
    exact K.
  Qed.

   
  Lemma gw_len : forall (Q : machine_state -> Prop) (l : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    0 <= l < 2^63 ->
    evt psegsS Q (MS (mkR (wz GW_64) x2 x3 x4 x5 x6 x7 x8 x9 x8 x9 (wz l) x13 x14 x15 x16 x17 (wz l) x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_write) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz l) x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_50) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros LR K. unfold GW_50, GW_64 in *.
    zstep. first [br_f G; try clear G | if_false].
    do 4 zstep.
    exact K.
  Qed.

   
  Lemma gw_lenneg : forall (Q : machine_state -> Prop) (l : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    2^63 <= l < 2^64 ->
    evt psegsS Q (MS (mkR (wz GW_88) x2 x3 x4 x5 x6 x7 x8 x9 x8 (wz (-3)) (wz AddrPS.a_gzwrite_1) x13 x14 x15 x16 x17 (wz l)
                          x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz AddrPS.f_gz_error) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz l) x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_50) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros LR K. unfold GW_50, GW_88 in *.
    zstep. first [br_t G; try clear G | if_true].
    do 5 zstep.
    exact K.
  Qed.

   
  Lemma gw_aw : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_8c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_64) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GW_64, GW_8c in *.
    zstep.
    exact K.
  Qed.

   
  Lemma gw_ret0f : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_8c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_88) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GW_88, GW_8c in *.
    zstep.
    exact K.
  Qed.

   
  Lemma gw_epi : forall (Q : machine_state -> Prop) (SP lo r : Z) (r1 r8 r9 r18 : word)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 ->
    mem_inv psegsS m -> stk psegsS m lo (SP + -32) -> lo <= SP + -32 ->
    rw_cells psegsS m (SP + -32) [C8 r18; C8 r9; C8 r8; C8 r1] ->
    (stk psegsS m lo SP ->
     evt psegsS Q (MS (mkR r1 (wz SP) x3 x4 x5 x6 x7 r8 r9 (wz r) x11 x12 x13 x14 x15 x16 x17 r18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc r1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR x1 (wz (SP + -32)) x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                          x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz GW_8c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR MI ST LO FR K. unfold GW_8c in *.
    do 5 zstep.
    zstep. rewrite (sextw_small_p r RR).
    zstep.
    release_frame FR ST SP.
    exact (K ST).
  Qed.

   
  Lemma gw_ret0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_6c) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_68) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros K. unfold GW_68, GW_6c in *.
    zstep.
    exact K.
  Qed.

   
  Lemma gw_out : forall (Q : machine_state -> Prop) (r : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= r < 2^31 ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegsS)) ->
    evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz r) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                          x27 x28 x29 x30 x31)
           F (wz GW_6c) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros RR K. unfold GW_6c in *.
    zstep. rewrite (sextw_small_p r RR).
    zstep.
    exact K.
  Qed.
End GwWalkP.
