(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_mut_lib P_tr_M.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A27_W1 S_A27_W2.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma S27_RA_U16A_ret : ret_pc (Z_to_bv 64 S27_RA_U16A) = Z_to_bv 64 S27_RA_U16A.
Proof. apply ret_pc_even; unfold S27_RA_U16A; cbn; lia. Qed.
Lemma S27_RA_U16B_ret : ret_pc (Z_to_bv 64 S27_RA_U16B) = Z_to_bv 64 S27_RA_U16B.
Proof. apply ret_pc_even; unfold S27_RA_U16B; cbn; lia. Qed.

Lemma s27_m2 : forall (Q : machine_state -> Prop) (sp vA p n kind mode fv : Z) (v : vmc) (payload : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x3 x4 x5 x6 x7 y11 y12 y13 y14 y15 y16 x17 x21 x22 x23 x24 x26 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= sp -> sp + 120 <= vA -> vA + 648 <= 2^64 ->
  VAT psegsS m vA v -> mem_inv psegsS m -> u8ro psegsS m (mv_prog v) payload -> mv_prog v + mv_prog_len v <= sp ->
  opnd_pre vA v payload -> 0 < n < 2^64 -> 0 <= mode < 256 ->
  let o16 := fst (u16_fun (mv_frame_end v) payload (mv_pc v)) in
  let pc4 := snd (u16_fun (mv_frame_end v) payload (mv_pc v)) in
  let l16 := fst (u16_fun (mv_frame_end v) payload pc4) in
  let pc5 := snd (u16_fun (mv_frame_end v) payload pc4) in
  let b := fst (obyte (mv_frame_end v) payload pc5) in
  let pc6 := snd (obyte (mv_frame_end v) payload pc5) in
  let off := o16 mod n in
  let newn := newn_of mode off n in
   
  (forall (m' : word -> option byte) (w10 w11 w12 w13 w14 : word), 65536 < newn ->
     VAT psegsS m' vA (set_pc v pc6) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_U16B) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2)
                          w10 w11 w12 w13 w14 y15 y16 x17
                          (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 (mask_of b)) (Z_to_bv 64 off)
                          x24 (Z_to_bv 64 p) (Z_to_bv 64 l16) (Z_to_bv 64 n) x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DEPI) fc None m' (seg_rom psegsS))) ->
   
  (forall (m' : word -> option byte) (w12 w13 w14 : word), newn <= 65536 ->
     VAT psegsS m' vA (set_pc v pc6) -> u8ro psegsS m' (mv_prog v) payload ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_ZALLOC) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2)
                          (Z_to_bv 64 vA) (Z_to_bv 64 newn) w12 w13 w14 y15 y16 x17
                          (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 newn) (Z_to_bv 64 (mask_of b)) (Z_to_bv 64 off)
                          x24 (Z_to_bv 64 p) (Z_to_bv 64 l16) (Z_to_bv 64 n) x28 x29 x30 x31)
                      F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR (Z_to_bv 64 S27_RA_U16A) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2) (Z_to_bv 64 vA)
                        y11 y12 y13 y14 y15 y16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) x21 x22 x23 x24
                        (Z_to_bv 64 p) x26 (Z_to_bv 64 n) x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SVA VB V MI PB PLO OP NR MR. cbv zeta. intros KA KB.
  pose proof OP as (WF & VA0 & VSZ & PL & PCFE & FEPL & PP & SEP).
   
  pose proof (P_dsl_u16_spec vA v payload m F fc (Z_to_bv 64 S27_RA_U16A) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 2)
                y11 y12 y13 y14 y15 y16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) x21 x22 x23 x24 (Z_to_bv 64 p) x26
                (Z_to_bv 64 n) x28 x29 x30 x31 V PB MI OP) as U1.
  eapply evt_cut; [exact U1|]. clear U1.
  intros ms1 (a11 & a12 & a13 & a14 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
  rewrite S27_RA_U16A_ret.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) PCFE) as (O16R & P4R).
  set (o16 := fst (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
  set (pc4 := snd (u16_fun (mv_frame_end v) payload (mv_pc v))) in *.
   
  apply s27_w3.
   
  assert (OP4 : opnd_pre vA (set_pc v pc4) payload) by (apply opnd_pre_pc; [exact OP| lia]).
  pose proof (P_dsl_u16_spec vA (set_pc v pc4) payload m1 F fc (Z_to_bv 64 S27_RA_U16B) (Z_to_bv 64 sp) x3 x4 x5 x6 x7 (Z_to_bv 64 vA)
                (Z_to_bv 64 2) a11 a12 a13 a14 y15 y16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 mode) (Z_to_bv 64 fv) (Z_to_bv 64 o16) x22 x23 x24
                (Z_to_bv 64 p) x26 (Z_to_bv 64 n) x28 x29 x30 x31 V1 PB1 MI1 OP4) as U2.
  eapply evt_cut; [exact U2|]. clear U2.
  intros ms2 (b11 & b12 & b13 & b14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite S27_RA_U16B_ret.
  change (mv_frame_end (set_pc v pc4)) with (mv_frame_end v) in *.
  change (mv_pc (set_pc v pc4)) with pc4 in *.
  change (mv_prog (set_pc v pc4)) with (mv_prog v) in *.
  pose proof (u16_bounds (mv_frame_end v) payload pc4 ltac:(lia)) as (L16R & P5R).
  set (l16 := fst (u16_fun (mv_frame_end v) payload pc4)) in *.
  set (pc5 := snd (u16_fun (mv_frame_end v) payload pc4)) in *.
  assert (OP5 : opnd_pre vA (set_pc (set_pc v pc4) pc5) payload) by (apply opnd_pre_pc; [exact OP4| cbn; lia]).
  pose proof OP5 as (WF5 & _ & _ & PL5 & PCFE5 & FEPL5 & _ & _).
  assert (MU12 : munch [(vA + 16, vA + 24)] m m2) by (eapply munch_trans; [exact MU1| exact MU2]).
  assert (WM12 : wmono psegsS m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
   
  eapply (s27_w4 Q sp vA o16 l16 n mode (set_pc (set_pc v pc4) pc5) payload m2 F fc (Z_to_bv 64 S27_RA_U16B) x3 x4 x5 x6 x7
            (Z_to_bv 64 2) b11 b12 b13 b14 y15 y16 x17 (Z_to_bv 64 kind) (Z_to_bv 64 fv) x22 x23 x24 (Z_to_bv 64 p) x26 x28 x29 x30 x31);
    [exact SP0| exact SVA| exact VB| exact V2| exact WF5| exact MI2| exact PB2| exact PL5| exact PLO| exact PCFE5| exact FEPL5
    | lia| lia| exact NR| exact MR| |].
  - cbv zeta. intros m3 z10 z11 z12 z13 CAP V3 PB3 MU3 WM3 MI3.
    apply (KA m3 z10 z11 z12 z13 b14); [exact CAP| exact V3| exact PB3| eapply munch_trans; [exact MU12| exact MU3]
                                      | eapply wmono_trans; [exact WM12| exact WM3]| exact MI3].
  - cbv zeta. intros m3 z12 z13 NC V3 PB3 MU3 WM3 MI3.
    apply (KB m3 z12 z13 b14); [exact NC| exact V3| exact PB3| eapply munch_trans; [exact MU12| exact MU3]
                               | eapply wmono_trans; [exact WM12| exact WM3]| exact MI3].
Qed.
