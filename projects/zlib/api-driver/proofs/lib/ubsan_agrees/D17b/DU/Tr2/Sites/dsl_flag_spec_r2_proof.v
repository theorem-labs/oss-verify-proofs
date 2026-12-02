(*                          PROOF of the UBSan SITE dsl_flag_spec_r2 (RULING R3.4, for       ;                                          ,
   module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.dsl_flag_spec_r2_proof) of                                    
   (         , md5         ). The r2 UBSan walk of dsl_flag+0x0 .. dsl_flag+0x58 (23 instructions; dsl_flag+0x5c is the
   alignment trap, not taken: V is 8-aligned), calling dsl_u8 (the built D17b/DU/Sp/U_u8.dsl_u8_spec of w2) when no bit is left.
   The 11-15 proof (        D17b/DU/Sp/H_flag.v:65) is stored replay text: this walk is written fresh, in the style of the
   built D17b/DU/Sp/U_u32.dsl_u32_spec. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import U_u8 U_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import dsl_flag_spec_r2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the reservoir byte through [lw] (sign extension), [srlw 1] and [andi 1] *)
Lemma flag_srl : forall b, 0 <= b < 256 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 (bv_unsigned (sx32 (Z_to_bv 64 b)))) 1) = Z.shiftr b 1
  /\ Z.land (bv_unsigned (sx32 (Z_to_bv 64 b))) 1 = Z.land b 1.
Proof.
  intros b H. rewrite (sx32_small b) by lia. rewrite unsigned_lit by lia. split; [| reflexivity].
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. rewrite (Z.mod_small b) by lia.
  apply swrap32_id. rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
  assert (0 <= b / 2 <= b) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]). lia.
Qed.

Theorem dsl_flag_spec_r2 : dsl_flag_spec_stmt_r2.
Proof.
  unfold dsl_flag_spec_stmt_r2.
  intros sp vA v payload lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    V PB MI PRE FOK ST LO SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  destruct FOK as [FB FNB].
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  unfold U_DSL_FLAG.
  (* add sp,-16 ; sd ra,8(sp) ; sd s0,0(sp) ; mv s0,a0 *)
  zstep. carve_frame 16%nat ST. zstep. zstep. zstep.
  (* and a0,a0,7 ; bnez a0 -> dsl_flag+0x5c (unimp) *)
  zstep. zstep. rewrite (land7_mod8 vA) by lia. br_f K0. clear K0.
  (* lw a1,580(s0) ; beqz a1 -> dsl_flag+0x28 *)
  zstep. zstep. rewrite (sx32_small (mv_nbits v)) by lia.
  destruct (Z.eqb_spec (mv_nbits v) 0) as [N0|N0].
  - (* no bit left: refill. mv a0,s0 ; jal dsl_u8 *)
    br_t K1. clear K1.
    zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegs mx vA v) by (vat_close; exact V) end. clear V.
    call (dsl_u8_spec vA v payload); [exact V1| exact PB| exact MI| exact PRE|].
    clear V1. rewrite u8_val_obyte, u8_pc_obyte with (payload := payload) in *. vmcbn_in PC.
    destruct (obyte (mv_frame_end v) payload (mv_pc v)) as [a pc1] eqn:H1. cbn [fst snd] in PC |- *.
    pose proof (obyte_range (mv_frame_end v) payload (mv_pc v) ltac:(lia)) as [R1 P1]. rewrite H1 in R1, P1. cbn [fst snd] in R1, P1.
    rename PC into V. clear POST. rename MI0 into MI.
    vat_open V.
    (* sw a0,576(s0) ; li a1,7 *)
    zstep. zstep.
    (* lw a0,576(s0) ; srlw a2,a0,1 ; and a0,a0,1 *)
    zstep. zstep. zstep.
    destruct (flag_srl a R1) as [S1 S2]. rewrite S1, S2.
    (* sw a2,576(s0) ; sw a1,580(s0) ; ld ra,8(sp) ; ld s0,0(sp) *)
    zstep. zstep. zstep. zstep. release_frame FR ST sp.
    (* add sp,sp,16 ; ret *)
    zstep. zstep.
    apply evt_done. unfold dsl_flag_post. do 5 eexists.
    split. { unfold flag_val, flag_bits. rewrite N0, H1. cbn [Z.eqb fst]. reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
    unfold flag_vmc, flag_bits, flag_pc, flag_nbits. rewrite N0, H1. cbn [Z.eqb fst snd]. vat_close. exact V.
  - (* bits left: addi a1,a1,-1 ; j dsl_flag+0x38 *)
    br_f K1. clear K1.
    zstep. zstep.
    (* lw a0,576(s0) ; srlw a2,a0,1 ; and a0,a0,1 *)
    zstep. zstep. zstep.
    destruct (flag_srl (mv_bits v) FB) as [S1 S2]. rewrite S1, S2.
    (* sw a2,576(s0) ; sw a1,580(s0) ; ld ra,8(sp) ; ld s0,0(sp) *)
    zstep. zstep. zstep. zstep. release_frame FR ST sp.
    (* add sp,sp,16 ; ret *)
    zstep. zstep.
    apply evt_done. unfold dsl_flag_post. do 5 eexists.
    split. { unfold flag_val, flag_bits. rewrite (proj2 (Z.eqb_neq _ _) N0). reflexivity. }
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [| split; [exact PB| exact ST]].
    unfold flag_vmc, flag_bits, flag_pc, flag_nbits. rewrite (proj2 (Z.eqb_neq _ _) N0). vat_close. exact V.
Qed.

Print Assumptions dsl_flag_spec_r2.
