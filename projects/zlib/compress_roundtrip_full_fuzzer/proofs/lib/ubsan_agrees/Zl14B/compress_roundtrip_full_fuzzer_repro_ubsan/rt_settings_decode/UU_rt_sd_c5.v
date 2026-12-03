(** * UU_rt_sd_c5 -- rt_settings_decode (UBSan plain image), the case of 5 bytes read *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU UU_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require U_rt_settings_decode UU_rt_cur U_run_init UU_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Zl14B.compress_roundtrip_full_fuzzer_repro_ubsan.rt_settings_decode Require Import UU_rt_sd_kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma sdu_c5 : rtu_sd_case 5.
Proof.
  unfold rtu_sd_case, rtu_settings_decode_entry. intros until junk.
  intros Hk ST LO E0 E1 C0 CA S0 SA CUR DAT LEN SET Hp Hp2 Hn D1 D2 D3 D4 D5 D6 MI.
  subst a0 a1.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (C, C + 16); (S, S + 28)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof (rw_cells_bound psegs m C _ CUR) as CB. cbn [cells_size csize Nat.add] in CB.
  pose proof (rw_cells_bound psegs m S _ SET) as SBd. cbn [cells_size csize Nat.add] in SBd.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 bs7]]]]]]]; cbn [length] in LEN, Hk; cbn [map] in DAT;
    try (exfalso; lia).
  assert (N : n = 5) by lia. subst n.
  pose proof (I : btag 0%nat b0) as BT0.
  pose proof (I : btag 1%nat b1) as BT1.
  pose proof (I : btag 2%nat b2) as BT2.
  pose proof (I : btag 3%nat b3) as BT3.
  pose proof (I : btag 4%nat b4) as BT4.
  change (ro_cells psegs m p (map C1 [b0; b1; b2; b3; b4])) in DAT.
  apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT0 DAT].
  apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT1 DAT].
  apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT2 DAT].
  apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT3 DAT].
  apply UU_rt_piece.ro_c1_splitG in DAT. destruct DAT as [DAT4 _].
  carve_frame 48%nat ST.
  all: time awalk.
  all: rewrite ?U_run_init.ri_sx32_small in * by lia.
  all: match goal with H : stk psegs _ _ ?A, F : rw_cells psegs _ ?A _ |- _ => release_frame F H (bv_unsigned sp) end.
  all: time aleaf.
Qed.
