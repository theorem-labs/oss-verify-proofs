(* rb14-reloc kc3r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_rt_sd_c5 — plain rt_settings_decode, the case of 5 bytes read *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImage U_rt_settings_decode U_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require U_run_init.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.flia ::=
  first [ assumption
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.slim;
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.LiaTuning.zify_prune;
          first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.LiaTuning.zify_noeuclid;
                  Z.euclidean_division_equations_cleanup; xlia zchecker
                | Zify.zify; xlia zchecker ] ].
Lemma sd_c5 : rt_sd_case 5.
Proof.
  unfold rt_sd_case, rt_settings_decode_entry0. intros until junk.
  intros Hk EA0 EA1 CUR DAT LEN SC Hp Hp6 Hn D1 D2 D3 MI. subst a0 a1.
  pose proof (rw_cells_bound _ _ _ _ CUR) as CB. cbn [cells_size csize Nat.add] in CB.
  pose proof (rw_cells_bound _ _ _ _ SC) as SB. cbn [cells_size csize Nat.add] in SB.
  pose proof (munch_refl [(C, C + 16); (S, S + 28)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 bs7]]]]]]]; cbn [length] in LEN, Hk; cbn [map] in DAT;
    try (exfalso; lia).
    assert (N5 : n = 5) by lia. subst n.
    sd_pre b2.
    all: zs; zs; brk2.
    all: (do 5 zs); zs; brk2.
    1: (do 4 zs).
    1: time (sd_fold_tb b3 (bv_unsigned b3 mod 8 + 8)).
    2, 3: time (sd_win7 b3).
    all: time (walk_to 90528).
    all: time (sd_mem9 b4).
    1: sd_case8 b3.
    9, 10: sd_case7 b3.
    all: time walk5.
    all: rewrite ?U_run_init.ri_sx32_small in * by lia.
    all: time leaf2.
Qed.
