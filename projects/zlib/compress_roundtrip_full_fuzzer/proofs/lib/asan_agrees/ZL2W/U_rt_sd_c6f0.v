(* rb14-reloc c6r1 (                     ): 1.3.1 -> 1.4 round-trip image addresses; source md5                                  *)
(** * ZL2W.U_rt_sd_c6f0 — plain rt_settings_decode, six bytes read, format byte b2 mod 3 = 0.
                ,            (          s3): the first of the three files that split U_rt_sd_c6 by format.  The
      proof is the one-file c6 proof (          text) on the one format: a local sd_case3 uses the premise instead
      of splitting three ways, and only the window tail of this format remains (b3 mod 8 + 8, eight window cases).
      The cursor's [Z.min n 6] is 6 here, so it is rewritten once before the walk splits. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImage U_rt_settings_decode U_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require U_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import U_rt_sd_c6d.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the format byte is fixed: use the premise instead of a three-way split *)
Local Ltac sd_case3 b ::=
  lazymatch goal with HF : c6_hide (bv_unsigned b mod 3 = _) |- _ => unfold c6_hide in HF;
    rewrite HF; let KF := fresh "KF" in pose proof (proj2 (Z.eqb_eq _ _) HF) as KF end.

Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.flia ::=
  first [ assumption
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.ZBridge.slim;
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.LiaTuning.zify_prune;
          first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.LiaTuning.zify_noeuclid;
                  Z.euclidean_division_equations_cleanup; xlia zchecker
                | Zify.zify; xlia zchecker ] ].
Lemma sd_c6f0 : rt_sd_case6f 0.
Proof.
  unfold rt_sd_case6f, rt_settings_decode_entry0. intros until junk.
  intros Hk HF EA0 EA1 CUR DAT LEN SC Hp Hp6 Hn D1 D2 D3 MI. subst a0 a1.
  pose proof (rw_cells_bound _ _ _ _ CUR) as CB. cbn [cells_size csize Nat.add] in CB.
  pose proof (rw_cells_bound _ _ _ _ SC) as SB. cbn [cells_size csize Nat.add] in SB.
  pose proof (munch_refl [(C, C + 16); (S, S + 28)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  destruct bs as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 bs7]]]]]]]; cbn [length] in LEN, Hk; cbn [map] in DAT;
    try (exfalso; lia).
    specialize (HF b2 eq_refl). change (c6_hide (bv_unsigned b2 mod 3 = 0)) in HF.
    assert (N6 : 6 <= n) by lia.
    assert (MIN6 : Z.min n 6 = 6) by lia. rewrite MIN6.
    sd_pre b2.
    all: zs; zs; brk2.
    all: (do 5 zs); zs; brk2.
    all: (do 4 zs).
    all: time (sd_fold_tb b3 (bv_unsigned b3 mod 8 + 8)).
    all: time (walk_to 90528).
    all: time (sd_mem9 b4).
    all: time (walk_to 90628).
    all: sd_case8 b3.
    all: time walk8.
    all: rewrite ?U_run_init.ri_sx32_small in * by lia.
    all: time leaf7.
Qed.
