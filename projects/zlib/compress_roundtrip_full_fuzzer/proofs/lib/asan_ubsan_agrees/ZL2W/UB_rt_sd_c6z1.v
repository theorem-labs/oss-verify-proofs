(** * ZL2W.UB_rt_sd_c6z1 — the c6 case of rt_settings_decode when b2 mod 3 = 0 and b3 mod 8 = 1 (            one window residue of c6f0) *)
(* r2 (pc-inflate           ,           s3): the plan S may also sit on the ASan fake arm below lo (the kit's widened rtb_sd_case); this
   lemma is now joined from its four placement files UB_rt_sd_c6z1_p0 .. p3 (UB_rt_sd_sx) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA2 UB_rt_settings_decode UB_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_rt_settings_decode UB_rt_cur UU_rt_cur U_run_init UB_rt_piece
  UU_rt_piece UA_rt_piece.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6d UB_rt_sd_c6w.
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shA | solve_load_shC | solve_load_shL | solve_load_shzR psegs
        | solve_load_shzL psegs | sh_guard | solve_load_base | solve_load_image ].

(** the format byte is fixed: use the premise instead of a three-way split *)
Local Ltac sd_case3 b ::=
  lazymatch goal with HF : c6_hide (bv_unsigned b mod 3 = _) |- _ => unfold c6_hide in HF;
    rewrite HF; let KF := fresh "KF" in pose proof (proj2 (Z.eqb_eq _ _) HF) as KF end.

(** the window byte is fixed: use the premise instead of an eight- / seven-way split *)
Local Ltac sd_case8 b ::=
  lazymatch goal with HW : c6_hide (bv_unsigned b mod 8 = _) |- _ => unfold c6_hide in HW;
    rewrite HW; let KW := fresh "KW" in pose proof (proj2 (Z.eqb_eq _ _) HW) as KW end.
Local Ltac sd_case7 b ::=
  lazymatch goal with HW : c6_hide (bv_unsigned b mod 7 = _) |- _ => unfold c6_hide in HW;
    rewrite HW; let KW := fresh "KW" in pose proof (proj2 (Z.eqb_eq _ _) HW) as KW end.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_sx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6z1_p0 UB_rt_sd_c6z1_p1 UB_rt_sd_c6z1_p2 UB_rt_sd_c6z1_p3.

Lemma sdb_c6z1 : rtb_sd_case6fw 0 8 1.
Proof.
  apply case6fwP_to_case6fw. intros j Hj.
  destruct j as [|[|[|[|j]]]]; [exact sdb_c6z1_p0 | exact sdb_c6z1_p1 | exact sdb_c6z1_p2 | exact sdb_c6z1_p3 | exfalso; lia].
Qed.
