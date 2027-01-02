(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/U1B/InfB_w7top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_bkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* a branch not taken / taken; when zstep has already folded a literal branch no `if` is left and both pass through *)
Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

Definition isy_chk_regs (L : ilay) (ra sp gp tp t0 t1 t2 s1 a6 a7 s2 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 x11 x12 x13 : word) : bvmap 5 word :=
  let S := il_S L in let As := il_As L in
  mkR ra sp gp tp t0 t1 t2 (wz (S + 72)) s1 (wz S) x11 x12 x13
      (wz (Z.shiftr (S + 8) 3 + SHB)) (wz 32) a6 a7
      s2 s3 (wz As) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) s7 s8 s9 s10 s11 t3 t4 t5 t6.

Lemma isy_wC : forall (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= ai < 2^31 -> 0 <= is_bits s < 64 ->
  mem_inv bsegs m -> isy_shb_cells m ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> zsh bsegs m As 897 ->
  evt bsegs (fun ms => exists (y12 y13 : word),
      (~ (ai = 0 /\ is_bits s < 8)
       /\ ms = MS (isy_chk_regs L ra sp gp tp t0 t1 t2 s1 a6 a7 s2 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 (wz (S + 8)) y12 y13)
                  F (wz ISY_B) fc None m (seg_rom bsegs))
      \/ (ai = 0 /\ is_bits s < 8
       /\ ms = MS (isy_chk_regs L ra sp gp tp t0 t1 t2 s1 a6 a7 s2 s3 s7 s8 s9 s10 s11 t3 t4 t5 t6 (wz (-5)) y12 y13)
                  F (wz ISY_X) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ISY_C) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY MR AIR BR MI CC CELLS ZS GA ZA.
  unfold isy_chk_regs. cbv zeta.
  unfold ISY_C, ISY_B, ISY_X in *. unfold HEAD, SYNC in MR.
  destruct CC as (G1 & G2). unfold ISY_GOT_SHB, ISY_SHB_VAR in G1, G2.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* li a1,-2 ; beqz a0 (-> X; strm is not NULL) ; and a2,a0,7 ; bnez a2 (UBSan: strm aligned) *)
  zstep. zstep. bf. zstep. al8 (il_S L). zstep. bf.
  (* auipc a2 ; ld a2,-640(a2) (the GOT slot) ; ld s5,0(a2) (the shadow base) *)
  zstep. lstep. lstep.
  (* strm->zalloc: add a2,a0,64 ; srl a3 ; add a3 ; lbu a3 ; bnez (report) ; ld a2,0(a2) ; beqz a2 (-> X) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* strm->zfree: add s0,a0,72 ; srl s6 ; add s6 ; lbu a2 ; bnez ; ld a2,0(s0) ; beqz a2 *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* strm->state: add a2,a0,56 ; srl a4 ; add a4 ; lbu a3 ; bnez ; ld a3,0(a2) ; beqz a3 *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* UBSan: and a5,a3,7 ; bnez a5 (state aligned) *)
  zstep. al8 (il_As L). zstep. bf.
  (* state->strm: srl a5,a3,3 ; add a5 ; lbu a5 ; bnez ; ld a5,0(a3) ; bne a5,a0 *)
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* state->mode: add a3,a3,8 ; srl a5 ; add a5 ; lb a5 ; bnez ; lw a3,0(a3) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  (* lui a5 ; add a5,a5,204 ; addw a3,a3,a5 ; li a5,32 ; bgeu a3,a5 (-> X; not taken) *)
  zstep. zstep. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_false.
  (* lbu a1,0(a4) ; bnez (the shadow of strm + 56 again) *)
  zstep. zstep. bf.
  (* add a1,a0,8 ; srl a4 ; add a4 ; lb a2,0(a4) ; ld s4,56(a0) ; bnez a2 ; lw a3,0(a1) (avail_in) *)
  zstep. zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz ai) by lia.
  (* and a2,s4,7 ; beqz a3 (-> the bits test) *)
  zstep. al8 (il_As L). zstep. br_cases K.
  all: first
    [ (* avail_in <> 0: seqz a2,a2 ; j ; beqz s4 (UBSan) ; beqz a2 (UBSan) : cut B *)
      zstep; zstep; zstep; bf; zstep; bf;
      apply evt_done; do 2 eexists; left; split; [intros (E0 & _); lia|]; reflexivity
    | (* avail_in = 0: beqz s4 ; bnez a2 (UBSan) ; add a2,s4,104 ; srl a3 ; add a3 ; lb a3 ; bnez ; lw a2,0(a2) (bits) ;
         li a3,8 ; bgeu a2,a3 (-> cut B through li a2,1) *)
      zstep; bf; zstep; bf; zstep; zstep; zstep; zstep; zstep; bf; zstep; rewrite (sx32_wz (is_bits s)) by lia;
      zstep; zstep; br_cases K2;
      first
        [ (* bits >= 8: li a2,1 ; beqz s4 ; beqz a2 : cut B *)
          zstep; zstep; bf; zstep; bf;
          apply evt_done; do 2 eexists; left; split; [intros (_ & E8); lia|]; reflexivity
        | (* bits < 8: li a1,-5 ; j X *)
          zstep; zstep;
          apply evt_done; do 2 eexists; right; split; [lia|]; split; [lia|]; reflexivity ] ].
Qed.
