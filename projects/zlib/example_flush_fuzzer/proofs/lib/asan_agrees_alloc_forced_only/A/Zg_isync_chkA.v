(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/U1B/InfB_w7top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_isync_defsA.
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

(* a branch not taken / taken; when zstep has already folded a literal branch no `if` is left and both pass through *)
Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

Section ISYC.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition isy_chk_regs (L : ilay) (usp spb Fr : Z) (gp tp t0 t1 t2 a7 s4 s6 s7 t3 t4 t5 t6 x11 x12 x13 : word) : bvmap 5 word :=
  let S := il_S L in let As := il_As L in
  mkR (wz ISY_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) x11 x12 x13
      (wz (Z.shiftr (S + 56) 3 + SHB)) (wz 31) (wz (Z.shiftr (S + 8) 3 + SHB)) a7
      (wz S) (wz (S + 72)) s4 (wz As) s6 s7 (wz Fr) (wz (shad Fr)) (wz SHB) (wz (Z.shiftr (S + 72) 3 + SHB)) t3 t4 t5 t6.

Lemma isy_wC : forall (usp spb Fr : Z) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (gp tp t0 t1 t2 x12 x13 a5 a6 a7 s3 s4 s5 s6 s7 s11 t3 t4 t5 t6 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  HEAD <= is_mode s <= SYNC -> 0 <= ai < 2^31 -> 0 <= is_bits s < 64 ->
  mem_inv asegs m -> ART RT Σ m -> In (As, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) ->
  evt asegs (fun ms => exists (y12 y13 : word),
      (~ (ai = 0 /\ is_bits s < 8)
       /\ ms = MS (isy_chk_regs L usp spb Fr gp tp t0 t1 t2 a7 s4 s6 s7 t3 t4 t5 t6 (wz (S + 8)) y12 y13)
                  F (wz ISY_B) fc None m (seg_rom asegs))
      \/ (ai = 0 /\ is_bits s < 8
       /\ ms = MS (isy_chk_regs L usp spb Fr gp tp t0 t1 t2 a7 s4 s6 s7 t3 t4 t5 t6 (wz (-5)) y12 y13)
                  F (wz ISY_X) fc None m (seg_rom asegs)))
    (MS (mkR (wz ISY_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) (wz (-2)) x12 x13 (wz (-13)) a5 a6 a7 (wz S) s3 s4 s5 s6 s7 (wz Fr) (wz (shad Fr)) (wz SHB) s11 t3 t4 t5 t6)
        F (wz ISY_C) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LAY MR AIR BR MI HA IN CELLS ZS GA.
  unfold isy_chk_regs. cbv zeta.
  unfold ISY_RA1, ISY_C, ISY_B, ISY_X in *. unfold HEAD, SYNC in MR.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* strm->zalloc: add a2,s2,64 ; srl ; add ; lbu ; bnez (report) ; ld a2,0(a2) ; beqz a2 (-> X) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* strm->zfree: add s3,s2,72 ; srl s11 ; add s11 ; lbu ; bnez ; ld a2,0(s3) ; beqz a2 *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* strm->state: add a2,s2,56 ; srl a4 ; add a4 ; lbu a3 ; bnez ; ld a3,0(a2) ; beqz a3 *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* state->strm: srl a5,a3,3 ; add a5 ; lbu a5 ; bnez ; ld a5,0(a3) ; bne a5,s2 *)
  zstep. zstep. zstep. zstep. bf. zstep. zstep. bf.
  (* state->mode: add a3,a3,8 ; srl a5 ; add a5 ; lb a5 ; bnez ; lw a3,0(a3) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  (* lui a5 ; add a5,a5,204 ; addw a3,a3,a5 ; li a5,31 ; bltu a5,a3 (-> X; not taken) *)
  zstep. zstep. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_false.
  (* lbu a1,0(a4) ; bnez (the shadow of strm + 56 again) *)
  zstep. zstep. bf.
  (* add a1,s2,8 ; srl a6 ; add a6 ; lb a2,0(a6) ; ld s5,56(s2) ; bnez a2 ; lw a2,0(a1) (avail_in) ; bnez a2 (-> B) *)
  zstep. zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz ai) by lia.
  zstep. br_cases K.
  - (* avail_in <> 0: cut B *)
    apply evt_done. do 2 eexists. left. split; [intros (E0 & _); lia|]. reflexivity.
  - (* avail_in = 0: add a2,s5,104 ; srl a3 ; add a3 ; lb a3 ; bnez ; lw a2,0(a2) (bits) ; li a3,8 ; bgeu a2,a3 (-> B) *)
    zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_bits s)) by lia.
    zstep. zstep. br_cases K2.
    + (* bits >= 8: cut B *)
      apply evt_done. do 2 eexists. left. split; [intros (_ & E8); lia|]. reflexivity.
    + (* bits < 8: li a1,-5 ; j X *)
      zstep. zstep.
      apply evt_done. do 2 eexists. right. split; [lia|]. split; [lia|]. reflexivity.
Qed.

End ISYC.
