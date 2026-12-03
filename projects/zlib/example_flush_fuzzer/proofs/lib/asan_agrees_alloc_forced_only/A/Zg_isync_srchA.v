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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA Zg_isync_s2A.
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

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

Section ISYE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma isy_wE : forall (L : ilay) (s : inflate_state) (d : list byte) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (x1 sp' gp tp x5 x6 x7 x8 x9 x10 x13 x14 x15 x17 x19 x20 x21 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s -> 0 <= is_have s <= 4 ->
  ai = Z.of_nat (length d) -> ai < 2^31 -> 0 < ni -> ni + ai < 2^47 ->
  bytes_at asegs m ni d -> acc asegs m ni ai ->
  mem_inv asegs m -> ART RT Σ m -> In (As, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) ->
  evt asegs (fun ms => exists (y13 y28 y29 y30 y31 : word),
      ms = MS (mkR x1 sp' gp tp (wz (snd (syncsearch_loop (bz8 d) (is_have s) 0))) (wz (Z.shiftr (As + 156) 3 + SHB)) (wz ai) x8 x9 x10
                   (wz (S + 8)) (wz (As + 156)) y13 (wz ni) (wz (Z.shiftr S 3 + SHB)) (wz (Z.shiftr (S + 8) 3 + SHB))
                   (wz (fst (syncsearch_loop (bz8 d) (is_have s) 0)))
                   (wz S) x19 x20 x21 x22 x23 x24 x25 (wz SHB) x27 y28 y29 y30 y31)
              F (wz ISY_G) fc None m (seg_rom asegs))
    (MS (mkR x1 sp' gp tp x5 x6 x7 x8 x9 x10 (wz (S + 8)) (wz (As + 156)) x13 x14 x15 (wz (Z.shiftr (S + 8) 3 + SHB)) x17
             (wz S) x19 x20 x21 x22 x23 x24 x25 (wz SHB) x27 x28 x29 x30 x31)
        F (wz ISY_E) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LAY HR EAI AIR NI0 NIH BY ACC MI HA IN CELLS ZS GA.
  unfold ISY_E in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  assert (AI0 : 0 <= ai) by lia.
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* srl a5,s2,3 ; add a5,a5,s10 ; lbu a3,0(a5) (strm's shadow) ; bnez a3 *)
  zstep. zstep. zstep. zstep. bf.
  (* lb a3,0(a6) (the shadow of strm + 8) ; ld a4,0(s2) (next_in) ; bnez a3 *)
  zstep. zstep. zstep. bf.
  (* srl t1,a2,3 ; add t1,t1,s10 ; lb a3,0(t1) (the shadow of state + 156) ; lwu t2,0(a1) (avail_in) ; bnez a3 *)
  zstep. zstep. zstep. zstep. rewrite (zx32_wz ai) by lia. zstep. bf.
  (* lw a7,0(a2) (have) ; li t0,0 ; beqz t2 (-> G) *)
  zstep. rewrite (sx32_wz (is_have s)) by lia. zstep. zstep. br_cases K.
  - (* avail_in = 0: G with got = have, len = 0 *)
    destruct d as [|c d]; [| exfalso; cbn [length] in EAI; lia].
    change (bz8 []) with (@nil Z). rewrite ssl_nil. cbn [fst snd].
    apply evt_done. do 5 eexists. zreg_eq.
  - (* li a3,3 ; bltu a3,a7 (-> G when have > 3) *)
    zstep. zstep. br_cases K2.
    + rewrite ssl_full by lia. cbn [fst snd].
      apply evt_done. do 5 eexists. zreg_eq.
    + (* li t0,0 ; li t3,0 ; li t4,4 ; the loop *)
      zstep. zstep. zstep.
      eapply evt_mono;
        [ eapply evt_eq;
          [| eapply (isy_s2_loop d) with (p := ni) (idx := 0) (n := ai) (got := is_have s);
             [ rewrite Z.add_0_r; exact BY
             | rewrite Z.add_0_r, <- EAI; exact ACC
             | intros E; rewrite E in EAI; cbn [length] in EAI; lia
             | lia | lia | lia | lia | lia | lia | exact MI ] ];
          zreg_eq
        | intros ms' (x13' & x30' & x31' & ->); do 5 eexists; zreg_eq ].
Qed.

End ISYE.
