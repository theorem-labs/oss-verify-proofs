(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/U1B/InfB_w7top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr ZBridge.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA Zg_isync_s2A.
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

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

Lemma isy_wE : forall (L : ilay) (s : inflate_state) (d : list byte) (ni ai ti no ao to msg adler : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (x1 sp gp tp x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  0 <= is_have s < 2^31 -> 0 <= ai < 2^31 -> 0 < ni -> ni + ai < 2^47 ->
  Z.of_nat (length d) = ai -> bytes_at bsegs m ni d -> acc bsegs m ni ai ->
  mem_inv bsegs m ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> zsh bsegs m As 897 ->
  evt bsegs (fun ms => exists (y7 y9 y13 y28 y29 y30 y31 : word),
      ms = MS (mkR x1 sp gp tp (wz (Z.shiftr (As + 156) 3 + SHB)) (wz (snd (syncsearch_loop (bz8 d) (is_have s) 0))) y7 x8 y9
                   (wz S) (wz (S + 8)) (wz (As + 156)) y13
                   (wz (Z.shiftr (S + 8) 3 + SHB)) (wz (Z.shiftr S 3 + SHB)) (wz ni) (wz (fst (syncsearch_loop (bz8 d) (is_have s) 0)))
                   x18 x19 (wz As) (wz SHB) x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (wz ISY_G) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp gp tp x5 x6 x7 x8 x9 (wz S) (wz (S + 8)) x12 x13 (wz (Z.shiftr (S + 8) 3 + SHB)) x15 x16 x17
             x18 x19 (wz As) (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_E) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY HVR AIR NI0 NIH LEN BY ACC MI CELLS ZS GA ZA.
  unfold ISY_E, ISY_G in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* srl a5,a0,3 ; add a5,a5,s5 ; lbu a2,0(a5) ; bnez a2 *)
  zstep. zstep. zstep. zstep. bf.
  (* lb a2,0(a4) ; ld a6,0(a0) (next_in) ; bnez a2 *)
  zstep. zstep. zstep. bf.
  (* add a2,s4,156 ; srl t0,a2,3 ; add t0,t0,s5 ; lb a3,0(t0) ; lwu t2,0(a1) (avail_in) ; bnez a3 ; lw a7,0(a2) (have) *)
  zstep. zstep. zstep. zstep. zstep. rewrite (zx32_wz ai) by lia. zstep. bf. zstep. rewrite (sx32_wz (is_have s)) by lia.
  (* beqz t2 (-> 0xa4c5c when avail_in = 0) *)
  zstep. br_cases KA.
  { (* avail_in = 0: li t1,0 *)
    zstep.
    assert (ESL : syncsearch_loop (bz8 d) (is_have s) 0 = (is_have s, 0)).
    { destruct d as [|c0 d0]; [reflexivity| cbn [length] in LEN; lia]. }
    rewrite ESL. cbn [fst snd].
    apply evt_done. do 7 eexists. zreg_eq. }
  (* li a3,4 ; bgeu a7,a3 (-> 0xa4c5c when have >= 4) *)
  zstep. zstep. br_cases KH.
  { (* have >= 4: li t1,0 *)
    zstep.
    rewrite (ssl_full (bz8 d) (is_have s) 0) by lia. cbn [fst snd].
    apply evt_done. do 7 eexists. zreg_eq. }
  (* beqz a6 (UBSan: next_in is not NULL) ; li t1,0 ; li t3,0 ; not t4,a6 ; li t5,4 *)
  zstep. br_false. zstep. zstep. zstep. rewrite ?unsigned_lit by lia. rewrite (zb_lxor_ones ni) by lia. zstep.
  eapply evt_mono;
  [ eapply evt_eq;
    [| eapply (isy_s2_loop d) with (p := ni) (idx := 0) (n := ai) (got := is_have s) (q := 18446744073709551615 - ni);
       [ rewrite Z.add_0_r; exact BY
       | rewrite Z.add_0_r, LEN; exact ACC
       | intros ->; cbn [length] in LEN; lia
       | lia | lia | lia | lia | lia | lia | lia | exact MI ] ];
    zreg_eq
  | intros ms' (x9' & x13' & x31' & ->); do 7 eexists;
    first [ zreg_eq | unfold mkR; repeat f_equal ] ].
Qed.
