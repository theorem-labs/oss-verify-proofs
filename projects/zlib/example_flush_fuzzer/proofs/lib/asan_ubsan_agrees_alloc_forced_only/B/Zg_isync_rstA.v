(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_ubsan_halts_any_exit/U1B/InfB_w7top.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dimgA Z_iimgA Zg_isync_defsA Zg_iresetGA.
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

(** the state at the exit: flags restored, wrap masked, mode TYPE
    (the same definition as F's in A/Zg_isync_rstA.v; model only; here so that no B text imports an A walk) *)
Definition isy_rst_st (s : inflate_state) (fl : Z) : inflate_state :=
  iset_mode (iset_wrap (iset_flags s fl) (Z.land (is_wrap s) (-5))) TYPE.

(** `and a3,a3,-5` on a 64-bit register: the mask is 2^64 - 5 (F's lemma, the same proof) *)
Lemma land_m5 : forall w, 0 <= w < 2^64 -> Z.land w 18446744073709551611 = Z.land w (-5).
Proof.
  intros w H.
  replace (Z.land w (-5)) with (Z.land (Z.land w (Z.ones 64)) (-5)) by (rewrite (land_ones64 w) by lia; reflexivity).
  rewrite <- Z.land_assoc. reflexivity.
Qed.

(** the segment's write set *)
Definition isy_rstWB (L : ilay) : list (Z * Z) := [(il_As L + 8, il_As L + 32); (il_S L, il_S L + 112)].

(** the four frame slots sp + 0 .. 31 as the commit left them *)
Definition isy_slots4r (L : ilay) : list cell :=
  [C8 (wz (il_As L + 28)); C8 (wz (Z.shiftr (il_As L + 8) 3 + SHB)); C8 (wz (il_As L)); C8 (wz (il_As L + 8))].

Lemma isy_wRB : forall (spb : Z) (L : ilay) (s : inflate_state) (ni ai ti no ao to tin tout fl adler : Z) (p1 p2 p3 : list byte) (resv : word)
    (x1 gp tp x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  0 <= fl < 2^31 -> 0 <= is_wrap s < 2^31 -> 0 < is_wbits s < 2^31 ->
  0x7fff7f800000 <= spb -> spb + 144 < 2^63 -> As + 7176 <= spb -> (spb + 144 <= S \/ S + 112 <= spb) ->
  (As + 7176 <= shad As \/ shad As + 897 <= As) -> (S + 112 <= shad As \/ shad As + 897 <= S) ->
  mem_inv bsegs m ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ irgb_priv0 L adler p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> zsh bsegs m As 897 ->
  rw_cells bsegs m spb (isy_slots4r L) ->
  evt bsegs (fun ms => exists (m' : mem),
      munch (isy_rstWB L) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' S (zs_pub ni ai tin no ao tout p1 p2 ++ irgb_priv0 L adler p3 resv)
      /\ zsh bsegs m' S 14 /\ zsh bsegs m' As 897
      /\ rw_cells bsegs m' As (isA_cells haII L (isy_rst_st s fl))
      /\ rw_cells bsegs m' spb (isy_slots4r L)
      /\ exists y9 y10 y12 y13 y15 y18 y20 y24 : word,
         ms = MS (mkR x1 (wz spb) gp tp x5 x6 x7 x8 y9 y10 (wz 0) y12 y13 x14 y15 x16 x17
                      y18 (wz S) y20 (wz SHB) x22 (wz tout) y24 (wz (Z.shiftr (S + 16) 3 + SHB)) (wz tin)
                      (wz (Z.shiftr (As + 28) 3 + SHB)) x28 x29 x30 x31)
                 F (wz ISY_X) fc None m' (seg_rom bsegs))
    (MS (mkR x1 (wz spb) gp tp x5 x6 x7 x8 (wz (Z.shiftr (S + 40) 3 + SHB)) x10 x11 x12 x13 x14 x15 x16 x17
             (wz (S + 16)) (wz S) (wz (S + 40)) (wz SHB) x22 (wz tout) (wz fl) (wz (Z.shiftr (S + 16) 3 + SHB)) (wz tin)
             (wz (Z.shiftr (As + 28) 3 + SHB)) x28 x29 x30 x31)
        F (wz ISY_RST_RA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY FLR WR WBR LOS SPH AsLO SSP SAA SAS MI CELLS ZS GA ZA SL.
  unfold ISY_RST_RA, ISY_X, isy_rstWB, isy_slots4r in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. pose proof (shad_range (il_As L) ltac:(lia)) as SRA. unfold K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (eq_refl : SHB = 2147450880) as ESHB.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 8, il_As L + 32); (il_S L, il_S L + 112)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold zs_pub, irgb_priv0 in CELLS. cbn [app] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* lbu a0,0(s9) ; bnez ; sd s10,0(s2) (total_in := in) *)
  zstep. zstep. bf. lstep.
  (* lbu a0,0(s1) ; bnez ; sd s7,0(s4) (total_out := out) *)
  zstep. zstep. bf. lstep.
  (* lb a0,0(s11) ; mv a2,s3 ; bnez a0 ; ld a5,16(sp) ; sw s8,28(a5) (flags := flags) *)
  zstep. zstep. zstep. bf. zstep. lstep.
  (* add a0,a5,16 ; li a3,-1 ; srl a1,a0,3 ; beq s8,a3 (flags == -1: not taken) *)
  zstep. zstep. zstep. zstep. br_false.
  (* add a3,a1,s5 ; lb a3,0(a3) ; bnez ; lw a3,0(a0) (wrap) ; and a3,a3,-5 ; j *)
  zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_wrap s)) by lia. zstep. zstep.
  (* ld s1,24(sp) ; ld s8,8(sp) ; add a1,a1,s5 ; lb a1,0(a1) ; bnez ; sw a3,16(a5) (wrap &= ~4) *)
  zstep. zstep. zstep. zstep. zstep. bf. lstep.
  (* add s2,a5,68 ; srl s4 ; add s4 ; lb a0,0(s4) ; bnez ; lw a0,0(s2) (wbits) ; bnez a0 (taken: wbits <> 0) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep. rewrite (sx32_wz (is_wbits s)) by lia. zstep. br_true.
  (* lb a0,0(s8) ; bnez ; li a1,0 ; lui a0,4 ; add a0,a0,-193 ; sw a0,0(s1) (mode := TYPE) *)
  zstep. zstep. bf. zstep. zstep. zstep. lstep.
  rewrite (land_m5 (is_wrap s)) in GA by lia.
  apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
  split; [unfold zs_pub, irgb_priv0; cbn [app]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
  split; [exact ZS|]. split; [exact ZA|].
  split; [unfold isA_cells, isy_rst_st; exact GA|].
  split; [exact SL|].
  do 8 eexists. zreg_eq.
Qed.
