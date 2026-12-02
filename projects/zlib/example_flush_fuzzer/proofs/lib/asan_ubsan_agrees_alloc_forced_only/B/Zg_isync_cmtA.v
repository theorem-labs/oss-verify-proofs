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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateSync RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_bkit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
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

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

(* the UBSan null-ness guard `snez r1,p ; seqz r2,q ; xor r1,r1,r2 ; beqz r1, trap` for two non-null pointers is
   B/Z_bkit's xor_guard *)

(** the four frame slots sp + 0 .. 31 that this segment writes, before any store *)
Definition isy_slots4 (j0 j8 j16 j24 : list byte) : list cell := [CB 8 j0; CB 8 j8; CB 8 j16; CB 8 j24].

(** the segment's write set *)
Definition isy_cmtW (L : ilay) (spb : Z) : list (Z * Z) :=
  [(il_As L + 156, il_As L + 160); (il_S L, il_S L + 24); (spb, spb + 32)].

Lemma isy_wG : forall (spb : Z) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler len got : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (j0 j8 j16 j24 : list byte)
    (x1 gp tp x7 x8 x9 x13 x18 x19 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  0 <= len <= ai -> 0 <= ai < 2^31 -> 0 <= got <= 4 -> 0 < ni -> ni + ai < 2^47 -> 0 <= ti -> ti + ai < 2^63 ->
  - 2^31 <= is_flags s < 2^31 -> 0 <= to < 2^64 ->
  0x7fff7f800000 <= spb -> spb + 144 < 2^63 -> As + 7176 <= spb -> (spb + 144 <= S \/ S + 112 <= spb) ->
  (As + 7176 <= shad As \/ shad As + 897 <= As) -> (S + 112 <= shad As \/ shad As + 897 <= S) ->
  mem_inv bsegs m ->
  rw_cells bsegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh bsegs m S 14 ->
  rw_cells bsegs m As (isA_cells haII L s) -> zsh bsegs m As 897 ->
  rw_cells bsegs m spb (isy_slots4 j0 j8 j16 j24) ->
  evt bsegs (fun ms => exists (m' : mem),
      munch (isy_cmtW L spb) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' S (zs_pub (ni + len) (ai - len) (ti + len) no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)
      /\ zsh bsegs m' S 14 /\ zsh bsegs m' As 897
      /\ rw_cells bsegs m' As (isA_cells haII L (iset_have s got))
      /\ ((got = 4
           /\ rw_cells bsegs m' spb [C8 (wz (As + 28)); C8 x23; C8 (wz As); C8 x19]
           /\ exists y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word,
              ms = MS (mkR (wz ISY_RST_RA) (wz spb) gp tp y5 y6 y7 x8 (wz (Z.shiftr (S + 40) 3 + SHB)) (wz S) y11 y12 y13 y14 y15 y16 y17
                           (wz (S + 16)) (wz S) (wz (S + 40)) (wz SHB) x22 (wz to) (wz (is_flags s))
                           (wz (Z.shiftr (S + 16) 3 + SHB)) (wz (ti + len)) (wz (Z.shiftr (As + 28) 3 + SHB)) x28 x29 x30 x31)
                      F (wz ISY_IRESET) fc None m' (seg_rom bsegs))
          \/ (got <> 4
           /\ rw_cells bsegs m' spb (isy_slots4 j0 j8 j16 j24)
           /\ exists y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y25 y26 : word,
              ms = MS (mkR x1 (wz spb) gp tp y5 y6 y7 x8 x9 (wz S) (wz (-3)) y12 y13 y14 y15 y16 y17
                           y18 x19 (wz As) (wz SHB) x22 x23 x24 y25 y26 x27 x28 x29 x30 x31)
                      F (wz ISY_X) fc None m' (seg_rom bsegs))))
    (MS (mkR x1 (wz spb) gp tp (wz (Z.shiftr (As + 156) 3 + SHB)) (wz len) x7 x8 x9 (wz S) (wz (S + 8)) (wz (As + 156)) x13
             (wz (Z.shiftr (S + 8) 3 + SHB)) (wz (Z.shiftr S 3 + SHB)) (wz ni) (wz got)
             x18 x19 (wz As) (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_G) fc None m (seg_rom bsegs)).
Proof.
  intros until m. cbv zeta. intros LAY LR AIR GR NI0 NIH TI0 TIH FLR TOR LOS SPH AsLO SSP SAA SAS MI CELLS ZS GA ZA SL.
  unfold ISY_G, ISY_X, ISY_RST_RA, ISY_IRESET, isy_slots4, isy_cmtW in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. pose proof (shad_range (il_As L) ltac:(lia)) as SRA. unfold K_HIGH_SHADOW_hi in SR, SRA.
  pose proof (eq_refl : SHB = 2147450880) as ESHB.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 156, il_As L + 160); (il_S L, il_S L + 24); (spb, spb + 32)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* lb a3,0(t0) ; bnez a3 ; sw a7,0(a2) (have := got) *)
  zstep. zstep. bf. lstep.
  (* lb a2,0(a4) ; bnez a2 ; lw a2,0(a1) (avail_in) *)
  zstep. zstep. bf. zstep. rewrite (sx32_wz ai) by lia.
  (* sll a3,t1,32 ; srl s10,a3,32 ; subw a3,a2,t1 ; add a2,a6,s10 ; sw a3,0(a1) (avail_in -= len) *)
  zstep. zstep. rewrite (land32_id len) by lia.
  zstep. rewrite (bv_swrap32_id (ai - len)) by lia. zstep. lstep.
  (* bltu a2,a6 (UBSan: next_in + len does not wrap) *)
  zstep. br_false.
  (* snez a1,a6 ; seqz a3,a2 ; xor a1,a1,a3 ; beqz a1 (UBSan: both pointers are not NULL) *)
  zstep. zstep. zstep. rewrite ?unsigned_lit by lia. rewrite xor_guard by lia. zstep. bf.
  (* lbu a1,0(a5) ; bnez a1 ; sd a2,0(a0) (next_in += len) *)
  zstep. zstep. bf. lstep.
  (* add s2,a0,16 ; srl s9,s2,3 ; add s9,s9,s5 ; lbu a1,0(s9) ; bnez a1 ; ld a1,0(s2) (total_in) *)
  zstep. zstep. zstep. zstep. zstep. bf. zstep.
  (* sext.w a7,a7 ; add s10,a1,s10 ; li a1,4 ; sd s10,0(s2) (total_in += len) *)
  zstep. replace (got + 0) with got by lia. rewrite (bv_swrap32_id got) by lia.
  zstep. zstep. lstep.
  (* bne a7,a1 (-> 0xa4d74 when have <> 4) *)
  zstep. br_cases K.
  - (* have <> 4: li a1,-3 ; j X *)
    zstep. zstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold zs_pub, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|]. split; [exact ZA|].
    split; [unfold isA_cells; ired; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
    right. split; [lia|]. split; [exact SL|]. do 12 eexists. zreg_eq.
  - (* have = 4 *)
    (* add a3,s4,28 ; srl s11,a3,3 ; add s11,s11,s5 ; lb a1,0(s11) ; bnez a1 *)
    zstep. zstep. zstep. zstep. zstep. bf.
    (* sd s7,8(sp) ; sd s4,16(sp) ; sd s3,24(sp) *)
    lstep. lstep. lstep.
    (* add s4,a0,40 ; srl s1,s4,3 ; add s1,s1,s5 ; lbu a1,0(s1) ; bnez a1 *)
    zstep. zstep. zstep. zstep. zstep. bf.
    (* sd a3,0(sp) ; lw s8,0(a3) (flags) ; ld s7,40(a0) (total_out) ; mv s3,a0 ; jal inflateReset *)
    lstep. zstep. rewrite (sx32_wz (is_flags s)) by lia. zstep. zstep. zstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold zs_pub, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|]. split; [exact ZA|].
    split; [unfold isA_cells; ired; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
    left. split; [lia|]. split; [exact SL|]. do 10 eexists. zreg_eq.
Qed.
