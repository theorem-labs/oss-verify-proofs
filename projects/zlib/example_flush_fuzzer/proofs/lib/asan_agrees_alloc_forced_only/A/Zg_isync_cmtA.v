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
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA.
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

(** the nine frame slots 24 .. 88 that this segment writes, before any store *)
Definition isy_slots9 (j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte) : list cell :=
  [CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80; CB 8 j88].

(** the segment's write set *)
Definition isy_cmtW (L : ilay) (spb : Z) : list (Z * Z) :=
  [(il_As L + 156, il_As L + 160); (il_S L, il_S L + 24); (spb + 24, spb + 96)].

Section ISYG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma isy_wG : forall (lo spb f : Z) (k : nat) (L : ilay) (s : inflate_state) (ni ai ti no ao to msg adler len got : Z) (p1 p2 p3 : list byte) (dt resv : word)
    (j24 j32 j40 j48 j56 j64 j72 j80 j88 : list byte)
    (x1 sp' gp tp x7 x8 x10 x11 x13 x19 x20 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  ilay_okA haII L s ->
  0 <= len <= ai -> 0 <= ai < 2^31 -> 0 <= got <= 4 -> 0 < ni -> ni + ai < 2^47 -> 0 <= ti -> ti + ai < 2^63 ->
  - 2^31 <= is_flags s < 2^31 ->
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 240 < 2^47 -> S + 112 <= lo -> As + 7176 <= lo ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  In (f, k) (rt_frames RT Σ) -> f <= S -> S + 112 <= f + fs_size k - 8 ->
  rw_cells asegs m S (zs_pub ni ai ti no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv) -> zsh asegs m S 14 ->
  rw_cells asegs m As (isA_cells haII L s) ->
  rw_cells asegs m (spb + 24) (isy_slots9 j24 j32 j40 j48 j56 j64 j72 j80 j88) ->
  evt asegs (fun ms => exists (m' : mem),
      munch (isy_cmtW L spb) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' S (zs_pub (ni + len) (ai - len) (ti + len) no ao to p1 p2 ++ izs_priv_cells haII L msg adler dt p3 resv)
      /\ zsh asegs m' S 14
      /\ rw_cells asegs m' As (isA_cells haII L (iset_have s got))
      /\ ((got = 4
           /\ rw_cells asegs m' (spb + 24)
                [C8 (wz (As + 28)); C8 (wz to); C8 (wz (S + 40)); C8 (wz (is_flags s)); C8 (wz (Z.shiftr (As + 28) 3 + SHB));
                 C8 x23; C8 x1; C8 x10; C8 (wz As)]
           /\ exists y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word,
              ms = MS (mkR (wz ISY_RST_RA) sp' gp tp y5 y6 y7 x8 (wz spb) (wz S) y11 y12 y13 y14 y15 y16 y17
                           (wz S) x19 (wz (Z.shiftr (S + 16) 3 + SHB)) (wz (S + 16)) (wz (ti + len)) (wz (Z.shiftr (S + 40) 3 + SHB))
                           x24 x25 (wz SHB) x27 y28 y29 y30 y31)
                      F (wz ISY_IRESET) fc None m' (seg_rom asegs))
          \/ (got <> 4
           /\ rw_cells asegs m' (spb + 24) [CB 8 j24; CB 8 j32; CB 8 j40; CB 8 j48; CB 8 j56; CB 8 j64; CB 8 j72; CB 8 j80; C8 (wz As)]
           /\ exists y5 y6 y7 y12 y13 y14 y15 y16 y17 y20 y21 y22 y28 y29 y30 y31 : word,
              ms = MS (mkR x1 sp' gp tp y5 y6 y7 x8 (wz spb) x10 (wz (-3)) y12 y13 y14 y15 y16 y17
                           (wz S) x19 y20 y21 y22 x23 x24 x25 (wz SHB) x27 y28 y29 y30 y31)
                      F (wz ISY_X) fc None m' (seg_rom asegs))))
    (MS (mkR x1 sp' gp tp (wz len) (wz (Z.shiftr (As + 156) 3 + SHB)) x7 x8 (wz spb) x10 x11 (wz (As + 156)) x13 (wz ni)
             (wz (Z.shiftr S 3 + SHB)) (wz (Z.shiftr (S + 8) 3 + SHB)) (wz got)
             (wz S) x19 x20 (wz As) x22 x23 x24 x25 (wz SHB) x27 x28 x29 x30 x31)
        F (wz ISY_G) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LAY LR AIR GR NI0 NIH TI0 TIH FLR LOS LOB SPH SLO AsLO MI HA LOW IN INf fS Sf CELLS ZS GA SL.
  unfold ISY_G, isy_slots9, isy_cmtW in *.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 156, il_As L + 160); (il_S L, il_S L + 24); (spb + 24, spb + 96)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 156, il_As L + 160); (il_S L, il_S L + 24); (spb + 24, spb + 96)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, k; split; [exact INf| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold zs_pub, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  (* lb a3,0(t1) ; bnez a3 ; sw a7,0(a2) (have := got) *)
  zstep. zstep. bf. lstep.
  (* lb a2,0(a6) ; bnez a2 ; sd s5,88(s1) ; lw a1,8(s2) ; subw a1,a1,t0 ; sw a1,8(s2) (avail_in -= len) *)
  zstep. zstep. bf. lstep. zstep. rewrite (sx32_wz ai) by lia. zstep. rewrite (bv_swrap32_id (ai - len)) by lia. lstep.
  (* lbu a1,0(a5) ; bnez a1 *)
  zstep. zstep. bf.
  (* sll t0,t0,32 ; add s5,s2,16 ; srl s6,t0,32 ; srl s4,s5,3 ; add a4,a4,s6 ; sd a4,0(s2) (next_in += len) *)
  zstep. zstep. zstep. rewrite (land32_id len) by lia. zstep. zstep. lstep.
  (* add s4,s4,s10 ; lbu a1,0(s4) ; bnez a1 ; ld a1,0(s5) ; sext.w a7,a7 ; add s6,a1,s6 ; li a1,4 ; sd s6,0(s5) (total_in += len) *)
  zstep. zstep. zstep. bf. zstep. zstep. replace (got + 0) with got by lia. rewrite (bv_swrap32_id got) by lia.
  zstep. zstep. lstep.
  (* bne a7,a1 (-> 0xa26d8 when have <> 4) *)
  zstep. br_cases K.
  - (* have <> 4: li a1,-3 ; j X *)
    zstep. zstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold zs_pub, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|].
    split; [unfold isA_cells; ired; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
    right. split; [lia|]. split; [exact SL|]. do 16 eexists. zreg_eq.
  - (* have = 4 *)
    (* sd s7,64(s1) ; ld a1,88(s1) ; add a3,a1,28 ; srl a1,a3,3 ; add a1,a1,s10 ; sd a1,56(s1) ; lb a1,0(a1) ; bnez a1 *)
    lstep. zstep. zstep. zstep. zstep. lstep. zstep. zstep. bf.
    (* sd ra,72(s1) ; sd a0,80(s1) ; add a0,s2,40 ; sd a0,40(s1) ; srl s7,a0,3 ; add s7,s7,s10 ; lbu a0,0(s7) ; bnez a0 *)
    lstep. lstep. zstep. lstep. zstep. zstep. zstep. zstep. bf.
    (* sd a3,24(s1) ; lw a0,0(a3) (flags) ; sd a0,48(s1) ; ld a0,40(s2) (total_out) ; sd a0,32(s1) ; mv a0,s2 ; jal inflateReset *)
    lstep. zstep. rewrite (sx32_wz (is_flags s)) by lia. lstep. zstep. lstep. zstep. zstep.
    apply evt_done. eexists. split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold zs_pub, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|].
    split; [unfold isA_cells; ired; cbn [Z_irep.win_addr ZG_irep.cp_addr]; exact GA|].
    left. split; [lia|]. split; [exact SL|]. do 14 eexists. zreg_eq.
Qed.

End ISYG.
