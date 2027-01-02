(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2026-11: made from lib/ubsan_halts_any_exit/U/Zg_dend2.v of this fuzz target, with its module paths and module names changed; 208 of its 229 lines of code are new or changed and 317 lines of the source are left out. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments are brought up to
   date. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_bkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib Require Import asan_ubsan_halts_any_exit.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit, ?signed_wz in K by lia; [clear K | exfalso; lia].
Ltac pg := match goal with |- ?g => idtac g end.

Definition ZA_DRESETKEEP : Z := 0x87638.
Definition ZA_DRESET : Z := 0x86550.

Definition ZA_RK_STACK : Z := 64 + RT_STACK.
Definition ZA_DR_STACK : Z := 112 + RT_STACK.

(* 1.4: lw's sign extension keeps the low 32 bits *)
Lemma sx32_wz_mod32 : forall m, bv_unsigned (sx32 (wz m)) mod 4294967296 = m mod 4294967296.
Proof.
  intros m. unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_half_modulus, bv_wrap, bv_modulus.
  cbn [Z.of_N]. change (2 ^ 64) with 18446744073709551616. change (2 ^ 32 / 2) with 2147483648.
  change (2 ^ 32) with 4294967296.
  rewrite <- (Znumtheory.Zmod_div_mod 4294967296 18446744073709551616) by (try lia; exists 4294967296; reflexivity).
  rewrite Zminus_mod_idemp_l.
  replace (m mod 18446744073709551616 + 2147483648 - 2147483648) with (m mod 18446744073709551616) by lia.
  symmetry. apply Znumtheory.Zmod_div_mod; [lia | lia | exists 4294967296; reflexivity].
Qed.

Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

Definition zs_rawA (As ni ai ti no ao to : Z) (p1 p2 : list byte) (msg : word) (dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 msg; C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition rkA_saved (s2 s1 s0 ra : word) : list cell := [C8 s2; C8 s1; C8 s0; C8 ra].

Definition rk_W (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE)].

Section RK.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (s : deflate_state) (lo sp : Z).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (msg dt : word) (p3 : list byte) (adl resv : word).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 208 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis AM : forall m', munch (rk_W L lo sp) me m' -> wmono bsegs me m' -> ART RT Σ m'.

Hypothesis CHK : deflateStateCheck s = false.
Hypothesis WR : 0 <= ds_wrap s <= 1.
Hypothesis LV9 : 0 <= ds_level s <= 9.

Lemma RK_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma rk_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  DSTi haI bsegs me L s -> rw_cells bsegs me S (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) -> zsh bsegs me S 14 ->
  evt bsegs (fun ms => exists (m3 : mem) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word) F' fc',
      ms = MS (mkR (wz 0x8791c) (wz (sp + -32)) gp tp x5 x6 x7 (wz (dl_As L)) (wz SHB) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F' (wz ZA_TR_INIT) fc' None m3 (seg_rom bsegs)
      /\ munch (rk_W L lo sp) me m3 /\ wmono bsegs me m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo (sp + -32)
      /\ rw_cells bsegs m3 (sp + -32) (rkA_saved s2 s1 s0 ra)
      /\ rw_cells bsegs m3 S (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv) /\ zsh bsegs m3 S 14
      /\ DSTi haI bsegs m3 L (set_gzhead (RK0 s) 0)
      /\ bv_unsigned x18 mod 2^32 = (if ds_level (RK0 s) =? 0 then ds_matches (RK0 s) else 0) mod 2^32)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DRESETKEEP) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM CHK WR LV9.
  intros until fc. intros STK MI CC ST ZS ZSH. unfold ZA_DRESETKEEP, rkA_saved, ZA_TR_INIT. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RK_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU32 : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
  assert (STR : 0 <= ds_status s < 2^31) by lia.
  pose proof (munch_refl (rk_W L lo sp) me) as MU. pose proof (wmono_refl bsegs me) as WM. unfold rk_W in MU, AM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me) as MUf.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS.
  open_DST ST. open_A GA. pose proof GD as GD0.
  (* the D cells of zlib 1.4 have five byte lists *)
  destruct GD0 as (hD0 & hD1 & hD2 & hD3 & hD4 & GD0). unfold dsD_cells in GD0.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 32%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 32 _ [] [8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 5 zstep.

  zstep. zstep. brF. zstep. al8 (dl_S L). gF.

  zstep. zstep. clear G1. zstep.

  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. al8 (dl_As L). gF.
  ck3. sl. zstep. zstep. brF.

  zstep. ck3. sl. zs.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut bsegs (fun ms' => exists x15' x16' : word,
      ms' = MS (mkR ra (wz (sp + -32)) gp tp t0 t1 t2 s0 (wz SHB) (wz (dl_S L)) (wz (-2)) (wz (dl_S L + 56)) (wz (ds_status s))
                    (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) x15' x16' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x87714) fc None mm (seg_rom bsegs))) end.
  { destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
  intros ms' (x15' & x16' & ->).

  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zs.

  zstep. sl. zstep. gF. zstep. al8 (dl_As L). gF.

  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. ck3. sl. zs.
  zstep. zstep. zs.

  zstep. zstep. sl. zs.
  zstep. brT. zs. zstep. zstep. zstep. brF. zstep. zstep.
  ck3. sl. zstep. zstep. zs.
  zstep. brT. zstep. zstep. zstep. zstep.

  call (adler32_null_specA (sp + -32) lo 0 0).
  1:{ assumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ assumption. }

  zstep. ck3. sl. zs.
  (* 1.4 (0x87890..): last_flush := -2 through a1, gzhead := 0 (0x878c0), the level read (0x878d8): level 0 keeps
     matches in s2 (0x87918), any other level sets s2 := 0 (0x878e0); then a0 := s and _tr_init's call (0x87920) *)
  zstep. ck3. sl. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep.
  let K := fresh "K" in if_cases K; cbv_concl_iota;
    [ zstep; zstep; zstep; ck3; sl; zstep; zstep; zstep
    | repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 0x94324) _ _ _ _) => fail | _ => zstep end) ].
  all: tr_groupsA MUf.
  all: apply evt_done. all: eexists. all: do 17 eexists.
  all: split; [reflexivity|]. all: split; [exact MU|]. all: split; [exact WM|]. all: split; [assumption|].
  all: split; [assumption|]. all: split; [exact FR|].
  all: split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|]. all: split; [assumption|].
  all: split; [| shelve].
  all: constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
               | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lens LENS | exact LAY0 ].
  all: do 5 eexists. all: unfold dsA_cells, RK0. all: dsred. all: try (unfold set_gzhead; cbn [ds_gzhead]; dsred).
  all: replace (ds_wrap s =? 2) with false by (symmetry; apply Z.eqb_neq; lia). all: unfold INIT_STATE.
  all: close_cells GA.
  Unshelve. all: unfold RK0; dsred.
  all: first
    [ destruct (Z.eqb_spec (ds_level s) 0) as [E|E];
        [ rewrite E in K; vm_compute in K; discriminate K | vm_compute; reflexivity ]
    | assert (LVc : ds_level s = 0 \/ ds_level s = 1 \/ ds_level s = 2 \/ ds_level s = 3 \/ ds_level s = 4
                    \/ ds_level s = 5 \/ ds_level s = 6 \/ ds_level s = 7 \/ ds_level s = 8 \/ ds_level s = 9) by lia;
      destruct LVc as [E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]; rewrite E in K |- *;
        [ exact (sx32_wz_mod32 (ds_matches s)) | vm_compute in K; discriminate K .. ] ].
Qed.

(** 1.4: from _tr_init's
    return (0x87924) to the merge 0x879dc: matches := s2 (0x87940), block_start := (u32) strstart (0x87974),
    lookahead := 0 (0x87988), prev_length := 2 (0x879a8), match_length := 2 (0x879bc), match_available := 0
    (0x879d8), a1 := 0 (0x879d4) *)
Lemma rk_w2 : forall (t : deflate_state) (mt : Z) (w18 : word) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (m : mem),
  mem_inv bsegs m -> (forall m', munch (rk_W L lo sp) m m' -> wmono bsegs m m' -> ART RT Σ m') -> stk bsegs m lo (sp + -32) ->
  DST haI bsegs m L t -> bv_unsigned w18 mod 2^32 = mt mod 2^32 ->
  evt bsegs (fun ms => exists (m3 : mem) (x10' x12' : word),
      ms = MS (mkR (wz 0x8791c) (wz (sp + -32)) gp tp x5 x6 x7 (wz (dl_As L)) (wz SHB) x10' (wz 0) x12' x13 x14 x15 x16 x17 w18
                   s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (wz 0x879d4) fc None m3 (seg_rom bsegs)
      /\ munch (rk_W L lo sp) m m3 /\ munch [(lo, sp + -32); (dl_As L, dl_As L + 5968)] m m3 /\ wmono bsegs m m3
      /\ mem_inv bsegs m3 /\ stk bsegs m3 lo (sp + -32)
      /\ DST haI bsegs m3 L (set_matches (set_prev_length (set_lookahead (set_match_available (set_match_length
                                 (set_block_start t (ds_strstart t mod 2 ^ 32)) 2) 0) 0) 2) mt))
    (MS (mkR (wz 0x8791c) (wz (sp + -32)) gp tp x5 x6 x7 (wz (dl_As L)) (wz SHB) x10 x11 x12 x13 x14 x15 x16 x17 w18
             s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
        F (wz 0x8791c) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV.
  clear AM. intros until m. intros MI AM2 STK ST MT. pose proof RK_INs as INs.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_As L) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (munch_refl (rk_W L lo sp) m) as MU. pose proof (wmono_refl bsegs m) as WM. unfold rk_W in MU, AM2.
  pose proof (munch_refl [(lo, sp + -32); (dl_As L, dl_As L + 5968)] m) as MUa.
  pose proof (munch_refl [(lo, sp + -32); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m) as MUt.
  assert (EU32 : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA. destruct GD as (hD0 & hD1 & hD2 & hD3 & hD4 & GD). unfold dsD_cells in GD.
  zhide.
  zstep. zstep. zstep. ck3. sl. zs.
  zstep. ck3. sl.
  zstep. ck3. sl.
  zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zs.
  apply evt_done. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact MUa|]. split; [exact WM|].
  split; [assumption|]. split; [assumption|].
  tr_groupsA MUt.
  constructor; [ do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB | exact GC
               | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD
               | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
               | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lens LENS | exact LAY0 ].
  all: unfold zx32; f_equal; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N];
       change 4294967296 with (2^32); symmetry; apply Znumtheory.Zmod_div_mod; [lia| lia| exists (2^32); reflexivity].
Qed.

(* 1.4: the epilogue from the merge 0x879dc (a0 := a1, the result; then the frame), with a1 = 0 *)
Lemma rk_w3 : forall (x1 x5 x6 x7 x8 x9 x10 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 ra : word) F fc (m4 : mem),
  mem_inv bsegs m4 -> rw_cells bsegs m4 (sp + -32) (rkA_saved s2 s1 s0 ra) -> stk bsegs m4 lo (sp + -32) ->
  evt bsegs (fun ms => exists (a1 a2 a3 a4 a5 a6 a7 : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (ret_pc ra) fc None m4 (seg_rom bsegs)
      /\ stk bsegs m4 lo sp)
    (MS (mkR x1 (wz (sp + -32)) gp tp x5 x6 x7 x8 x9 x10 (wz 0) x12 x13 x14 x15 x16 x17 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
        F (wz 0x879d4) fc None m4 (seg_rom bsegs)).
Proof using LO LOS SPH.
  clear AM LV LOW BEL CHK WR LV9. intros until m4. intros MI FR STK. unfold rkA_saved in *. subst S.
  assert (EU32 : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  do 6 zstep. release_frame FR STK sp. zstep.
  apply evt_done. do 7 eexists. split; [reflexivity| exact STK].
Qed.
End W.
End RK.
