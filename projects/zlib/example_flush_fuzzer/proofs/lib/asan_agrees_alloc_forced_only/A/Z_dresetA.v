(* reloc-zl14c f8aa2cf8b769b5cdb4fb3c6dce3a2388 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit.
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

Definition ZA_DRESETKEEP : Z := 0x872a0.
Definition ZA_DRESET : Z := 0x861f4.

Definition ZA_RK_STACK : Z := 64 + RT_STACK.
Definition ZA_DR_STACK : Z := 112 + RT_STACK.

Lemma state_check_cases : forall d, deflateStateCheck d = false ->
  let st := ds_status d in st = 42 \/ st = 57 \/ st = 69 \/ st = 73 \/ st = 91 \/ st = 103 \/ st = 113 \/ st = 666.
Proof.
  intros d H. unfold deflateStateCheck in H. apply negb_false_iff in H. cbv zeta.
  unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE, FINISH_STATE in H.
  repeat (apply orb_true_iff in H; destruct H as [H|H]); apply Z.eqb_eq in H; lia.
Qed.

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

Lemma le4_eq_mod32 : forall (w : word) mt, bv_unsigned w mod 2^32 = mt mod 2^32 -> le4 w = le4 (wz mt).
Proof.
  intros w mt H. unfold le4.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned w) 32) by lia.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned (wz mt)) 32) by lia.
  rewrite H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite <- (Znumtheory.Zmod_div_mod (2 ^ 32) (2 ^ 64)) by (try lia; exists (2 ^ 32); reflexivity). reflexivity.
Qed.

Definition zs_rawA (As ni ai ti no ao to : Z) (p1 p2 : list byte) (msg : word) (dt : word) (p3 : list byte) (adl resv : word) : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 msg; C8 (wz As); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 dt; CB 4 p3; C8 adl; C8 resv].

Definition rkA_saved (s4 s3 s2 s1 s0 ra : word) : list cell := [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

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
Hypothesis AM : forall m', munch (rk_W L lo sp) me m' -> wmono asegs me m' -> ART RT Σ m'.

Hypothesis CHK : deflateStateCheck s = false.
Hypothesis WR : 0 <= ds_wrap s <= 1.
Hypothesis LV9 : 0 <= ds_level s <= 9.

Lemma RK_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma rk_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  DSTi haI asegs me L s -> rw_cells asegs me S (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) -> zsh asegs me S 14 ->
  evt asegs (fun ms => exists (m1 : mem) (x13 x14 : word),
      ms = MS (mkR (wz 0x873a8) (wz (sp + -48)) gp tp t0 t1 t2 (wz (S + 56)) (wz (S + 88)) (wz (S + 40)) (wz 0) (wz 16) x13 x14 a5 a6 a7
                   (wz SHB) (wz S) (wz (Z.shiftr (S + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ munch (rk_W L lo sp) me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -48)
      /\ rw_cells asegs m1 (sp + -48) (rkA_saved s4 s3 s2 s1 s0 ra)
      /\ rw_cells asegs m1 S (zs_rawA (dl_As L) ni ai 0 no ao to p1 p2 msg dt p3 adl resv) /\ zsh asegs m1 S 14
      /\ DSTi haI asegs m1 L s)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DRESETKEEP) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM CHK WR.
  intros until fc. intros STK MI CC ST ZS ZSH. unfold ZA_DRESETKEEP, rkA_saved, e_asan_memset. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RK_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
  assert (STR : 0 <= ds_status s < 2^31) by lia.
  pose proof (munch_refl (rk_W L lo sp) me) as MU. pose proof (wmono_refl asegs me) as WM. unfold rk_W in MU, AM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112)] me) as MUf.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS.
  pose proof ST as ST'. destruct (st_A _ _ _ _ _ _ ST') as (h1 & h2 & h3 & h4 & h5 & GA). clear ST'. unfold dsA_cells in GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 48%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 7 zstep.
  zstep. zstep. zstep. brF.
  zstep. zstep. clear G1. zstep.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zs.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply (evt_cut asegs (fun ms' => exists x13' x14' : word,
      ms' = MS (mkR ra (wz (sp + -48)) gp tp t0 t1 t2 (wz (dl_S L + 56)) s1 (wz (-2)) (wz (dl_S L)) (wz (ds_status s))
                    x13' x14' a5 a6 a7 (wz SHB) s3 (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x87378) fc None mm (seg_rom asegs))) end.
  { destruct CS as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_false. do 4 zstep. zstep. if_false. apply evt_done. do 2 eexists. reflexivity.
    - zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply evt_done. do 2 eexists. reflexivity. }
  intros ms' (x13' & x14' & ->).
  zstep. ck3. sl.
  zstep. zs. zstep. zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DSTi haI asegs mm L s) by (apply (DSTi_agree haI asegs me mm L s ST); eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; slia) end.
  apply evt_done. eexists. exists x13', x14'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [exact FR|].
  split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|]. split; [assumption| exact ST1].
Qed.

(* r1: 1.4's tail writes past the first 212 bytes of the state (matches at +5928), so W2 is the whole block *)
Let W2 := [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)].

Definition rkR (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -48)) gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz SHB) (wz S) (wz (Z.shiftr (S + 56) 3 + SHB)) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31.

Lemma rk_w2 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me2 : mem),
  mem_inv asegs me2 -> (forall m', munch W2 me2 m' -> wmono asegs me2 m' -> ART RT Σ m') -> stk asegs me2 lo (sp + -48) ->
  rw_cells asegs me2 S (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) dt p3 adl resv) -> zsh asegs me2 S 14 ->
  DSTi haI asegs me2 L s ->
  evt asegs (fun ms => exists (m3 : mem) (x5' x6' x7' x9' x11' x12' x13' x14' x15' x16' x17' x28' x29' x30' x31' : word) F' fc',
      ms = MS (rkR (wz 0x87540) x5' x6' x7' (wz (dl_As L)) x9' (wz (dl_As L)) x11' x12' x13' x14' x15' x16' x17' x28' x29' x30' x31')
              F' (wz ZA_TR_INIT) fc' None m3 (seg_rom asegs)
      /\ munch W2 me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3 /\ stk asegs m3 lo (sp + -48)
      /\ rw_cells asegs m3 S (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 1) resv) /\ zsh asegs m3 S 14
      /\ DSTi haI asegs m3 L (set_gzhead (RK0 s) 0)
      /\ bv_unsigned x9' mod 2^32 = (if ds_level (RK0 s) =? 0 then ds_matches (RK0 s) else 0) mod 2^32)
    (MS (rkR (wz 0x873a8) x5 x6 x7 (wz (S + 56)) (wz (S + 88)) x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz 0x873a8) fc None me2 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV CHK WR LV9.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  clear AM. intros until me2. intros MI AM2 STK ZS ZSH ST. unfold rkR, ZA_TR_INIT. subst S W2.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (shad_range (dl_As L) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (state_check_cases s CHK) as CS. cbv zeta in CS. assert (STR : 0 <= ds_status s < 2^31) by lia. clear CS.
  pose proof (munch_refl [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] me2) as MU. pose proof (munch_refl [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MUt. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS.
  open_DST ST. open_A GA. pose proof GD as GD0. open_D GD0.
  zhide.
  ck3. sl. zstep. zs.
  zstep. sl. zstep.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. ck3. sl.
  zstep. zstep. zstep. zs.
  zstep. zstep. sl. zs.
  (* wrap 0..1: not negated (0x8742c taken), not 2 (0x87444 not taken): INIT_STATE, adler32(0, NULL, 0) *)
  zstep. brT. zstep. zstep. brF. zstep. zstep.
  zstep. ck3. sl. zstep. zs. zstep. zstep. brT.
  zstep. zstep. zstep.
  call (adler32_null_specA (sp + -48) lo 0 0).
  1:{ assumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  1:{ apply (af_client_consts RT AF Σ). apply AM2; assumption. } 1:{ assumption. }
  (* from 0x87494: strm->adler, last_flush = -2, gzhead := 0 (0x874dc), the level test (0x874f8) *)
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zs.
  zstep. ck3. sl. zs. zstep. ck3. sl. zstep. zstep.
  let K := fresh "K" in if_cases K; cbv_concl_iota;
    [ zstep; zstep; zstep; ck3; sl; zstep; zstep; zstep
    | repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 0x94438) _ _ _ _) => fail | _ => zstep end) ].
  all: tr_groupsA MUt. all: rewrite ?EU48 in *.
  all: apply evt_done. all: eexists. all: do 17 eexists.
  all: split; [reflexivity|]. all: split; [exact MU|]. all: split; [exact WM|]. all: split; [assumption|]. all: split; [assumption|].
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

(** 1.4: from _tr_init's return (0x87540) to the merge 0x875f8: matches := s1, block_start := (u32) strstart,
    lookahead := 0, prev_length := 2, match_length := 2, match_available := 0 *)
Lemma rk_w2_tail : forall (t : deflate_state) (mt : Z) (w9 : word) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (m : mem),
  mem_inv asegs m -> (forall m', munch W2 m m' -> wmono asegs m m' -> ART RT Σ m') -> stk asegs m lo (sp + -48) -> DST haI asegs m L t -> bv_unsigned w9 mod 2^32 = mt mod 2^32 ->
  evt asegs (fun ms => exists (m3 : mem) (x11' x12' : word),
      ms = MS (rkR (wz 0x87540) x5 x6 x7 (wz (dl_As L)) w9 (wz 0) x11' x12' x13 x14 x15 x16 x17 x28 x29 x30 x31)
              F (wz 0x875f8) fc None m3 (seg_rom asegs)
      /\ munch W2 m m3 /\ munch [(lo, sp + -48); (dl_As L, dl_As L + 5968)] m m3 /\ wmono asegs m m3 /\ mem_inv asegs m3 /\ stk asegs m3 lo (sp + -48)
      /\ DST haI asegs m3 L (set_matches (set_prev_length (set_lookahead (set_match_available (set_match_length
                                 (set_block_start t (ds_strstart t mod 2 ^ 32)) 2) 0) 0) 2) mt))
    (MS (rkR (wz 0x87540) x5 x6 x7 (wz (dl_As L)) w9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31)
        F (wz 0x87540) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV.
  clear AM. intros until m. intros MI AM2 STK ST MT. unfold rkR. subst W2. pose proof RK_INs as INs.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_As L) ltac:(lia)) as SRA. unfold SHB, K_HIGH_SHADOW_hi in SRA.
  pose proof (munch_refl [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, sp + -48); (dl_As L, dl_As L + 5968)] m) as MUa.
  pose proof (munch_refl [(lo, sp + -48); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m) as MUt.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA. open_D GD.
  zhide.
  zstep. zstep. zstep. ck3. sl. zs.
  zstep. ck3. sl.
  zstep. ck3. sl.
  zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zs.
  apply evt_done. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact MUa|]. split; [exact WM|]. split; [assumption|]. split; [assumption|].
  tr_groupsA MUt.
  constructor; [ do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB | exact GC
               | exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD
               | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
               | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lens LENS | exact LAY0 ].
  all: unfold zx32; f_equal; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N];
       change 4294967296 with (2^32); symmetry; apply Znumtheory.Zmod_div_mod; [lia| lia| exists (2^32); reflexivity].
Qed.

Lemma rk_w3 : forall (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ra : word) F fc (m4 : mem),
  mem_inv asegs m4 -> rw_cells asegs m4 (sp + -48) (rkA_saved s4 s3 s2 s1 s0 ra) -> stk asegs m4 lo (sp + -48) ->
  evt asegs (fun ms => exists (a1 a2 a3 a4 a5 a6 a7 : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 x10 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31) F (ret_pc ra) fc None m4 (seg_rom asegs)
      /\ stk asegs m4 lo sp)
    (MS (rkR x1 x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz 0x875f8) fc None m4 (seg_rom asegs)).
Proof using LO LOS SPH.
  clear AM LV LOW BEL CHK WR. intros until m4. intros MI FR STK. unfold rkR, rkA_saved in *. subst S W2.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  do 7 zstep. release_frame FR STK sp. zstep.
  apply evt_done. do 7 eexists. split; [reflexivity| exact STK].
Qed.
End W.
End RK.
