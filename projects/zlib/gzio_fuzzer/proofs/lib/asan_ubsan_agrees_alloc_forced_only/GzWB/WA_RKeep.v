(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 177 of its 195 lines of code are new or changed and 642 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_RKeep.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_dresetA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require DeflateReset14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzCrcB Require Import CrcB_kit CrcB_null.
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

(** deflateResetKeep's first step: a negative wrap (deflate(Z_FINISH) made it so) is negated (GzW.DReset's) *)
Definition rk_wrap (s : deflate_state) : deflate_state := if ds_wrap s <? 0 then set_wrap s (- ds_wrap s) else s.
Notation rk14 := DeflateReset14.rk14.

Section RKZ.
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
Hypothesis WRZ : ds_wrap s = 2 \/ ds_wrap s = -2.
(* the level range, so the level test's branch is the model's [ds_level =? 0] (as GzWA/WA_RKeep's LV9) *)
Hypothesis LV9 : 0 <= ds_level s <= 9.

Lemma RKZ_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.

(** from the entry to _tr_init's call, at wrap 2 / -2 *)
Lemma rk_w1z : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me ->
  DSTi haI bsegs me L s -> rw_cells bsegs me S (zs_rawA (dl_As L) ni ai ti no ao to p1 p2 msg dt p3 adl resv) -> zsh bsegs me S 14 ->
  evt bsegs (fun ms => exists (m3 : mem) (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
      ms = MS (mkR (wz 0x9d790) (wz (sp + -32)) gp tp x5 x6 x7 (wz (dl_As L)) (wz SHB) (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17
                   x18 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (wz ZA_TR_INIT) fc None m3 (seg_rom bsegs)
      /\ munch (rk_W L lo sp) me m3 /\ wmono bsegs me m3 /\ mem_inv bsegs m3 /\ stk bsegs m3 lo (sp + -32)
      /\ rw_cells bsegs m3 (sp + -32) (rkA_saved s2 s1 s0 ra)
      /\ rw_cells bsegs m3 S (zs_rawA (dl_As L) ni ai 0 no ao 0 p1 p2 (wz 0) (wz 2) p3 (wz 0) resv) /\ zsh bsegs m3 S 14
      /\ DSTi haI bsegs m3 L (set_gzhead (RK0 (rk_wrap s)) 0)
      /\ bv_unsigned x18 mod 2^32 = (if ds_level (RK0 (rk_wrap s)) =? 0 then ds_matches (RK0 (rk_wrap s)) else 0) mod 2^32)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DRESETKEEP) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV AM CHK WRZ LV9.
  intros until fc. intros STK MI CC ST ZS ZSH. unfold ZA_DRESETKEEP, rkA_saved, ZA_TR_INIT. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP4, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU32 : bv_unsigned (wz (sp + -32)) = sp + -32) by (apply unsigned_lit; lia).
  pose proof (state_check_cases s CHK) as CS. cbv zeta in CS.
  assert (STR : 0 <= ds_status s < 2^31) by lia.
  pose proof (munch_refl (rk_W L lo sp) me) as MU. pose proof (wmono_refl bsegs me) as WM. unfold rk_W in MU, AM.
  pose proof (munch_refl [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me) as MUf.
  unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE in ZS. cbn [app] in ZS.
  open_DST ST. open_A GA. pose proof GD as GD0.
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
                    (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) x15' x16' a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz 0x9d588) fc None mm (seg_rom bsegs))) end.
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
  (* 0x9d6a4: wrap -2 is negated; then wrap = 2: GZIP_STATE (0x9d6dc), crc32(0, NULL, 0) (0x9d70c) *)
  destruct WRZ as [W|W]; rewrite W.
  - zstep. brT.
    replace (rk_wrap s) with s by (unfold rk_wrap; rewrite W; reflexivity).
    rewrite W in GA.
    zs. zstep. zstep. zstep. brT.
    zstep.
    ck3. sl. zstep. zstep. zs.
    zstep. brF. zstep. zstep. zstep. zstep.
    call (crc32_null_specA RT AF Σ lo);
      [ assumption | apply AM; assumption | assumption | rewrite EU32; assumption
      | rewrite EU32; unfold ZA_CRC32_STACK; lia | rewrite EU32; unfold USTACK_TOP in *; lia | reflexivity | ].
    zstep.
    zstep. ck3. sl. zs.
    zstep. ck3. sl. zstep. zstep. zs.
    ck3. sl. zs.
    zstep. ck3. sl. zstep. zstep.
    let K := fresh "K" in if_cases K; cbv_concl_iota;
      [ zstep; zstep; zstep; ck3; sl; zstep; zstep; zstep
      | repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 0xa8d10) _ _ _ _) => fail | _ => zstep end) ].
    all: tr_groupsA MUf. all: rewrite ?EU32 in *.
    all: apply evt_done. all: eexists. all: do 15 eexists.
    all: split; [reflexivity|]. all: split; [exact MU|]. all: split; [exact WM|]. all: split; [assumption|].
    all: split; [assumption|]. all: split; [exact FR|].
    all: split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|]. all: split; [assumption|].
    all: split; [| shelve].
    all: constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
                 | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lens LENS | exact LAY0 ].
    all: do 5 eexists. all: unfold dsA_cells, RK0. all: dsred. all: try (unfold set_gzhead; cbn [ds_gzhead]; dsred).
    all: replace (ds_wrap s =? 2) with true by (rewrite W; reflexivity). all: unfold GZIP_STATE.
    all: rewrite W. all: close_cells GA.
    Unshelve. all: unfold RK0; dsred.
    all: first
      [ destruct (Z.eqb_spec (ds_level s) 0) as [E|E];
          [ rewrite E in K; vm_compute in K; discriminate K | vm_compute; reflexivity ]
      | assert (LVc : ds_level s = 0 \/ ds_level s = 1 \/ ds_level s = 2 \/ ds_level s = 3 \/ ds_level s = 4
                      \/ ds_level s = 5 \/ ds_level s = 6 \/ ds_level s = 7 \/ ds_level s = 8 \/ ds_level s = 9) by lia;
        destruct LVc as [E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]; rewrite E in K |- *;
          [ exact (sx32_wz_mod32 (ds_matches s)) | vm_compute in K; discriminate K .. ] ].
  - zstep. brF.
    zstep. zstep. zstep. replace (wz (0 + - (18446744073709551614))) with (wz 2) by (apply bv_eq; vm_compute; reflexivity). brF.
    zstep. sl.
    zs.
    zstep.
    replace (rk_wrap s) with (set_wrap s 2) by (unfold rk_wrap; rewrite W; reflexivity).
    zs. zstep. zstep. zstep. brT.
    zstep.
    ck3. sl. zstep. zstep. zs.
    zstep. brF. zstep. zstep. zstep. zstep.
    call (crc32_null_specA RT AF Σ lo);
      [ assumption | apply AM; assumption | assumption | rewrite EU32; assumption
      | rewrite EU32; unfold ZA_CRC32_STACK; lia | rewrite EU32; unfold USTACK_TOP in *; lia | reflexivity | ].
    zstep.
    zstep. ck3. sl. zs.
    zstep. ck3. sl. zstep. zstep. zs.
    ck3. sl. zs.
    zstep. ck3. sl. zstep. zstep.
    let K := fresh "K" in if_cases K; cbv_concl_iota;
      [ zstep; zstep; zstep; ck3; sl; zstep; zstep; zstep
      | repeat (lazymatch goal with |- evt _ _ (MS _ _ (wz 0xa8d10) _ _ _ _) => fail | _ => zstep end) ].
    all: tr_groupsA MUf. all: rewrite ?EU32 in *.
    all: apply evt_done. all: eexists. all: do 15 eexists.
    all: split; [reflexivity|]. all: split; [exact MU|]. all: split; [exact WM|]. all: split; [assumption|].
    all: split; [assumption|]. all: split; [exact FR|].
    all: split; [unfold zs_rawA, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS|]. all: split; [assumption|].
    all: split; [| shelve].
    all: constructor; [ | exact GB | exact GC | exact GD | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep
                 | exact Gwin | exact Gprev | exact Ghead | exact Gpend | close_lens LENS | exact LAY0 ].
    all: do 5 eexists. all: unfold dsA_cells, RK0. all: dsred. all: try (unfold set_gzhead; cbn [ds_gzhead]; dsred).
    all: replace (2 =? 2) with true by reflexivity. all: unfold GZIP_STATE.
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

End W.
End RKZ.
