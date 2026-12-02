(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 132 of its 151 lines of code are new or changed and 641 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzWB/WA_DInit2r.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_dinit_kit Z_dinit_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit Z_dresetA Z_bkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzWB Require Import WA_DInit2 WA_DInit2a.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

(** deflateInit2_ rejects them: the strategy is not 0..4, or the level is not -1..9 *)
Definition dinit2_bad (lv st : Z) : Prop := ~ (0 <= st <= 4 /\ -1 <= lv <= 9).

Section DIR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Section W.
Variables (S lo sp : Z) (lv st V : Z) (gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (ni ai ti no ao to : Z) (p1 p2 : list byte) (p3 : list byte) (adl resv : word).
Hypothesis LO : lo + 176 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis RS : 0 < S /\ S mod 8 = 0 /\ S + 112 <= 2^47 /\ ZA_SEGTOP <= S /\ S + 112 <= lo.
Hypothesis SEP9 : S + 112 <= shad S \/ shad S + 14 <= S.

Hypothesis HLV : - 2^31 <= lv < 2^31.
Hypothesis HST : - 2^31 <= st < 2^31.
Hypothesis BAD : dinit2_bad lv st.
Hypothesis HV : 0 < V /\ V + 8 <= ZA_SEGTOP /\ V mod 8 = 0.

Definition di_postR (ra tp : word) (fc : bv 32) (me : mem) (jstate dt : word) : machine_state -> Prop :=
  fun ms => exists m', ret_st ra (wz sp) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wint Z_STREAM_ERROR) fc m' ms
      /\ munch [(lo, sp); (S, S + 112)] me m' /\ wmono bsegs me m' /\ mem_inv bsegs m' /\ stk bsegs m' lo sp
      /\ rw_cells bsegs m' S (zs_rawJ ni ai ti no ao to p1 p2 jstate dt p3 adl resv) /\ zsh bsegs m' S 14.

Lemma wint_m2 : wint Z_STREAM_ERROR = wz (-2).
Proof. apply bv_eq. reflexivity. Qed.

(** from the parameter code (0x9b7ac), the stores of msg / zalloc / opaque / zfree, the level's -1, the gzip arm,
    and the failing check, to the return *)
Lemma di_w1brz : forall (ra tp x6 x7 t3 t4 t5 t6 : word) F fc (me m0 : mem) (jmsg jstate dt : word) (j0 j1 j2 j3 j4 j5 j6 j7 j8 : list byte),
  munch [(lo, sp); (S, S + 112)] me m0 -> wmono bsegs me m0 -> mem_inv bsegs m0 -> stk bsegs m0 lo (sp + -176) ->
  ro_cells bsegs m0 0xc96e8 got_lib_cells ->
  rw_cells bsegs m0 (sp + -176) ([CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; CB 8 j5; CB 8 j6; CB 8 j7; CB 8 j8] ++ skipn 9 (diA_frame j0 j1 j2 j3 j4 (wz 0) (wz 0) (wz 0) (wz 0) s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)) ->
  zsh bsegs m0 S 14 -> rw_cells bsegs m0 S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  ro_cells bsegs m0 V [C1 (Z_to_bv 8 49)] ->
  evt bsegs (di_postR ra tp fc me jstate dt)
    (MS (mkR ra (wz (sp + -176)) gp tp (wz S) x6 x7 s0 s1 (wz (-6)) (wint lv) (wz 8) (wz 31) (wz 8) (wint st) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6)
        F (wz 0x9b76c) fc None m0 (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HST BAD HV.
  intros until j8. intros MU WM MI STK GOTL FR ZSH ZS VBY. cbn [skipn diA_frame app] in FR. unfold di_postR, got_lib_cells in *.
  rewrite wint_m2. unfold wint in *.
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  assert (EUsp : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  change (2 ^ 64) with 18446744073709551616 in *.
  zhide.
  zstep. zstep. brF.
  zstep. zstep. zstep. brF.
  zstep. zstep. brF.

  zstep. al8 S. gF.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. sl. zstep. zstep. zstep. zs.
  ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. brF. zstep. sl. zstep. zstep. zs.
  (* level: -1 becomes 6 *)
  zstep.
  unfold dinit2_bad in BAD.
  destruct (Z.eq_dec lv (-1)) as [E1|E1].
  - (* level -1 (6): the strategy is bad *)
    assert (SB : ~ (0 <= st <= 4)) by (intros H; apply BAD; split; [exact H| lia]).
    replace (lv mod 18446744073709551616) with 18446744073709551615 by (rewrite E1; reflexivity).
    zstep; if_false; zstep.
    zstep; if_false.
    zstep; zstep; zstep; zstep; if_false.
    zstep; zstep; zstep.
    zstep. zstep. if_cases K; zify_cond K; [| exfalso; Z.div_mod_to_equations; lia].
    do 14 zstep. release_frame FR STK sp. zstep.
    apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
    split; [unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS| assumption].
  - zstep; brT.
    zstep; if_false.
    zstep; zstep; zstep; zstep; if_false.
    zstep; zstep; zstep.
    zstep. zstep. if_cases K; zify_cond K.
    + (* the strategy is bad *)
      do 14 zstep. release_frame FR STK sp. zstep.
      apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
      split; [unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS| assumption].
    + (* the strategy is 0..4, so the level is bad *)
      assert (SG : 0 <= st <= 4) by (Z.div_mod_to_equations; lia).
      assert (LB : ~ (-1 <= lv <= 9)) by (intros H; apply BAD; split; [exact SG| exact H]).
      zstep. zstep. if_cases K2; zify_cond K2; [| exfalso; Z.div_mod_to_equations; lia].
      do 14 zstep. release_frame FR STK sp. zstep.
      apply evt_done. eexists. split; [unfold ret_st; do 15 eexists; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|].
      split; [unfold zs_rawJ, zs_pub, ZA_ZCALLOC, ZA_ZCFREE; cbn [app]; exact ZS| assumption].
Qed.

(** gz_init's call with a bad level / strategy: GzWB/WA_DInit2a's [di_w1z] (the entry, the prologue, the version's
    first byte with its shadow check) and [di_w1brz], to the return of Z_STREAM_ERROR *)
Lemma di_w1rz : forall (ra tp t0 t1 t2 t3 t4 t5 t6 : word) F fc (me : mem) (jmsg jstate dt : word) (vb : byte),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me -> ro_cells bsegs me 0xc96e8 got_lib_cells ->
  ro_cells bsegs me (shad V) [C1 vb] -> (bv_unsigned vb = 0 \/ 0 < bv_unsigned vb < 8) -> ro_cells bsegs me V [C1 (Z_to_bv 8 49)] ->
  zsh bsegs me S 14 -> rw_cells bsegs me S (zs_rawI ni ai ti no ao to p1 p2 jmsg jstate dt p3 adl resv) ->
  evt bsegs (di_postR ra tp fc me jstate dt)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) (wint lv) (wz 8) (wz 31) (wz 8) (wint st) (wz V) (wz ZS_SIZEOF)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_DEFLATE_INIT2) fc None me (seg_rom bsegs)).
Proof using LO LOS SPH RS SEP9 HLV HST BAD HV.
  intros until vb. intros STK MI CC GOTL VB VBOK VBY ZSH ZS. unfold ZA_DEFLATE_INIT2, ZS_SIZEOF in *.
  pose proof HV as (HV0 & HV1 & HV8). unfold ZA_SEGTOP in HV1. pose proof (shad_range V ltac:(lia)) as SRV. unfold SHB, K_HIGH_SHADOW_hi in SRV.
  pose proof (shad_range S ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR. pose proof RS as (RS1 & RS2 & RS3 & RS4 & RS5). unfold ZA_SEGTOP in RS4.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU176 : bv_unsigned (wz (sp + -176)) = sp + -176) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp); (S, S + 112)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  apply P.Z_dinit_kit.box in VBOK.
  unfold got_lib_cells in GOTL. unfold zs_rawI, zs_pub in ZS. cbn [app] in ZS.
  carve_frame 176%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  zstep. do 13 zstep.
  zstep. zstep. zstep. brF.
  zstep. zstep. clear G1. zstep.

  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (VBR : ov_read_bytes bsegs mm (wz (Z.shiftr V 3 + SHB)) 1 = Some [vb])
      by (apply (ro_cells_read_at bsegs mm (shad V) [C1 vb] 0%nat (C1 vb) 1); [exact VB| reflexivity| reflexivity| unfold wa, shad; f_equal; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; lia]) end.
  zstep. clear VBR VB. apply P.Z_dinit_kit.unbox in VBOK. assert (BB : bv_unsigned vb < 128) by lia. rewrite (sxb_small vb) by lia. zstep.
  lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?rest) =>
    change (c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: c8 :: rest) with ([c0; c1; c2; c3; c4; c5; c6; c7; c8] ++ rest) in FR end.
  destruct VBOK as [H0 | H1].
  - rewrite H0. if_false.
    eapply di_w1brz; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
  - ifT. zstep. rewrite (Zland7_mod8 V) by (unfold zal in HV8; exact HV8). zstep. ifT_s.
    eapply di_w1brz; try eassumption; first [unfold got_lib_cells; exact GOTL| unfold zs_rawI, zs_pub; cbn [app]; exact ZS].
Qed.

End W.
End DIR.
