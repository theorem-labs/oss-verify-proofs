(* W5BD clone (                         ,                       ): W5BR/G/DAB_HfFillw.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/GzDAA/DAB_HfFillw.v md5                                  *)
(*              (pc-inflate, RT-both DAB relocations): W5B/GzDAA/DAB_HfFillw.v from live:BOBGzDAB/DAB_HfFillw.v, source md5                                  *)
(** * GzDAB.DAB_HfFillw — deflate_huff's loop head around its fill_window call, on gzio's combined image B
    (port-design-2,           )

            ..         and the no-lookahead exits: [hufB_head_lo] (lookahead = 0: on to fill_window's call, back at
           ), [hufB_head_hi] (lookahead <> 0: on to the literal        ); after the call, from [hufRB]'s registers
    (the callee kept s0 .. s11): [hufB_f2lit] (lookahead <> 0: the literal), [hufB_f2ret] (still 0 and Z_NO_FLUSH:
    need_more, a0 = 0 at        , to the epilogue) and [hufB_f2brk] (still 0 and another flush: on to the tail at
            with a3 = flush, from the frame).  No store on any of these paths, so the posts are register files.  As
    GzDAB.DAB_RlFillw for deflate_rle. *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_dinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_iface2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.DAB_HfDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envL.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_envG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fwmodelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_slowframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_fastframeG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
(* GzBO.BOImage dropped: bosegs is RtImageB.rtb_psegs below *)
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section FW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haI L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Hypothesis HFL : 0 <= flush <= 5.
Lemma HF_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

(** lookahead = 0: the shadow of lookahead, lookahead, the test, a0 = s, the call *)
Lemma hufB_head_lo : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMHB L flush s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 ->
  evt bosegs (eq (MS (hufRB L sp gp tp (wz HB_FILL_RA) x5 x6 x7 (wz (dl_As L)) x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31)
                    F (wz ZA_FILL_WINDOW) fc None m (seg_rom bosegs)))
    (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_HEAD) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA. unfold FRMHB, hufRB, hufB_slots, slowA_saved, HB_HEAD, HB_FILL_RA, ZA_FILL_WINDOW, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. brF.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** lookahead <> 0: the shadow of lookahead, lookahead, the test taken, on to the literal *)
Lemma hufB_head_hi : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMHB L flush s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  1 <= ds_lookahead X < 2^31 ->
  evt bosegs (fun ms => exists (y10 : word),
      ms = MS (hufRB L sp gp tp x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_LIT) fc None m (seg_rom bosegs))
    (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_HEAD) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA. unfold FRMHB, hufRB, hufB_slots, slowA_saved, HB_HEAD, HB_LIT, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. brT.
  apply evt_done. eexists. reflexivity.
Qed.

(** back from fill_window, lookahead <> 0: on to the literal *)
Lemma hufB_f2lit : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMHB L flush s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  1 <= ds_lookahead X < 2^31 ->
  evt bosegs (fun ms => exists (y10 : word),
      ms = MS (hufRB L sp gp tp x1 x5 x6 x7 y10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_LIT) fc None m (seg_rom bosegs))
    (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA. unfold FRMHB, hufRB, hufB_slots, slowA_saved, HB_FILL_RA, HB_LIT, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. brF.
  apply evt_done. eexists. reflexivity.
Qed.

(** back from fill_window, still no lookahead, Z_NO_FLUSH: need_more, a0 = 0 at the epilogue *)
Lemma hufB_f2ret : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMHB L flush s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 -> flush = 0 ->
  evt bosegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -208)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz HB_EPI) fc None m (seg_rom bosegs))
    (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA F0. unfold FRMHB, hufRB, hufB_slots, slowA_saved, HB_FILL_RA, HB_EPI, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. brT.
  zstep. rewrite F0.
  zstep. brT.
  zstep. zstep.
  apply evt_done. exn_27. reflexivity.
Qed.

(** back from fill_window, still no lookahead, another flush: on to the tail, a3 = flush *)
Lemma hufB_f2brk : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haI bosegs m L X wsG hsG lbG -> rw_cells bosegs m (sp + -208) (FRMHB L flush s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 -> flush <> 0 ->
  evt bosegs (fun ms => exists (y10 : word),
      ms = MS (hufRB L sp gp tp x1 x5 x6 x7 y10 x11 x12 (wz flush) x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_TAIL) fc None m (seg_rom bosegs))
    (MS (hufRB L sp gp tp x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz HB_FILL_RA) fc None m (seg_rom bosegs)).
Proof using AF LO LOS SPH LAY BEL LV HFL GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros HA ST FRL LA F1. unfold FRMHB, hufRB, hufB_slots, slowA_saved, HB_FILL_RA, HB_TAIL, wnot in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG BEL'.
  pose proof HF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. brT.
  zstep.
  zstep. brF.
  apply evt_done. eexists. reflexivity.
Qed.
End FW.
