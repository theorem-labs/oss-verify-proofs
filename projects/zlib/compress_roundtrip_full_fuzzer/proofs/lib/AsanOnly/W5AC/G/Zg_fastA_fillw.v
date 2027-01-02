(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_fastA_fillw.v md5                                  *)
(* w5a-carry (            ): A/Zg_fastA_fillw.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta f8249f70d54b7434d1748627d583dea6 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_fastA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AR.A.ZG_dioG.slia_W5AR_A_ZG_dioG. (* slia pin (
  applier): winner W5AR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].

Section FW.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (X : deflate_state) (flush : Z) (rest0 : list byte) (lo sp : Z).
Context `{SZR : szR X wsG hsG lbG}.
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (jf : list byte).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp.
Hypothesis LV : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ).
Let FRM := FRMF L flush jf s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0.
Lemma FF_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma fastA_head_lo : forall (x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x29 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM -> ds_lookahead X < 262 -> 0 <=
    ds_lookahead X ->
  evt asegs (eq (MS (mkR (wz FA_FILL_RA) (wz (sp + -320)) gp tp (wz (dl_As L + 80)) x6 (wz (dl_As L + 144)) x8 (wz (dl_As L + 152)) (wz (dl_As L)) (wz 261) x12 x13 x14 x15 x16
                         (wz (dl_As L + 5888)) (SH96r L) (SH172r L) (SH160r L) x9 (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180))
                         (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB) (wz (dl_As L + 140)) x29 (wz (dl_As L + 88)) x31)
                    F (wz ZA_FILL_WINDOW) fc None m (seg_rom asegs)))
    (MS (fastRA L sp gp tp x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x29 x31) F (wz FA_HEAD) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRL LA L0. unfold FRM, FRMF, fastRA, fastA_slots, slowA_saved, FA_HEAD, FA_FILL_RA, ZA_FILL_WINDOW, SH96r, SH172r, SH160r in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zs.
  xsteps_to 0x918c8%Z.
  zstep. brF.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Lemma fastA_head_hi : forall (x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x29 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM -> 262 <= ds_lookahead X ->
    ds_lookahead X < 2^31 ->
  evt asegs (eq (MS (fastRA L sp gp tp x6 x8 x9 (wz (ds_lookahead X)) (wz 261) x12 x13 x14 x15 x16 (SH96r L) (SH172r L) (SH160r L) x29 x31)
                    F (wz FA_HASH) fc None m (seg_rom asegs)))
    (MS (fastRA L sp gp tp x6 x8 x9 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x29 x31) F (wz FA_HEAD) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRL LA LB. unfold FRM, FRMF, fastRA, fastA_slots, slowA_saved, FA_HEAD, FA_HASH, SH96r, SH172r, SH160r in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zs.
  xsteps_to 0x918c8%Z.
  zstep. brT.
  apply evt_done. reflexivity.
Qed.

Definition fillRF (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 152)) x10 x11 x12 x13 x14 x15 x16 x17 (SH96r L) (SH172r L) (SH160r L)
      x9 (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB) x28 x29 x30 x31.

Lemma fastA_f2ret : forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM ->
  0 <= ds_lookahead X < 262 -> flush = 0 ->
  evt asegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz FA_EPI) fc None m (seg_rom asegs))
    (MS (fillRF x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRL LA F0. unfold FRM, FRMF, fillRF, fastA_slots, slowA_saved, FA_FILL_RA, FA_EPI, SH96r, SH172r, SH160r in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. zstep. rewrite F0. zstep. zstep. try brF. zstep. zstep. brT. zstep. zstep.
  apply evt_done. do 27 eexists. all: reflexivity.
Qed.

Lemma fastA_f2tail : forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM ->
  ds_lookahead X = 0 -> flush <> 0 -> 0 <= flush < 2^32 ->
  evt asegs (eq (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 152)) (wz 0) (wz flush) x12 x13 x14 x15 x16 (wz (dl_As L + 5888)) (SH96r L) (SH172r L) (SH160r L)
                         x9 (wz (dl_As L + 5900)) (wz (dl_As L + 96)) (wz (dl_As L + 180)) (wz (dl_As L + 172)) (wz (dl_As L)) (wz SHB) x28 x29 x30 x31)
                    F (wz FA_TAIL) fc None m (seg_rom asegs)))
    (MS (fillRF x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRL LA F1 FR. unfold FRM, FRMF, fillRF, fastA_slots, slowA_saved, FA_FILL_RA, FA_TAIL, SH96r, SH172r, SH160r in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. rewrite LA. zstep. zstep. zstep. brT. zstep. brT.
  apply evt_done. reflexivity.
Qed.

Lemma fastA_f2hash : forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DSTAGs haG asegs m L X wsG hsG lbG -> rw_cells asegs m (sp + -320) FRM ->
  1 <= ds_lookahead X -> ds_lookahead X < 2^31 -> (flush <> 0 \/ 262 <= ds_lookahead X) -> 0 <= flush < 2^32 ->
  evt asegs (eq (MS (fastRA L sp gp tp x6 x8 x9 (wz (ds_lookahead X)) (wz 3) x12 x13 x14 x15 x16 (SH96r L) (SH172r L) (SH160r L) x29 x31)
                    F (wz (if 3 <=? ds_lookahead X then FA_HASH else FA_MTEST)) fc None m (seg_rom asegs)))
    (MS (fillRF x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz FA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV GR SZR. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof SZR as [SZw SZh SZl].
  intros until m. intros HA ST FRL L1 LB FL FR. unfold FRM, FRMF, fillRF, fastRA, fastA_slots, slowA_saved, FA_FILL_RA, FA_HASH, FA_MTEST, SH96r, SH172r, SH160r in *. cbn [app] in FRL |- *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openAG
    BEL'.
  pose proof FF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DSTAGs ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. zstep. zstep.

  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia; [| zstep; zstep; brF].
  all: zstep; brF.
  all: zstep; zstep; zstep; if_false; zs.
  all: xsteps_to 0x91924%Z; zstep.
  all: if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  all: first [ replace (3 <=? ds_lookahead X) with false by (symmetry; apply Z.leb_gt; lia) | replace (3 <=? ds_lookahead X) with true by (symmetry; apply Z.leb_le; lia) ].
  all: apply evt_done; reflexivity.
Qed.
End FW.
