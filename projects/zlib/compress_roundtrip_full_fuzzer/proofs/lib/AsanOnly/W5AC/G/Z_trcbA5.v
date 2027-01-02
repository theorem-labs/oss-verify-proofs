(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trcbA5.v md5                                  *)
(* w5a-carry (            ): A/Z_trcbA5.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.ReturnFrame.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation cbW L lo sp lbG := [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * lbG)] (only parsing).

Definition cbA_iter_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) (LT DT sx : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 wbb PB' PD' BB' BV' pcx m',
    ms' = MS (acbR L LT DT (sx + 1 + 1 + 1) x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp) F (wz pcx) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ sbs_run (upd4 s PB PD BB BV) (sym_calls (upd4 s PB PD BB BV) lfc ldl dfc ddl sx) = upd4 s PB' PD' BB' BV'
    /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ byt PB'
    /\ ((pcx = CB_END /\ ds_sym_next s <= sx + 3) \/ (pcx = CB_HEAD /\ sx + 3 < ds_sym_next s)).

Definition cbA_loop_post (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (LT DT : Z) (R : deflate_state)
    (sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sx' wbb PB' PD' BB' BV' m',
    ms' = MS (acbR L LT DT sx' x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp) F (wz CB_END) fc None m' (seg_rom asegs)
    /\ munch (Wem L lbG) m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ EM m' L wsG hsG lbG s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV' /\ 0 <= BV' <= 16 /\ 0 <= PD' /\ byt PB'.

Section CB5.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).
Hypothesis INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ).
Hypothesis ORlc : shz_or RT Σ Z_LENGTH_CODE 256.
Hypothesis ORxl : shz_or RT Σ Z_EXTRA_LBITS 112.
Hypothesis ORbl : shz_or RT Σ Z_BASE_LENGTH 112.
Hypothesis ORdc : shz_or RT Σ Z_DIST_CODE 512.
Hypothesis ORxd : shz_or RT Σ Z_EXTRA_DBITS 120.
Hypothesis ORbd : shz_or RT Σ Z_BASE_DIST 120.

Lemma cbA_iter : forall (s : deflate_state) (lfc ldl dfc ddl : arr) (LT DT sx pT nT pD nD : Z) (PB : arr) (PD BB BV : Z) (wbb : word) (m0 : mem)
    (x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 LT lfc ldl 286 -> ct_readable (Wem L lbG) m0 DT dfc ddl 30 ->
  0 < LT -> LT + 4 * 286 < 2^63 -> 0 < DT -> DT + 4 * 30 < 2^63 -> LT mod 2 = 0 -> DT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT -> shz_or RT Σ pD nD -> pD <= DT -> DT + 4 * 30 <= pD + nD ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 65536) -> (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD -> byt PB -> 0 <= ds_lit_bufsize s -> 0 <= ds_sym_next s -> ds_sym_next s + 3 < 2^31 -> sx < ds_sym_next s ->
  sym_ok (4 * lbG) (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ->
  evt asegs (cbA_iter_post L wsG hsG lbG s lfc ldl dfc ddl LT DT sx PB PD BB BV sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp) F (wz CB_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY ORlc ORxl ORbl ORdc ORxd ORbd GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros EMH HBB MI MU WM AM RDL RDD RLT1 RLT2 RDT1 RDT2 ALT ADT ORT RT1 RT2 ORD RD1 RD2 RLf RDf RBV RPD BYT Rlb Rsn1 Rsn2 Hsx SOK.
  pose proof SOK as (Hsx0 & _).
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  callA (cbA_body RT AF Σ L LAY INs INb ORlc ORxl ORbl ORdc ORxd ORbd s lfc ldl dfc ddl LT DT sx pT nT pD nD PB PD BB BV wbb m0).
  1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact RDL. } 1:{ exact RDD. }
  1:{ exact RLT1. } 1:{ exact RLT2. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ exact ALT. } 1:{ exact ADT. }
  1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact ORD. } 1:{ exact RD1. } 1:{ exact RD2. } 1:{ exact RLf. } 1:{ exact RDf. }
  1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact BYT. } 1:{ exact Rlb. } 1:{ lia. } 1:{ exact SOK. }
  clear MU WM MI.
  match goal with H : EM ?mm _ _ _ _ _ _ _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof H as EMo end.
  open_EM EMo. unfold acbR.
  zstep. sl. zs2. zs2.
  zstep. br_cases K.
  - reg_as (sx + 3) (sx + 1 + 1 + 1). apply evt_done. unfold cbA_iter_post, acbR. do 17 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    right. split; [reflexivity| lia].
  - zstep. reg_as (sx + 3) (sx + 1 + 1 + 1). apply evt_done. unfold cbA_iter_post, acbR. do 17 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    left. split; [reflexivity| lia].
Qed.

Lemma cbA_loop : forall (f : nat) (s : deflate_state) (lfc ldl dfc ddl : arr) (LT DT pT nT pD nD : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV sx : Z) (wbb : word)
    (x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  EM m L wsG hsG lbG s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv asegs m ->
  munch (Wem L lbG) m0 m -> wmono asegs m0 m -> (forall m', munch (Wem L lbG) m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  ct_readable (Wem L lbG) m0 LT lfc ldl 286 -> ct_readable (Wem L lbG) m0 DT dfc ddl 30 ->
  0 < LT -> LT + 4 * 286 < 2^63 -> 0 < DT -> DT + 4 * 30 < 2^63 -> LT mod 2 = 0 -> DT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT -> shz_or RT Σ pD nD -> pD <= DT -> DT + 4 * 30 <= pD + nD ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 65536) -> (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD -> byt PB -> 0 <= ds_lit_bufsize s -> 0 <= ds_sym_next s -> ds_sym_next s + 3 < 2^31 ->
  sx < ds_sym_next s -> ds_sym_next s - sx <= 3 * Z.of_nat (S f) ->
  cb_ok (4 * lbG) (S f) (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ->
  R = compress_block_loop (S f) (upd4 s PB PD BB BV) lfc ldl dfc ddl sx ->
  evt asegs (cbA_loop_post L wsG hsG lbG s LT DT R sp gp tp F fc m0)
      (MS (acbR L LT DT sx x1 x6 x7 x8 x14 x21 x24 x25 x26 x27 sp gp tp) F (wz CB_HEAD) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs INb LAY ORlc ORxl ORbl ORdc ORxd ORbd GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  induction f as [|f IH]; intros until m;
    intros EMH HBB MI MU WM AM RDL RDD RLT1 RLT2 RDT1 RDT2 ALT ADT ORT RT1 RT2 ORD RD1 RD2 RLf RDf RBV RPD BYT Rlb Rsn1 Rsn2 Hsx SNF CBOK ER.
  - cbn [cb_ok] in CBOK. destruct CBOK as [SOK NEXT]. pose proof SOK as (Hsx0 & _). rewrite cb_loop_S in ER. cbv zeta in ER.
    callA (cbA_iter s lfc ldl dfc ddl LT DT sx pT nT pD nD PB PD BB BV wbb m0).
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact RDL. } 1:{ exact RDD. }
    1:{ exact RLT1. } 1:{ exact RLT2. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ exact ALT. } 1:{ exact ADT. }
    1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact ORD. } 1:{ exact RD1. } 1:{ exact RD2. } 1:{ exact RLf. } 1:{ exact RDf. }
    1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact BYT. } 1:{ exact Rlb. } 1:{ exact Rsn1. } 1:{ exact Rsn2. } 1:{ exact Hsx. } 1:{ exact SOK. }
    match goal with E : sbs_run _ _ = _ |- _ => rewrite E in ER; rewrite upd4_sym_next in ER end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    rewrite (proj2 (Z.ltb_ge _ _)) in ER by lia.
    apply evt_done. unfold cbA_loop_post. do 17 eexists.
    split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. split; [eassumption|]. split; [exact ER|]. split; [assumption|]. split; assumption.
  - cbn [cb_ok] in CBOK. destruct CBOK as [SOK NEXT]. pose proof SOK as (Hsx0 & _). rewrite cb_loop_S in ER. cbv zeta in ER, NEXT.
    callA (cbA_iter s lfc ldl dfc ddl LT DT sx pT nT pD nD PB PD BB BV wbb m0).
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact MU. } 1:{ exact WM. } 1:{ exact AM. } 1:{ exact RDL. } 1:{ exact RDD. }
    1:{ exact RLT1. } 1:{ exact RLT2. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ exact ALT. } 1:{ exact ADT. }
    1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact ORD. } 1:{ exact RD1. } 1:{ exact RD2. } 1:{ exact RLf. } 1:{ exact RDf. }
    1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact BYT. } 1:{ exact Rlb. } 1:{ exact Rsn1. } 1:{ exact Rsn2. } 1:{ exact Hsx. } 1:{ exact SOK. }
    match goal with E : sbs_run _ _ = _ |- _ => rewrite E in ER, NEXT; rewrite upd4_sym_next in ER, NEXT end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end.
    + rewrite (proj2 (Z.ltb_ge _ _)) in ER by lia.
      apply evt_done. unfold cbA_loop_post. do 17 eexists.
      split; [reflexivity|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. split; [eassumption|]. split; [exact ER|]. split; [assumption|]. split; assumption.
    + rewrite (proj2 (Z.ltb_lt _ _)) in ER, NEXT by lia.
      clear MU WM MI EMH HBB.
      eapply (IH s lfc ldl dfc ddl LT DT pT nT pD nD R m0); try eassumption; try lia.
Qed.
End CB5.

Ltac close_lens_sbF LENS :=
  let l1 := fresh in let l2 := fresh in let l3 := fresh in let l4 := fresh in let l5 := fresh in let l6 := fresh in let l7 := fresh in
  let l8 := fresh in let l9 := fresh in let l10 := fresh in let l11 := fresh in let l12 := fresh in let l13 := fresh in
  destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
  constructor; unfold upd4; dsred; rewrite ?sbF_PB_len in *; first [assumption | rewrite ?sbF_PB_len; assumption | lia | solve [geo_facts; lia]].
Ltac cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY :=
  constructor; [exact HA| exact GB| exact GC| exact HD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
               | exact Gwin| exact Gprev| exact Ghead| exact HP| | exact LAY| assumption| assumption].

Definition compress_block_postA {ALLOC : allocator} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F :
  bvmap 5 word) (fc : fcsr0)
    (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lfc ldl dfc ddl : arr) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ ReturnFrame.post
       (ReturnFrame.direct outside munch (fun _ _ _ H => H)
         (cbW L lo sp lbG) m m'
         (wmono asegs m m') (mem_inv asegs m'))
       (stk asegs m' lo (bv_unsigned sp) /\
        DSTAGs haG asegs m' L (compress_block s lfc ldl dfc ddl) wsG hsG lbG).

Section CBS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma compress_block_specA : forall {wsG hsG lbG : Z} (Σ : rts RT) (L : dlay) (s : deflate_state) (lfc ldl dfc ddl : arr) (LT DT pT nT pD nD lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTAGs haG asegs m L s wsG hsG lbG -> mem_inv asegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk asegs m lo (bv_unsigned sp) -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp <= USTACK_TOP ->
  ct_readable (cbW L lo sp lbG) m LT lfc ldl 286 -> ct_readable (cbW L lo sp lbG) m DT dfc ddl 30 ->
  0 < LT -> LT + 4 * 286 < 2^63 -> 0 < DT -> DT + 4 * 30 < 2^63 -> LT mod 2 = 0 -> DT mod 2 = 0 ->
  shz_or RT Σ pT nT -> pT <= LT -> LT + 4 * 286 <= pT + nT -> shz_or RT Σ pD nD -> pD <= DT -> DT + 4 * 30 <= pD + nD ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 65536) -> (forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 65536) ->
  compress_block_ok (4 * lbG) s lfc ldl dfc ddl -> 0 <= ds_lit_bufsize s -> 0 <= ds_sym_next s -> ds_sym_next s + 3 < 2^31 ->
  a0 = wz (dl_As L) -> a1 = wz LT -> a2 = wz DT ->
  evt asegs (compress_block_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L wsG hsG lbG s lfc ldl dfc ddl lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_COMPRESS_BLOCK) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. intros ST MI CC XA LOW LV STK LO TOP RDL RDD RLT1 RLT2 RDT1 RDT2 ALT ADT ORT RT1 RT2 ORD RD1 RD2 RLf RDf (BI & PB0 & CBOK & ENDOK) Rlb Rsn1 Rsn2 -> -> ->.
  unfold ZA_COMPRESS_BLOCK.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (munch_refl (cbW L lo sp lbG) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUs.
  open_DSTAGs ST. lay_openAG LAY. pose proof (lnag_pend _ LENS) as LNP.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ XA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ XA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m XA) as SPR. pose proof (af_sp0_win RT AF Σ m XA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (lag_sb _ _ _ _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (AM : forall m', munch (cbW L lo sp lbG) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo XA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INb); lia| apply wclient_nil]. }

  pose proof (shz_or_lits RT AF Σ _ _ 256 acc_lits_length_code ltac:(unfold Z_LENGTH_CODE; lia) eq_refl eq_refl ltac:(lia)) as ORlc.
  pose proof (shz_or_lits RT AF Σ _ _ 112 acc_lits_extra_lbits ltac:(unfold Z_EXTRA_LBITS; lia) eq_refl eq_refl ltac:(lia)) as ORxl.
  pose proof (shz_or_lits RT AF Σ _ _ 112 acc_lits_base_length ltac:(unfold Z_BASE_LENGTH; lia) eq_refl eq_refl ltac:(lia)) as ORbl.
  pose proof (shz_or_lits RT AF Σ _ _ 512 acc_lits_dist_code ltac:(unfold Z_DIST_CODE; lia) eq_refl eq_refl ltac:(lia)) as ORdc.
  pose proof (shz_or_lits RT AF Σ _ _ 120 acc_lits_extra_dbits ltac:(unfold Z_EXTRA_DBITS; lia) eq_refl eq_refl ltac:(lia)) as ORxd.
  pose proof (shz_or_lits RT AF Σ _ _ 120 acc_lits_base_dist ltac:(unfold Z_BASE_DIST; lia) eq_refl eq_refl ltac:(lia)) as ORbd.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -128)) = bv_unsigned sp + -128) by (apply unsigned_lit; lia).
  assert (SUB : sub_fp (Wem L lbG) (cbW L lo sp lbG)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  pose proof GD as GDc. open_D GDc.
  carve_frame 128%nat STK.

  do 14 zstep.
  zstep. zstep. zstep. clear G1. zstep. clear G2.
  zstep. zs2. zstep.
  ck3. sl. zstep. zs2. zstep. shl_norm. zstep. zstep. zstep. zstep. zstep. zstep.
  clear GDc hD0 hD1 hD2.
  zstep. br_cases K.
  -
    assert (EQF : compress_block s lfc ldl dfc ddl
                  = upd4 s (sbF_PB (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) (arr_get lfc 256) (arr_get ldl 256))
                           (sbF_PD (ds_pending s) (ds_bi_valid s) (arr_get ldl 256)) (sbF_BB (ds_bi_buf s) (ds_bi_valid s) (arr_get lfc 256) (arr_get ldl 256))
                           (sbF_BV (ds_bi_valid s) (arr_get ldl 256))).
    { unfold compress_block. rewrite (proj2 (Z.eqb_eq _ _) K). cbn [negb]. unfold send_code, END_BLOCK. rewrite <- send_bits_sbF, upd4_self. reflexivity. }
    cbv zeta in ENDOK. rewrite (proj2 (Z.eqb_eq _ _) K) in ENDOK. cbn [negb] in ENDOK. unfold END_BLOCK in ENDOK. rewrite <- (upd4_self s) in ENDOK.
    apply sbs_ok_cons_flat in ENDOK. destruct ENDOK as (Rl & ROOM & _).

    mv_group dsA_munch GA MUs. mv_group dsD_munch GD MUs. mv_groupGs Gpend MUs.
    pose proof (@EM_of_groups wsG hsG lbG _ _ _ GA GD Gpend ltac:(geo_facts; lia)) as EMH. clear GA GD Gpend MUs.
    assert (HBB : bv_unsigned (wz (ds_bi_buf s)) mod 2^16 = ds_bi_buf s mod 2^16) by apply lo16_unsigned_wz.

    destruct (proj1 (rw_cells_app _ _ [_] _) FR) as [F0 F1]. destruct (proj1 (rw_cells_app _ _ [_] _) F1) as [F16 FS]. clear FR F1.
    match type of F16 with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -128 + 16) in F16 by (cbn; lia) end.
    match type of FS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -104) in FS by (cbn; lia) end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (AM1 : forall m', munch (Wem L lbG) mc m' -> wmono asegs mc m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (cbA_S6 RT AF Σ L LAY INs INb s lfc ldl LT (arr_get lfc 256) (arr_get ldl 256) pT nT (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) (wz (ds_bi_buf s)) mc)
    end.
    1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. }
    1:{ rewrite ESP. lazymatch goal with |- rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -128 + 16) by lia end. exact F16. }
    1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. }
    1:{ eapply ct_readable_rebase; [exact RDL| exact MU| exact WM| exact SUB]. }
    1:{ exact RLT1. } 1:{ exact RLT2. } 1:{ exact ALT. } 1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. }
    1:{ apply RLf. lia. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ lia. } 1:{ exact ROOM. }
    clear F16 AM1.
    match goal with H : EM ?mm _ _ _ _ _ _ _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof H as EMf end. pose proof EMf as (_ & _ & _ & LNF).
    match goal with HB : bv_unsigned ?wb mod _ = ?bb mod _ |- _ => lazymatch type of EMf with EM _ _ _ _ _ _ _ _ wb _ =>
      destruct (EM_to_groups _ _ _ _ _ _ _ bb _ EMf (le2_wz_mod _ _ HB) eq_refl) as (HA & HD & HP) end end.

    match goal with MUc : munch _ ?ma ?mb, WMc : wmono asegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport asegs _ _ _ _ _ F0) in MUc as F0'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport asegs _ _ _ _ _ FS) in MUc as FS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (stk_transport_disjoint asegs _ _ _ _ _ STK) in MUc as STK'; [| exact WMc| cbn [disjoint_from]; lia];
      pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF;
      clear F0 FS STK MUc WMc
    end.
    do 13 zstep. zstep.
    release_frame F0' STK' (bv_unsigned sp - 112).
    match goal with H : rw_cells asegs _ _ [C8 (Z_to_bv 64 (dl_As L))] |- _ =>
      rewrite ESP in H; lazymatch type of H with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 112) in H by lia end;
      release_frame H STK' (bv_unsigned sp - 104) end.
    lazymatch type of FS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 104) in FS' by lia end.
    release_frame FS' STK' (bv_unsigned sp).
    zstep.
    apply evt_done. unfold compress_block_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [exact STK'|].
    rewrite EQF. tr_groupsAGs MUF.
    cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY. close_lens_sbF LENS.
  -
    do 15 zstep.
    destruct (Z.to_nat (ds_sym_next s)) as [|f] eqn:En; [lia|].
    remember (compress_block_loop (S f) s lfc ldl dfc ddl 0) as R eqn:ER.
    specialize (CBOK K).
    mv_group dsA_munch GA MUs. mv_group dsD_munch GD MUs. mv_groupGs Gpend MUs.
    pose proof (@EM_of_groups wsG hsG lbG _ _ _ GA GD Gpend ltac:(geo_facts; lia)) as EMH. clear GA GD Gpend MUs.
    assert (HBB : bv_unsigned (wz (ds_bi_buf s)) mod 2^16 = ds_bi_buf s mod 2^16) by apply lo16_unsigned_wz.
    assert (BYT : byt (ds_pending_buf s)) by exact PB0.
    assert (EX0 : upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) = s) by apply upd4_self.
    destruct (proj1 (rw_cells_app _ _ [_; _] _) FR) as [F0 F1]. destruct (proj1 (rw_cells_app _ _ [_] _) F1) as [F16 FS]. clear FR F1.
    match type of F16 with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -128 + 16) in F16 by (cbn; lia) end.
    match type of FS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -104) in FS by (cbn; lia) end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (AM1 : forall m', munch (Wem L lbG) mc m' -> wmono asegs mc m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (cbA_loop RT AF Σ L LAY INs INb ORlc ORxl ORbl ORdc ORxd ORbd f s lfc ldl dfc ddl LT DT pT nT pD nD R mc
                      (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 0 (wz (ds_bi_buf s)))
    end.
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. }
    1:{ eapply ct_readable_rebase; [exact RDL| exact MU| exact WM| exact SUB]. } 1:{ eapply ct_readable_rebase; [exact RDD| exact MU| exact WM| exact SUB]. }
    1:{ exact RLT1. } 1:{ exact RLT2. } 1:{ exact RDT1. } 1:{ exact RDT2. } 1:{ exact ALT. } 1:{ exact ADT. }
    1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. } 1:{ exact ORD. } 1:{ exact RD1. } 1:{ exact RD2. } 1:{ exact RLf. } 1:{ exact RDf. }
    1:{ exact RBV. } 1:{ lia. } 1:{ exact BYT. } 1:{ exact Rlb. } 1:{ exact Rsn1. } 1:{ exact Rsn2. } 1:{ lia. } 1:{ lia. }
    1:{ rewrite EX0. exact CBOK. } 1:{ rewrite EX0. exact ER. }
    match goal with E : R = upd4 s ?pb ?pd ?bb ?bv |- _ =>
      assert (EQF : compress_block s lfc ldl dfc ddl
                    = upd4 s (sbF_PB pb pd bb bv (arr_get lfc 256) (arr_get ldl 256)) (sbF_PD pd bv (arr_get ldl 256))
                             (sbF_BB bb bv (arr_get lfc 256) (arr_get ldl 256)) (sbF_BV bv (arr_get ldl 256)));
      [ unfold compress_block; rewrite (proj2 (Z.eqb_neq _ _) K); cbn [negb]; rewrite ?En; rewrite <- ER, E; unfold send_code, END_BLOCK; apply send_bits_sbF |]
    end.
    cbv zeta in ENDOK. rewrite (proj2 (Z.eqb_neq _ _) K) in ENDOK. cbn [negb] in ENDOK. rewrite ?En in ENDOK.
    match goal with E : R = upd4 s ?pb ?pd ?bb ?bv |- _ => rewrite E in ENDOK end.
    unfold END_BLOCK in ENDOK. apply sbs_ok_cons_flat in ENDOK. destruct ENDOK as (Rl & ROOM & _).
    unfold acbR.

    match goal with MUc : munch _ ?ma ?mb, WMc : wmono asegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport asegs _ _ _ _ _ F16) in MUc as F16'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia]; clear F16
    end.
    match goal with E : R = upd4 s ?pb ?pd ?bb ?bv, H : EM ?mm _ _ _ _ _ _ _ ?wr _, HWr : bv_unsigned ?wr mod _ = _, MUr : munch _ ?ma ?mm, WMr : wmono asegs ?ma ?mm
      |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      callA (cbA_S6 RT AF Σ L LAY INs INb s lfc ldl LT (arr_get lfc 256) (arr_get ldl 256) pT nT pb pd bb bv wr ma);
      [reflexivity| reflexivity| exact H| exact HWr| eassumption| exact MUr| exact WMr| exact AM1| | | | | | | | | | | | | | | | |]
    end.
    1:{ rewrite ESP. lazymatch goal with |- rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -128 + 16) by lia end. exact F16'. }
    1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. }
    1:{ eapply ct_readable_rebase; [exact RDL| | | exact SUB];
          [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| eassumption]]| eapply wmono_trans; [exact WM| eassumption]]. }
    1:{ exact RLT1. } 1:{ exact RLT2. } 1:{ exact ALT. } 1:{ exact ORT. } 1:{ exact RT1. } 1:{ exact RT2. }
    1:{ apply RLf. lia. } 1:{ exact Rl. } 1:{ assumption. } 1:{ assumption. } 1:{ exact ROOM. }
    clear F16' AM1.
    match goal with MUo : munch _ ?ma ?mb, WMo : wmono asegs ?ma ?mb, MUc : munch _ ?ma ?mc |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      clear MUo WMo; try match goal with H : mem_inv asegs mb |- _ => clear H end; try match goal with H : EM mb _ _ _ _ _ _ |- _ => clear H end
    end.
    match goal with H : EM ?mm _ _ _ _ _ _ _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof H as EMf end. pose proof EMf as (_ & _ & _ & LNF).
    match goal with HB : bv_unsigned ?wb mod _ = ?bb mod _ |- _ => lazymatch type of EMf with EM _ _ _ _ _ _ _ _ wb _ =>
      destruct (EM_to_groups _ _ _ _ _ _ _ bb _ EMf (le2_wz_mod _ _ HB) eq_refl) as (HA & HD & HP) end end.
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono asegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport asegs _ _ _ _ _ F0) in MUc as F0'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport asegs _ _ _ _ _ FS) in MUc as FS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (stk_transport_disjoint asegs _ _ _ _ _ STK) in MUc as STK'; [| exact WMc| cbn [disjoint_from]; lia];
      pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF;
      clear F0 FS STK MUc WMc
    end.
    do 13 zstep. zstep.
    release_frame F0' STK' (bv_unsigned sp - 112).
    match goal with H : rw_cells asegs _ _ [C8 (Z_to_bv 64 (dl_As L))] |- _ =>
      rewrite ESP in H; lazymatch type of H with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 112) in H by lia end;
      release_frame H STK' (bv_unsigned sp - 104) end.
    lazymatch type of FS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 104) in FS' by lia end.
    release_frame FS' STK' (bv_unsigned sp).
    zstep.
    apply evt_done. unfold compress_block_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [exact STK'|].
    rewrite EQF. tr_groupsAGs MUF.
    cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY. close_lens_sbF LENS.
Qed.
End CBS.
