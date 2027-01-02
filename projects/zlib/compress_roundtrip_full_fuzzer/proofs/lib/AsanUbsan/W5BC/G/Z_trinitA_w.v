(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trinitA_w.v md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5b-carry P4 (          ): W5B/A/Z_trinitA_w.v from live:BOBB/Z_trinitA_w.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 8504a739165c7e5e59914fc40831bce1 *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.W5B.SliaPin.S_P_Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBLib.ZZExN.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (
  applier): winner P/Z_dkit.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).

Definition ZA_INIT_BLOCK : Z := 0x96ef0.
Definition IB_LOOP : Z := 0x96f34.
Definition IB_DT : Z := 0x96f70.
Definition IB_BT : Z := 0x97324.
Definition IB_TAIL : Z := 0x97584.
Definition IB_TRAP : Z := 0x97608.
Definition ZA_TR_INIT : Z := 0x96d4c.

Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Lemma AM_narrow : forall (RT : rt_sig) (Σ : rts RT) W W' (me m0 : mem),
  (forall m', munch W me m' -> wmono bosegs me m' -> ART RT Σ m') -> munch W me m0 -> wmono bosegs me m0 -> sub_fp W' W ->
  forall m', munch W' m0 m' -> wmono bosegs m0 m' -> ART RT Σ m'.
Proof.
  intros RT Σ W W' me m0 AM MU WM SUB m' MU' WM'. apply AM; [| exact (wmono_trans bosegs me m0 m' WM WM')].
  apply (munch_trans W me m0 m' MU). exact (munch_weaken W' W m0 m' SUB MU').
Qed.

Section IB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis INs : In (dl_As L, 5968) (rt_live RT Σ).

Definition ib_loop_postA (fcA dl : arr) (i : Z) (n : nat)
    (ra sp gp tp t2 s0 s1 a0 a1 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a3 a4 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz IB_DT) fc None m' (seg_rom bosegs)
    /\ munch [(dl_As L + 212, dl_As L + 2504)] m0 m' /\ wmono bosegs m0 m' /\ mem_inv bosegs m'
    /\ u8arr bosegs m' (dl_As L + 212) (u16s (avct (arr_fill_nat fcA i n 0) dl 573)).

Lemma ib_loopA : forall (n : nat) (fcA dl : arr) (i : Z) (m0 : mem)
    (ra sp gp tp t1 t2 s0 s1 a0 a1 a2 a3 a4 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem),
  u8arr bosegs m (dl_As L + 212) (u16s (avct fcA dl 573)) -> arr_len fcA = 573 ->
  0 <= i -> i + Z.of_nat n = 286 -> (1 <= n)%nat ->
  munch [(dl_As L + 212, dl_As L + 2504)] m0 m -> wmono bosegs m0 m -> mem_inv bosegs m ->
  (forall m', munch [(dl_As L + 212, dl_As L + 2504)] m0 m' -> wmono bosegs m0 m' -> ART RT Σ m') ->
  a4 = wz (4 * i) ->
  evt bosegs (ib_loop_postA fcA dl i n ra sp gp tp t2 s0 s1 a0 a1 a2 (wz SHB) (wz (dl_As L + 212)) (wz (18446744073709551615 - (dl_As L + 212)))
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (mkR ra sp gp tp (wz 1144) t1 t2 s0 s1 a0 a1 a2 a3 a4 (wz SHB) (wz (dl_As L + 212)) (wz (18446744073709551615 - (dl_As L + 212)))
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz IB_LOOP) fc None m (seg_rom bosegs)).
Proof using ALLOC AF INs LAY.
  induction n as [|n IH]; intros until m; intros ARR LEN Hi Hn H1 MU WM MI AM ->; [lia|].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _). unfold IB_LOOP.
  pose proof (avct_zlength fcA dl 573 ltac:(lia)) as LCT.
  gF. zstep.
  ck3. sl. zstep.
  ct_store_fc ARR fcA dl 573 (dl_As L + 212) i 0 ltac:(reflexivity).
  destruct n as [|n].
  -
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; cbn in K; lia|].
    zstep. apply evt_done. unfold ib_loop_postA. exn_5.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    cbn [arr_fill_nat]. exact ARR.
  - zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [|exfalso; cbn in K; lia].
    cbn [arr_fill_nat].
    eapply IH; try eassumption; try reflexivity; try lia; f_equal; lia.
Qed.

Definition ib_ph_postA (EXIT : Z) (W : list ivl) (x12' : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a5 a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem) (P : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists a3 a4 a7 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 x12' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz EXIT) fc None m' (seg_rom bosegs)
    /\ munch W m m' /\ wmono bosegs m m' /\ mem_inv bosegs m' /\ P m'.

Lemma ib_dtA : forall (fcA dl : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem),
  u16arr bosegs m (dl_As L + 2504) (avct fcA dl 61) -> arr_len fcA = 61 -> mem_inv bosegs m ->
  (forall m', munch [(dl_As L + 2504, dl_As L + 2748)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  evt bosegs (ib_ph_postA IB_BT [(dl_As L + 2504, dl_As L + 2748)] (wz (dl_As L + 2504)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz SHB) a6 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               (fun m' => u16arr bosegs m' (dl_As L + 2504) (avct (arr_fill fcA 0 30 0) dl 61)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz (dl_As L + 2504)) a3 a4 (wz SHB) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz IB_DT) fc None m (seg_rom bosegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR LEN MI AM. unfold IB_DT.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _).
  pose proof (munch_refl [(dl_As L + 2504, dl_As L + 2748)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  apply u16arr_to_cells in ARR. unfold avct in ARR. change (2 * 61) with 122 in ARR. rewrite zseq_122 in ARR. cbn [map c2s] in ARR.
  ck3. sl. zstep. zstep. gN.
  do 28 (zstep; ck3; sl; zstep; zstep; gN).
  zstep. ck3. sl. zstep.
  apply evt_done. unfold ib_ph_postA. exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  rewrite avct_fill by lia. change (2 * 61) with 122. rewrite zseq_122. apply u16arr_of_cells. exact ARR.
Qed.

Lemma ib_btA : forall (fcA dl : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem),
  u16arr bosegs m (dl_As L + 2748) (avct fcA dl 39) -> arr_len fcA = 39 -> mem_inv bosegs m ->
  (forall m', munch [(dl_As L + 2748, dl_As L + 2904)] m m' -> wmono bosegs m m' -> ART RT Σ m') ->
  evt bosegs (ib_ph_postA IB_TAIL [(dl_As L + 2748, dl_As L + 2904)] (wz (dl_As L + 2504 + 316)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz SHB) (wz (dl_As L + 212)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               (fun m' => u16arr bosegs m' (dl_As L + 2748) (avct (arr_fill fcA 0 19 0) dl 39)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz (dl_As L + 2504)) a3 a4 (wz SHB) (wz (dl_As L + 212)) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz IB_BT) fc None m (seg_rom bosegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR LEN MI AM. unfold IB_BT.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _).
  pose proof (munch_refl [(dl_As L + 2748, dl_As L + 2904)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  apply u16arr_to_cells in ARR. unfold avct in ARR. change (2 * 39) with 78 in ARR. rewrite zseq_78 in ARR. cbn [map c2s] in ARR.
  do 19 (zstep; ck3; sl; zstep; zstep; gN).
  apply evt_done. unfold ib_ph_postA. exn_4. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  rewrite avct_fill by lia. change (2 * 39) with 78. rewrite zseq_78. apply u16arr_of_cells. exact ARR.
Qed.

Definition ib_w_post (s : deflate_state) (lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bosegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ stk bosegs m' lo (bv_unsigned sp)
    /\ DSTAGs haG bosegs m' L (init_block s) wsG hsG lbG.

Lemma ib_w : forall (s : deflate_state) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTAGs haG bosegs m L s wsG hsG lbG -> mem_inv bosegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <=
    lo ->
  (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk bosegs m lo (bv_unsigned sp) -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt bosegs (ib_w_post s lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_INIT_BLOCK) fc None m (seg_rom bosegs)).
Proof using AF INs LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros ST MI CC HA LOW LV STK LO TOP. unfold ZA_INIT_BLOCK.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L + 212, dl_As L + 2904); (dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L + 212, dl_As L + 2504)] m) as MU1.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L + 212, dl_As L + 2748)] m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L + 212, dl_As L + 2904)] m) as MU3.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY' ?GEOd ?SZd]; geo_facts. clear LAY'.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (lnag_ltf _ LENS) as LNlt. pose proof (lnag_dtf _ LENS) as LNdt. pose proof (lnag_btf _ LENS) as LNbt.
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(left; reflexivity))) as (_ & Bb & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  unfold dlt, u16arr in Glt. pose proof (avct_zlength (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573 ltac:(lia)) as LCTl.
  carve_frame 16%nat STK.

  zstep. zstep. zstep. zs2. al8 (dl_As L). gF.
  zstep. zstep. zstep. zstep. zstep. clear G1. zstep. zstep. zstep. zstep. clear G2. zstep. zstep. rewrite (zb_lxor_ones (dl_As L + 212)) by lia. zstep.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (ib_loopA (Z.to_nat L_CODES) (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 0 mm) drop Glt end.
  1:{ exact Glt. } 1:{ exact LNlt. } 1:{ lia. } 1:{ unfold L_CODES. lia. } 1:{ unfold L_CODES. lia. }
  1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ eassumption. }
  1:{ eapply (AM_narrow RT Σ _ _ m _ AM); [exact MU| exact WM| unfold sub_fp; cbn [outside]; intros; lia]. }
  1:{ f_equal. }

  match goal with H : u8arr bosegs ?mm (dl_As L + 212) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H into Glt' end. rewrite arr_fill_unfold in Glt'.
  pose proof (avct_zlength (arr_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) (ds_dyn_ltree_dl s) 573 ltac:(lia)) as LCTl'.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    mv_group ddt_munch Gdt MU1; clear MU1; unfold ddt in Gdt;
    callx (ib_dtA (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)) drop Gdt end.
  1:{ exact Gdt. } 1:{ exact LNdt. } 1:{ eassumption. }
  1:{ eapply (AM_narrow RT Σ _ _ m _ AM); [exact MU| exact WM| unfold sub_fp; cbn [outside]; intros; lia]. }

  match goal with H : u16arr bosegs ?mm (dl_As L + 2504) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H into Gdt' end.
  unfold u16arr in Gdt'. pose proof (avct_zlength (arr_fill (ds_dyn_dtree_fc s) 0 30 0) (ds_dyn_dtree_dl s) 61 ltac:(lia)) as LCTd.
  mv_group dbt_munch Gbt MU2. clear MU2. unfold dbt in Gbt.
  callx (ib_btA (ds_bl_tree_fc s) (ds_bl_tree_dl s)) drop Gbt.
  1:{ exact Gbt. } 1:{ exact LNbt. } 1:{ eassumption. }
  1:{ eapply (AM_narrow RT Σ _ _ m _ AM); [exact MU| exact WM| unfold sub_fp; cbn [outside]; intros; lia]. }

  match goal with H : u16arr bosegs ?mm (dl_As L + 2748) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H into Gbt' end.
  unfold u16arr in Gbt'. pose proof (avct_zlength (arr_fill (ds_bl_tree_fc s) 0 19 0) (ds_bl_tree_dl s) 39 ltac:(lia)) as LCTb.
  unfold IB_TAIL.

  mv_group dsD_munch GD MU3. clear MU3. open_D GD.
  zstep. ck3. sl. zstep.
  pose proof (arr_len_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) as LNf.
  ct_store_fc Glt' (arr_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) (ds_dyn_ltree_dl s) 573 (dl_As L + 212) 256 (wrap16 1) ltac:(reflexivity).

  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  ck3. sl. zs.

  zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
  apply evt_done. unfold ib_w_post. exn_15. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  tr_groupsAGs MUf.
  constructor; [exact GA| exact GB| exact GC
               | eexists _, _, _, _, _; unfold dsD_cells, init_block, set_Freq, set_tree_fc, tree_fc; dsred; close_cells GD
               | unfold dlt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; change END_BLOCK with 256; exact Glt'
               | unfold ddt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; exact Gdt'
               | unfold dbt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; exact Gbt'
               | exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
               | destruct LENS; constructor; unfold init_block, set_Freq, set_tree_fc, tree_fc; dsred;
                   repeat lazymatch goal with
                     | |- arr_len (arr_set _ _ _) = _ => rewrite arr_len_set
                     | |- arr_len (arr_fill _ _ _ _) = _ => rewrite arr_len_fill
                     end; assumption| exact LAY| assumption| assumption].
Qed.

Definition ti_w_post (s : deflate_state) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (a1 a2 a4 a5 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 (wz SHB) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz ZA_INIT_BLOCK) fc None m' (seg_rom bosegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' /\ wmono bosegs m m' /\ mem_inv bosegs m'
    /\ stk bosegs m' lo (bv_unsigned sp)
    /\ DSTAGs haG bosegs m' L (set_bi_valid (set_bi_buf s 0) 0) wsG hsG lbG.

Lemma ti_w : forall (s : deflate_state) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTiAGs haG bosegs m L s wsG hsG lbG -> mem_inv bosegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN
    <= lo ->
  (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk bosegs m lo (bv_unsigned sp) -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt bosegs (ti_w_post s lo ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_TR_INIT) fc None m (seg_rom bosegs)).
Proof using AF INs LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros ST MI CC HA LOW LV STK LO TOP. unfold ZA_TR_INIT.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl bosegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L + 2904, dl_As L + 2976); (dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY' ?GEOd ?SZd]; geo_facts. clear LAY'.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(left; reflexivity))) as (_ & Bb & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' -> wmono bosegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  destruct GB as (d1 & d2 & d3 & d4 & d5 & d6 & hB1 & hB2 & hB3 & GB). unfold dsBi_cells in GB. open_D GD.
  carve_frame 16%nat STK.
  zstep. zstep. gF. zs2. al8 (dl_As L). gF.
  zstep. zstep. clear G1. zstep. clear G2. zstep. zstep.

  ck3. sl. zstep. zstep. zstep.
  ck3. sl. zstep. zstep. zstep. zs.
  ck3. sl. zstep. zstep. zstep.
  ck3. sl. zstep. zstep. zstep. zs.
  ck3. sl. zstep. zstep. zstep.
  ck3. sl. zstep. zstep. zs. zstep. zstep. zs.

  ck3. sl. zs. zstep.
  ck3. sl. zs. zstep.
  ck3. sl. zs. (*         1.4 (B): _tr_init also clears bi_used (+5944, a junk cell of the 1.4 dsD) at         ..
                         : one more checked store, as the ASan 1.4 edition *)

  zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.

  apply evt_done. unfold ti_w_post. exn_5.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  tr_groupsAGs MUf.
  constructor; [exact GA| exists hB1, hB2, hB3; unfold dsB_cells; cbn [di_sl di_sd di_sbl haG]; unfold ZA_SL_DESC,
    ZA_SD_DESC, ZA_SBL_DESC; dsred; close_cells GB| exact GC
               | do 5 eexists; unfold dsD_cells; dsred; close_cells GD
               | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
               | close_lens_with LENS ltac:(idtac)| exact LAY| assumption| assumption].
Qed.
End IB.
Arguments ib_w_post : clear implicits. Arguments ib_w_post {ALLOC}.
Arguments ti_w_post : clear implicits. Arguments ti_w_post {ALLOC}.
