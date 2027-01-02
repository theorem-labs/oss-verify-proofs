(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trinitA_w.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trinitA_w.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d9b74e579b6945811030d5d1c2c93800 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.FillWinModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dkit.slia_P_Z_dkit. (* slia pin (        applier):
  winner P/Z_dkit.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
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

Definition ZA_INIT_BLOCK : Z := (symaddr Symbols.Asan.s_init_block).
Definition IB_LOOP : Z := (symaddr (Symbols.Asan.s_init_block + 0x34)%Z).
Definition IB_DT : Z := (symaddr (Symbols.Asan.s_init_block + 0x70)%Z).
Definition IB_BT : Z := (symaddr (Symbols.Asan.s_init_block + 0x33c)%Z).
Definition IB_TAIL : Z := (symaddr (Symbols.Asan.s_init_block + 0x504)%Z).
Definition IB_CALL : Z := (symaddr (Symbols.Asan.s_init_block + 0x548)%Z).
Definition IB_RET : Z := (symaddr (Symbols.Asan.s_init_block + 0x54c)%Z).
Definition ZA_TR_INIT : Z := (symaddr Symbols.Asan.s__tr_init).

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_l0 := solve [ sp_c1; Zify.zify; xlia Lia.zchecker ].
Local Ltac sp_d1 :=
  first [ sp_l0
        | match goal with
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              lazymatch G with context [B] => lazymatch G with context [D] =>
                solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ] end end
          end
        | match goal with
          | H : _ \/ _ \/ _ |- _ => solve [ let K := fresh "spK" in destruct H as [K|[K|K]]; sp_l0 ]
          | H : _ <= ?B \/ _ <= ?D |- ?G =>
              first [ lazymatch G with context [B] => idtac end | lazymatch G with context [D] => idtac end ];
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          | H : _ \/ _ |- _ =>
              lazymatch type of H with _ <= _ \/ _ <= _ => fail | _ => idtac end;
              solve [ let K := fresh "spK" in destruct H as [K|K]; sp_l0 ]
          end ].
Local Ltac sp_cj :=
  idtac;
  lazymatch goal with
  | |- True => exact I
  | |- _ /\ _ => split; [ sp_d1 | sp_cj ]
  | |- _ => sp_d1
  end.
Local Ltac sp_orig :=
  first [ zify_prune; (first [ zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | Zify.zify; (xlia zchecker) ]) | Zify.zify; (xlia zchecker) ].
Local Ltac sp_on := idtac.
Local Ltac Lia.lia ::=
  idtac;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => solve [ sp_cj ]
    | |- _ <= _ \/ _ <= _ => solve [ sp_cj ]
    | |- _ => first [ solve [ sp_cj ]
                    | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                    | sp_orig ]
    end
  else sp_orig.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_clear_big;
  tryif sp_on then
    lazymatch goal with
    | |- (_ \/ _) /\ _ => first [ solve [ sp_cj ] |
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ <= _ \/ _ <= _ => first [ solve [ sp_cj ] |
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide; solve [ sp_cj ] ]
    | |- _ =>
    first [ solve [ sp_cj ]
          | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
          | Zify.zify; xlia Lia.zchecker
          | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
            first [ solve [ sp_cj ]
                  | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                    Zify.zify; xlia Lia.zchecker
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                    Zify.zify; xlia Lia.zchecker
                  | Zify.zify; xlia Lia.zchecker ] ]
    end
  else first [ Zify.zify; xlia Lia.zchecker
             | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
               first [
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                 Zify.zify; xlia Lia.zchecker
                  | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                       Zify.zify; xlia Lia.zchecker
                     | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac shz_sc ::=
  tryif sp_on then
    first [ reflexivity
          | solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
          | solve [ geo_facts; sp_c1; Zify.zify; xlia Lia.zchecker ] ]
  else first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Lemma AM_narrow : forall (RT : rt_sig) (Σ : rts RT) W W' (me m0 : mem),
  (forall m', munch W me m' -> wmono asegs me m' -> ART RT Σ m') -> munch W me m0 -> wmono asegs me m0 -> sub_fp W' W ->
  forall m', munch W' m0 m' -> wmono asegs m0 m' -> ART RT Σ m'.
Proof.
  intros RT Σ W W' me m0 AM MU WM SUB m' MU' WM'. apply AM; [| exact (wmono_trans asegs me m0 m' WM WM')].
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
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a4 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists a3 a5 a6 a7 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz IB_DT) fc None m' (seg_rom asegs)
    /\ munch [(dl_As L + 212, dl_As L + 2504)] m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
    /\ u8arr asegs m' (dl_As L + 212) (u16s (avct (arr_fill_nat fcA i n 0) dl 573)).

Lemma ib_loopA : forall (n : nat) (fcA dl : arr) (i : Z) (m0 : mem)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem),
  u8arr asegs m (dl_As L + 212) (u16s (avct fcA dl 573)) -> arr_len fcA = 573 ->
  0 <= i -> i + Z.of_nat n = 286 -> (1 <= n)%nat ->
  munch [(dl_As L + 212, dl_As L + 2504)] m0 m -> wmono asegs m0 m -> mem_inv asegs m ->
  (forall m', munch [(dl_As L + 212, dl_As L + 2504)] m0 m' -> wmono asegs m0 m' -> ART RT Σ m') ->
  a3 = wz (dl_As L + 212 + 2 * (2 * i)) -> a5 = a3 -> a6 = wz (Z.of_nat n) ->
  evt asegs (ib_loop_postA fcA dl i n ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 (wz SHB) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 (wz SHB) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz IB_LOOP) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  induction n as [|n IH]; intros until m; intros ARR LEN Hi Hn H1 MU WM MI AM -> -> ->; [lia|].
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _). unfold IB_LOOP.
  pose proof (avct_zlength fcA dl 573 ltac:(lia)) as LCT.
  ck3. sl.
  ct_store_fc ARR fcA dl 573 (dl_As L + 212) i 0 ltac:(reflexivity).
  zstep. zstep. zstep.
  destruct n as [|n].
  -
    zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; cbn in K; lia|].
    zstep. apply evt_done. unfold ib_loop_postA. do 5 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    cbn [arr_fill_nat]. exact ARR.
  - zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [|exfalso; cbn in K; lia].
    cbn [arr_fill_nat].
    eapply IH; try eassumption; try reflexivity; try lia; f_equal; lia.
Qed.

Definition ib_ph_postA (EXIT : Z) (W : list ivl) (x12' : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a4 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem) (P : mem -> Prop) : machine_state -> Prop :=
  fun ms' => exists a3 a5 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 x12' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz EXIT) fc None m' (seg_rom asegs)
    /\ munch W m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ P m'.

Lemma ib_dtA : forall (fcA dl : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem),
  u16arr asegs m (dl_As L + 2504) (avct fcA dl 61) -> arr_len fcA = 61 -> mem_inv asegs m ->
  (forall m', munch [(dl_As L + 2504, dl_As L + 2748)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  evt asegs (ib_ph_postA IB_BT [(dl_As L + 2504, dl_As L + 2748)] (wz (dl_As L + 2504)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz SHB) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               (fun m' => u16arr asegs m' (dl_As L + 2504) (avct (arr_fill fcA 0 30 0) dl 61)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz (dl_As L + 2504)) a3 (wz SHB) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz IB_DT) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR LEN MI AM. unfold IB_DT.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _).
  pose proof (munch_refl [(dl_As L + 2504, dl_As L + 2748)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  apply u16arr_to_cells in ARR. unfold avct in ARR. change (2 * 61) with 122 in ARR. rewrite zseq_122 in ARR. cbn [map c2s] in ARR.
  ck3. sl. zstep.
  Local Ltac sp_on ::= fail. do 29 (zstep; ck3; sl; zstep). Local Ltac sp_on ::= idtac.
  apply evt_done. unfold ib_ph_postA. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  rewrite avct_fill by lia. change (2 * 61) with 122. rewrite zseq_122. apply u16arr_of_cells. exact ARR.
Qed.

Lemma ib_btA : forall (fcA dl : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0)
    (m : mem),
  u16arr asegs m (dl_As L + 2748) (avct fcA dl 39) -> arr_len fcA = 39 -> mem_inv asegs m ->
  (forall m', munch [(dl_As L + 2748, dl_As L + 2904)] m m' -> wmono asegs m m' -> ART RT Σ m') ->
  evt asegs (ib_ph_postA IB_TAIL [(dl_As L + 2748, dl_As L + 2904)] (wz (dl_As L + 2504 + 316)) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz SHB) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
               (fun m' => u16arr asegs m' (dl_As L + 2748) (avct (arr_fill fcA 0 19 0) dl 39)))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (wz (dl_As L + 2504)) a3 (wz SHB) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz IB_BT) fc None m (seg_rom asegs)).
Proof using ALLOC AF INs LAY.
  intros until m. intros ARR LEN MI AM. unfold IB_BT.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & _).
  pose proof (munch_refl [(dl_As L + 2748, dl_As L + 2904)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  apply u16arr_to_cells in ARR. unfold avct in ARR. change (2 * 39) with 78 in ARR. rewrite zseq_78 in ARR. cbn [map c2s] in ARR.
  Local Ltac sp_on ::= fail. do 18 (zstep; ck3; sl; zstep). Local Ltac sp_on ::= idtac.
  zstep. ck3. sl. zstep.
  apply evt_done. unfold ib_ph_postA. do 3 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
  rewrite avct_fill by lia. change (2 * 39) with 78. rewrite zseq_78. apply u16arr_of_cells. exact ARR.
Qed.

Definition ib_w1_post (s : deflate_state) (lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a3 a5 a6 a7 t3 t4 t5 t6 : word) (j : list byte) (h0 h1 h2 h3 h4 : list byte) (m' : mem),
    ms' = MS (mkR (wz IB_RET) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 (wz (dl_As L + 5912)) (wz 0) (wz 20) a3 (wz SHB) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz e_asan_memset) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -16)
    /\ rw_cells asegs m' (bv_unsigned sp + -16) [CB 8 j; C8 ra]
    /\ dsA asegs m' L s /\ dsB haG asegs m' L s /\ dsC asegs m' L s
    /\ dlt asegs m' L (init_block s) /\ ddt asegs m' L (init_block s) /\ dbt asegs m' L (init_block s)
    /\ dblc asegs m' L s /\ dheap asegs m' L s /\ ddep asegs m' L s /\ dwinGs asegs m' L s wsG /\ dprevGs asegs m' L s wsG /\ dheadGs asegs m' L s hsG /\ dpendGs asegs m' L s lbG
    /\ rw_cells asegs m' (dl_As L + 5881) [CB 7 h0; C8 (wz (dl_Ab L + ds_lit_bufsize s)); C4 (wz (ds_lit_bufsize s)); C4 (wz 0); C4 (wz (ds_sym_end s)); CB 4 h1]
    /\ wr_at asegs m' (dl_As L + 5912) 20
    /\ rw_cells asegs m' (dl_As L + 5932) [C4 (wz (ds_insert s)); C2 (wz (ds_bi_buf s)); CB 2 h2; C4 (wz (ds_bi_valid s)); CB 4 h3; C4 (wz 0); C8 (wz (ds_high_water s)); CB 4 h4; C4 (wz 0)].

Lemma ib_w1 : forall (s : deflate_state) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTAGs haG asegs m L s wsG hsG lbG -> mem_inv asegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <=
    lo ->
  (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk asegs m lo (bv_unsigned sp) -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt asegs (ib_w1_post s lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_INIT_BLOCK) fc None m (seg_rom asegs)).
Proof using AF INs LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros ST MI CC HA LOW LV STK LO TOP. unfold ZA_INIT_BLOCK.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl asegs m) as WM.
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
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  unfold dlt, u16arr in Glt. pose proof (avct_zlength (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 573 ltac:(lia)) as LCTl.
  carve_frame 16%nat STK.

  zstep. zstep. zstep. zstep. zstep. clear G1. zstep. zstep. zstep. zstep. clear G2. zstep. zstep. zstep. zstep.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    callx (ib_loopA (Z.to_nat L_CODES) (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) 0 mm) drop Glt end.
  1:{ exact Glt. } 1:{ exact LNlt. } 1:{ lia. } 1:{ unfold L_CODES. lia. } 1:{ unfold L_CODES. lia. }
  1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ eassumption. }
  1:{ eapply (AM_narrow RT Σ _ _ m _ AM); [exact MU| exact WM| unfold sub_fp; cbn [outside]; intros; lia]. }
  1:{ f_equal. lia. } 1:{ reflexivity. } 1:{ reflexivity. }

  match goal with H : u8arr asegs ?mm (dl_As L + 212) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H into Glt' end. rewrite arr_fill_unfold in Glt'.
  pose proof (avct_zlength (arr_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) (ds_dyn_ltree_dl s) 573 ltac:(lia)) as LCTl'.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    mv_group ddt_munch Gdt MU1; clear MU1; unfold ddt in Gdt;
    callx (ib_dtA (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)) drop Gdt end.
  1:{ exact Gdt. } 1:{ exact LNdt. } 1:{ eassumption. }
  1:{ eapply (AM_narrow RT Σ _ _ m _ AM); [exact MU| exact WM| unfold sub_fp; cbn [outside]; intros; lia]. }

  match goal with H : u16arr asegs ?mm (dl_As L + 2504) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H into Gdt' end.
  unfold u16arr in Gdt'. pose proof (avct_zlength (arr_fill (ds_dyn_dtree_fc s) 0 30 0) (ds_dyn_dtree_dl s) 61 ltac:(lia)) as LCTd.
  mv_group dbt_munch Gbt MU2. clear MU2. unfold dbt in Gbt.
  callx (ib_btA (ds_bl_tree_fc s) (ds_bl_tree_dl s)) drop Gbt.
  1:{ exact Gbt. } 1:{ exact LNbt. } 1:{ eassumption. }
  1:{ eapply (AM_narrow RT Σ _ _ m _ AM); [exact MU| exact WM| unfold sub_fp; cbn [outside]; intros; lia]. }

  match goal with H : u16arr asegs ?mm (dl_As L + 2748) _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename H into Gbt' end.
  unfold u16arr in Gbt'. pose proof (avct_zlength (arr_fill (ds_bl_tree_fc s) 0 19 0) (ds_bl_tree_dl s) 39 ltac:(lia)) as LCTb.

  mv_group dsD_munch GD MU3. clear MU3. open_D GD.
  zstep. ck3. sl. zstep.
  pose proof (arr_len_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) as LNf.
  Local Ltac sp_on ::= fail. ct_store_fc Glt' (arr_fill (ds_dyn_ltree_fc s) 0 L_CODES 0) (ds_dyn_ltree_dl s) 573 (dl_As L + 212) 256 (wrap16 1) ltac:(reflexivity). Local Ltac sp_on ::= idtac.

  ck3. sl. zstep. zstep. zstep. zs. zstep. zstep.

  lazymatch type of GD with rw_cells _ ?mm ?A (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?rest) =>
    destruct (proj1 (Zh_kit.rw_cells_app mm A [c0; c1; c2; c3; c4; c5] rest) GD) as [GD1 GD23]; clear GD;
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in GD23 end.

  lazymatch type of GD23 with rw_cells _ ?mm ?A (?c0 :: ?c1 :: ?c2 :: ?rest) =>
    destruct (proj1 (Zh_kit.rw_cells_app mm A [c0; c1; c2] rest) GD23) as [GD2 GD3]; clear GD23;
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in GD3 end.
  replace (dl_As L + 5881 + Z.of_nat 31) with (dl_As L + 5912) in GD2 by lia.
  replace (dl_As L + 5881 + Z.of_nat 31 + Z.of_nat 20) with (dl_As L + 5932) in GD3 by lia.
  destruct GD2 as [_ WR2]. cbn [cells_size csize Nat.add] in WR2. change (Z.of_nat 20) with 20 in WR2.
  zstep. unfold IB_RET, e_asan_memset.
  apply evt_done. unfold ib_w1_post. do 11 eexists. exists (firstn 8 junk), hD0, hD1, hD2, hD3, hD4. eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. split; [exact FR|].
  tr_groupsAGs MUf.
  split; [exact GA|]. split; [exact GB|]. split; [exact GC|].
  split; [unfold dlt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; change END_BLOCK with 256; exact Glt'|].
  split; [unfold ddt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; exact Gdt'|].
  split; [unfold dbt, u16arr, init_block, set_Freq, set_tree_fc, tree_fc; dsred; exact Gbt'|].
  split; [exact Gblc|]. split; [exact Gheap|]. split; [exact Gdep|]. split; [exact Gwin|]. split; [exact Gprev|]. split; [exact Ghead|]. split; [exact Gpend|].
  split; [exact GD1|]. split; [exact WR2| exact GD3].

Qed.

Definition ib_w2_post (lo : Z) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m (seg_rom asegs)
             /\ stk asegs m lo (bv_unsigned sp).

Lemma ib_w2 : forall (lo : Z) (j : list byte)
    (ra x1 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  rw_cells asegs m (bv_unsigned sp + -16) [CB 8 j; C8 ra] -> stk asegs m lo (bv_unsigned sp + -16) -> mem_inv asegs m ->
  lo + 16 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP -> 0x7fff7f800000 <= lo ->
  evt asegs (ib_w2_post lo ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR x1 (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz IB_RET) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR STK MI LO TOP LOS. unfold IB_RET, USTACK_TOP in *.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
  apply evt_done. split; [reflexivity| exact STK].
Qed.

Definition ti_w_post (s : deflate_state) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (a1 a2 a4 a5 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 (wz SHB) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz ZA_INIT_BLOCK) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ DSTAGs haG asegs m' L (set_bi_valid (set_bi_buf s 0) 0) wsG hsG lbG.

Lemma ti_w : forall (s : deflate_state) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DSTiAGs haG asegs m L s wsG hsG lbG -> mem_inv asegs m -> client_consts m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <=
    lo ->
  (forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ)) ->
  stk asegs m lo (bv_unsigned sp) -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  evt asegs (ti_w_post s lo ra sp gp tp t0 t1 t2 s0 s1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_TR_INIT) fc None m (seg_rom asegs)).
Proof using AF INs LAY GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros until m. intros ST MI CC HA LOW LV STK LO TOP. unfold ZA_TR_INIT.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_As L + 2904, dl_As L + 2976); (dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY' ?GEOd ?SZd]; geo_facts. clear LAY'.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(left; reflexivity))) as (_ & Bb & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_As L, dl_As L + 5968)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  destruct GB as (d1 & d2 & d3 & d4 & d5 & d6 & hB1 & hB2 & hB3 & GB). unfold dsBi_cells in GB. open_D GD.
  carve_frame 16%nat STK.
  zstep. zstep. zstep. zstep. clear G1. zstep. clear G2. zstep. zstep.

  ck3. sl. zstep. zstep. zstep.
  ck3. sl. zstep. zstep. zstep. zs.
  ck3. sl. zstep. zstep. zstep.
  ck3. sl. zstep. zstep. zstep. zs.
  ck3. sl. zstep. zstep. zstep.
  ck3. sl. zstep. zstep. zs. zstep. zstep. zs.

  ck3. sl. zs. zstep.
  ck3. sl. zs. zstep.
  ck3. sl. zs. (* 1.4: _tr_init also clears bi_used (+5944, a junk cell of the 1.4 dsD): one more checked store *)

  zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.

  apply evt_done. unfold ti_w_post. do 5 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  tr_groupsAGs MUf.
  constructor; [exact GA| exists hB1, hB2, hB3; unfold dsB_cells; cbn [di_sl di_sd di_sbl haG]; unfold ZA_SL_DESC,
    ZA_SD_DESC, ZA_SBL_DESC; dsred; close_cells GB| exact GC
               | do 5 eexists; unfold dsD_cells; dsred; close_cells GD
               | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev| exact Ghead| exact Gpend
               | close_lens_with LENS ltac:(idtac)| exact LAY| assumption| assumption].

Qed.
End IB.
Arguments ib_w1_post : clear implicits. Arguments ib_w1_post {ALLOC}.
Arguments ti_w_post : clear implicits. Arguments ti_w_post {ALLOC}.
