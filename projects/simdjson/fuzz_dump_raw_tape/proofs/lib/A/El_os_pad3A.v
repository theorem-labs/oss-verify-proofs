(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.simdjson.fuzz_dump_raw_tape.lib.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.simdjson.fuzz_dump_raw_tape.lib.Lib Require Import Tac Arr Bytes ImageA RzCPS SysStep StoreFast FP ZBridge.
From OSSVerify.Proofs.simdjson.fuzz_dump_raw_tape.lib.P Require Import Str_tac Sj_num_walk Sj_stage1_kit Pj_os_kit.
From OSSVerify.Proofs.simdjson.fuzz_dump_raw_tape.lib Require Import A.Layout A.Shadow A.RT_iface A.RT_iface2 A.D_defs A.D_kit A.D_clx A.D_rlkit A.D_libiface A.I_lkit A.Sj_akit A.Sj_acps A.Sj_hkit A.Atp_fzwA
     B.Pj_lftoi1A A.Pj_defsA A.Pj_os_defsA A.Pj_os_put1A A.Pj_os_put3A.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz z := (Z_to_bv 64 z) (only parsing).

Definition pad_mid0X (S sp2 lo OS BUF N FILL : Z) (ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop := fun ms =>
  exists (m1 : mem) (a1' a2' : word) (j0 j1 j2 j4 j5 j6 : list byte),
    ms = entry_st (wz 0xb1a88) (wz sp2) gp tp t0 t1 t2 (wz S) (wz sp2) (wz 96) a1' a2' (wz (BUF + N)) (wz (OS + 136)) (wz FILL) a6 a7
                  s2 (wz OS) (wz SHB) (wz FILL) (wz (OS + 136)) s7 (wz BUF) (wz BUF) s10 s11 t3 t4 t5 t6 F fc e_stack_malloc_1 m1
    /\ munch [(sp2, S)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo sp2
    /\ rw_cells asegs m1 sp2 (pad_locals0 j0 j1 j2 (BUF + N) j4 j5 j6)
    /\ stk asegs m1 (sp2 + 56) (S - 104)
    /\ rw_cells asegs m1 (S - 104) (fa_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).

Lemma pad_walk0_un : forall (S lo OS BUF N FILL : Z) (ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo S -> lo <= S - 176 -> 0x6c2000 <= lo -> S < 2^63 -> S mod 32 = 16 ->
  0 <= OS -> OS + 288 < 2^64 -> 0 <= BUF -> BUF + N < 2^64 -> 0 <= N -> 0 <= FILL < 2^64 ->
  client_consts m -> mem_inv asegs m ->
  evt asegs (pad_mid0X S (S - 176) lo OS BUF N FILL ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a6 a7 t3 t4 t5 t6 F fc m)
    (entry_st ra (wz S) gp tp t0 t1 t2 s0 s1 (wz OS) (wz BUF) (wz BUF) (wz (BUF + N)) (wz (OS + 136)) (wz FILL) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc PJ_PADOUT_A m).
Proof.
  intros until m. intros ST LO GLO SPH S32 OR OH BR BH NR FR0 (G1 & G2 & G3 & G4) MI.
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar, g_detect_stack_use_after_return, SHB in *.
  unfold entry_st, PJ_PADOUT_A, e_stack_malloc_1, pad_mid0X, fa_saved, pad_locals0.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(S - 176, S)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  zstep.
  carve_frame 176%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 176 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  repeat match type of FR with context [CB ?k ?t] => lazymatch t with firstn _ _ => idtac end; let j := fresh "j" in set (j := t) in FR; clearbody j end.
  lstep. do 13 zstep. zstep. zstep.
  rewrite (land_m32 (S + -160)) by lia.
  replace (32 * ((S + -160) / 32)) with (S + -176) by (Z.div_mod_to_equations; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 (S + -176)) = S + -176) by (apply unsigned_lit; lia).
  do 3 zstep. lstep. do 6 zstep. step. rewrite (sx32_small 1) by lia. zstep. zstep. zstep. if_false. zstep. zstep.

  lazymatch type of FR with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: ?rest) =>
    change (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?c4 :: ?c5 :: ?c6 :: ?c7 :: ?c8 :: rest) with ([c0; c1; c2; c3; c4; c5; c6] ++ [c7; c8] ++ rest) in FR end.
  apply rw_cells_app in FR. destruct FR as [FRl FR]. apply rw_cells_app in FR. destruct FR as [FRp FRs].
  cbn [cells_size csize Nat.add] in FRp, FRs.
  apply (rw_cells_forget_C8 asegs _ _ [_; _] _ _) in FRl. cbn [app] in FRl.
  replace (S + -176 + Z.of_nat 56 + Z.of_nat 16) with (S - 104) in FRs by lia.
  pose proof (wr_at_stk _ _ _ (rw_cells_wr_at asegs _ _ _ 16 FRp ltac:(cbn; lia))) as STp.
  replace (S + -176 + Z.of_nat 56 + 16) with (S - 104) in STp by lia.
  replace (S + -176 + Z.of_nat 56) with (S - 176 + 56) in STp by lia.
  replace (S + -176) with (S - 176) in * by lia.
  apply evt_done. do 9 eexists. split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact ST|]. split; [exact FRl|].
  split; [| exact FRs].
  match goal with |- stk _ _ ?a ?b => replace a with (S - 176 + 56) by lia; replace b with (S - 104) by lia end. exact STp.
Qed.

Lemma pad_walk0X : forall (S lo OS BUF N FILL : Z) (ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo S -> lo <= S - 176 -> 0x6c2000 <= lo -> S < 2^63 -> S mod 16 = 0 ->
  0 <= OS -> OS + 288 < 2^64 -> 0 <= BUF -> BUF + N < 2^64 -> 0 <= N -> 0 <= FILL < 2^64 ->
  client_consts m -> mem_inv asegs m ->
  exists sp2, S - 176 <= sp2 <= S - 160 /\ sp2 mod 32 = 0 /\
    evt asegs (pad_mid0X S sp2 lo OS BUF N FILL ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a6 a7 t3 t4 t5 t6 F fc m)
      (entry_st ra (wz S) gp tp t0 t1 t2 s0 s1 (wz OS) (wz BUF) (wz BUF) (wz (BUF + N)) (wz (OS + 136)) (wz FILL) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc PJ_PADOUT_A m).
Proof.
  intros until m. intros ST LO GLO SPH S16 OR OH BR BH NR FR0 CC MI.
  assert (C : S mod 32 = 0 \/ S mod 32 = 16) by (Z.div_mod_to_equations; lia).
  destruct C as [C|C].
  - exists (S - 160). split; [lia|]. split; [Z.div_mod_to_equations; lia|].
    exact (pad_walk0 S lo OS BUF N FILL ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a6 a7 t3 t4 t5 t6 F fc m ST ltac:(lia) GLO SPH C OR OH BR BH NR FR0 CC MI).
  - exists (S - 176). split; [lia|]. split; [Z.div_mod_to_equations; lia|].
    exact (pad_walk0_un S lo OS BUF N FILL ra gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a6 a7 t3 t4 t5 t6 F fc m ST LO GLO SPH C OR OH BR BH NR FR0 CC MI).
Qed.

Lemma pad_segAX : forall (S sp2 f OS BUF N FILL lo : Z) (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s7 s10 s11 t3 t4 t5 t6 : word)
    (j0 j1 j2 j4 j5 j6 h0 h1 h2 : list byte) (ls : list (list byte)) F fc (m : mem),
  length ls = 16%nat ->
  0 < f -> f + 128 <= lo -> 0xd8400 <= f / 8 -> f / 8 + 2147450880 + 16 <= lo -> (f + 128 <= f / 8 + 2147450880 \/ f / 8 + 2147450880 + 16 <= f) ->
  0 < OS -> OS + 288 <= lo -> OS mod 16 = 0 -> OS / 8 + 2147450880 + 37 <= lo ->
  (OS + 288 <= f \/ f + 128 <= OS) -> (f + 128 <= OS / 8 + 2147450880 \/ (OS + 288) / 8 + 2147450880 <= f) ->
  (OS + 288 <= f / 8 + 2147450880 \/ f / 8 + 2147450880 + 16 <= OS) ->
  0x7fff7f800000 <= lo -> lo <= sp2 -> S - 176 <= sp2 <= S - 160 -> S < 2^63 -> 0 < BUF -> 0 <= N -> BUF + N < 2^63 -> 0 <= FILL < 256 ->
  bytes_at asegs m (OS / 8 + 2147450880) (repeat z8 36) ->
  rw_cells asegs m sp2 (pad_locals0 j0 j1 j2 (BUF + N) j4 j5 j6) -> rw_cells asegs m (OS + 160) [C8 (wz 0)] ->
  rw_cells asegs m f [CB 8 h0; CB 8 h1; CB 8 h2] -> rw_cells asegs m (f / 8 + 2147450880) (map (fun l => CB 1 l) ls) ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem),
      ms = MS (mkR (wz 0xb1a88) (wz sp2) gp tp t0 t1 t2 (wz S) (wz sp2) (wz (BUF + N)) (wz BUF) (wz 0xb1a04) (wz (-13)) (wz (-8)) a5 a6 a7
                   (wz f) (wz OS) (wz 2147450880) (wz N) (wz (OS + 160)) (wz 0) (wz 0) (wz 0) (wz (f / 8 + 2147450880)) (wz f) t3 t4 t5 t6)
              F (wz 0xb1c64) fc None m1 (seg_rom asegs)
      /\ munch [(sp2, sp2 + 56); (f, f + 24); (f / 8 + 2147450880, f / 8 + 2147450880 + 16)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1
      /\ rw_cells asegs m1 sp2 [C8 (wz ((OS + 160) / 8 + 2147450880)); C8 (wz BUF); C8 (wz (OS / 8)); C8 (wz (BUF + N)); CB 8 j4; CB 8 j5; C8 (wz f)]
      /\ rw_cells asegs m1 (OS + 160) [C8 (wz 0)]
      /\ rw_cells asegs m1 f [C8 (wz 0x41b58ab3); C8 (wz 0x16a82); C8 (wz 0xb1a04)]
      /\ rw_cells asegs m1 (f / 8 + 2147450880) (map C1 pad_sh12 ++ map (fun l => CB 1 l) (skipn 12 ls)))
    (MS (mkR (wz 0xb1a88) (wz sp2) gp tp t0 t1 t2 (wz S) (wz sp2) (wz f) a1 a2 a3 a4 a5 a6 a7
             s2 (wz OS) (wz 2147450880) (wz FILL) (wz (OS + 136)) s7 (wz BUF) (wz BUF) s10 s11 t3 t4 t5 t6)
        F (wz 0xb1a88) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros LS F0 FLO FD8 SLO SEP O0 OLO O16 OSLO OF OSH OSH2 LOW LSP SP2R SPH B0 N0 BNH FIR SHZ0 FRl WID FH FS MI.
  do 16 (destruct ls as [|? ls]; [discriminate LS|]). destruct ls; [| discriminate LS]. clear LS.
  unfold pad_sh12, pad_locals0 in *. cbn [map app repeat skipn] in *.
  pose proof (munch_refl [(sp2, sp2 + 56); (f, f + 24); (f / 8 + 2147450880, f / 8 + 2147450880 + 16)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (ES : bv_unsigned (Z_to_bv 64 sp2) = sp2) by (apply unsigned_lit; lia).
  assert (EF : bv_unsigned (Z_to_bv 64 f) = f) by (apply unsigned_lit; lia).
  assert (EO : bv_unsigned (Z_to_bv 64 (OS + 160)) = OS + 160) by (apply unsigned_lit; lia).
  assert (ESH : bv_unsigned (Z_to_bv 64 (f / 8 + 2147450880)) = f / 8 + 2147450880) by (apply unsigned_lit; lia).
  assert (SHZ : forall m', munch [(sp2, sp2 + 56); (f, f + 24); (f / 8 + 2147450880, f / 8 + 2147450880 + 16)] m m' -> wmono asegs m m' -> shz m' OS 288).
  { intros m' MU' _. change 288 with (8 * Z.of_nat 36). apply (shz_of_zero_run m' OS 36); [clear - O16; Z.div_mod_to_equations; lia| lia|].
    eapply bytes_at_agree; [exact SHZ0|]. apply (agree_of_munch _ _ _ _ MU'). intros x Hx. rewrite repeat_length in Hx. cbn [outside]. unfold shad, SHB in *.
    clear - Hx OSLO LSP OSH OF FD8 F0 O0. split; [| split; [| split; [| exact I]]]; Z.div_mod_to_equations; lia. }
  change (id (bytes_at asegs m (OS / 8 + 2147450880) (repeat z8 36))) in SHZ0.
  do 3 zstep.
  zstep. if_cases K0; zify_cond K0; [| exfalso; lia].
  lstep.
  do 3 zstep. zstep. rewrite shr3_div. do 5 zstep.
  do 3 lstep.
  zstep. zstep.
  do 12 ls.
  zstep. if_cases K1; zify_cond K1; [exfalso; lia|].
  zstep.    replace (OS + 136 + 24) with (OS + 160) by lia.
  zstep. rewrite shr3_div. zstep.
  lstep.
  shz_pose SHZ (OS + 160). zstep. shz_norm. zstep. if_false.
  zstep.
  lstep.
  zstep.    replace (BUF - BUF) with 0 by lia.
  zstep. rewrite shr3_div. lstep.
  zstep. if_true.
  zstep.
  zstep.    replace (BUF + N - BUF) with N by lia.
  zstep.
  zstep.
  zstep.
  zstep.
  replace (Z.lxor N 9223372036854775808 <? 9223372036854775808)%Z with false
    by (symmetry; apply Z.ltb_ge; change 9223372036854775808%Z with (2^63)%Z; rewrite zb_lxor_pow2_small by lia; lia).
  cbn [Z.b2z]. change ((0 - 0) mod 18446744073709551616)%Z with 0%Z. rewrite Z.land_0_l.
  zstep. if_true.
  zstep. zstep.
  zstep.    replace (BUF + N - BUF) with N by lia.
  apply evt_done. eexists. split; [cbv delta [mkR]; reflexivity|].
  split; [eapply munch_weaken; [| exact MU]; intros x Hx; cbn [outside] in *; lia|]. split; [exact WM|]. split; [eassumption|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. eassumption.
Qed.

Lemma pad_segBX : forall (S sp2 f OS BUF N lo : Z) (gp tp t0 t1 t2 a5 a6 a7 t3 t4 t5 t6 : word) (j4 j5 : list byte) F fc (m : mem),
  0 < f -> f + 128 < 2^63 -> 0 < OS -> OS + 288 < 2^63 -> OS mod 16 = 0 -> 0 <= sp2 -> S - 176 <= sp2 <= S - 160 -> S < 2^63 -> 0 < BUF -> BUF + N < 2^63 -> 0 < N < 2^63 ->
  shz m OS 288 -> shz m PJ_NULSB_VT_A 24 ->
  rw_cells asegs m sp2 [C8 (wz ((OS + 160) / 8 + 2147450880)); C8 (wz BUF); C8 (wz (OS / 8)); C8 (wz (BUF + N)); CB 8 j4; CB 8 j5; C8 (wz f)] ->
  rw_cells asegs m OS [C8 (wz PJ_SB_VPTR_A)] ->
  ro_cells asegs m PJ_NULSB_VT_A [C8 (wz PJ_XSPUTN_A); C8 (wz PJ_OVERFLOW_A); C8 (wz 8)] ->
  mem_inv asegs m ->
  evt asegs (eq (MS (mkR (wz 0xb1ca0) (wz sp2) gp tp t0 t1 t2 (wz S) (wz sp2) (wz OS) (wz BUF) (wz N) (wz PJ_XSPUTN_A) (wz (-8)) a5 a6 a7
                        (wz f) (wz OS) (wz 2147450880) (wz N) (wz (OS + 160)) (wz 0) (wz 0) (wz 0) (wz (f / 8 + 2147450880)) (wz f) t3 t4 t5 t6)
                   F (wz PJ_XSPUTN_A) fc None m (seg_rom asegs)))
    (MS (mkR (wz 0xb1a88) (wz sp2) gp tp t0 t1 t2 (wz S) (wz sp2) (wz (BUF + N)) (wz BUF) (wz 0xb1a04) (wz (-13)) (wz (-8)) a5 a6 a7
             (wz f) (wz OS) (wz 2147450880) (wz N) (wz (OS + 160)) (wz 0) (wz 0) (wz 0) (wz (f / 8 + 2147450880)) (wz f) t3 t4 t5 t6)
        F (wz 0xb1c64) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros F0 FH O0 OH O16 S0 SP2R SPH B0 BNH NR SHZ0 SHV FRl SB VT MI.
  unfold PJ_NULSB_VT_A, PJ_XSPUTN_A, PJ_OVERFLOW_A, PJ_SB_VPTR_A in *.
  assert (ES : bv_unsigned (Z_to_bv 64 sp2) = sp2) by (apply unsigned_lit; lia).
  assert (EO : bv_unsigned (Z_to_bv 64 OS) = OS) by (apply unsigned_lit; lia).
  zstep. if_cases K0; zify_cond K0; [exfalso; lia|].
  zstep. zstep.
  shz_pose SHZ0 OS. zstep. shz_norm. zstep. if_false.
  zstep. zstep.
  zstep. zstep.
  pose proof (SHV 0x15d4a8 ltac:(lia)) as RD. change (0x15d4a8 / 8 + 2147450880) with 2147629717 in RD.
  zstep. shz_norm. zstep. if_false.
  zstep.
  do 3 zstep.
  apply evt_done. cbv delta [mkR]. reflexivity.
Qed.

