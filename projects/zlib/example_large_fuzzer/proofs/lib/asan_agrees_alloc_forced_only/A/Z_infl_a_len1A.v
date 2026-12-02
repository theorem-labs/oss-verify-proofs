(* Moved from the 1.3.1 proof onto the 1.4 inflate: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. *)
(* reloc-zl14c a665cd5d9c0bdb0786c3766dd2807533 *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit Z_infl_pure Z_infl_pure2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_a_dist.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_MATCH1 RefInflateA_DISTEXT RefInflateSafeOK2 RefInflateA_DIST1 RefInflateA_DIST2 RefInflateA_DIST RefInflateSafeOK InffastMem RefInflateA_LENEXT RefInflateA_LEN1 RefInflateA_LEN.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_c_kitA Z_infl_c_tabA Z_infl_a_matchA Z_infl_a_distextA Z_infl_a_dist1A Z_infl_a_distA Z_infl_a_lenextA.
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
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Section A_LEN.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition PC_LEN_D : Z := 0x9f82c.
Definition PC_LEN_P1 : Z := 0x9f8d0.
Definition PC_LEN_J1 : Z := 0x9f950.

Definition len_E (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  hhome X r q /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h13 q = wz (il_As (ix_L X) + 7164)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 7164) 3 + SHB).

(* (by hand, from the 1.4 code at 0x9f7c0..0x9f910; the DIST class): 1.3.1 does `mv ra,t2` at
   0x9f774, so inside LEN 1.3.1 has ra = &mode and t2 free; 1.4 keeps &mode in ra (its home) and uses t2 (the As+56
   home) for the mask, then for here.val.  So &mode is h1 (the proof as moved from 1.3.1 had h22), here.val is h7 (it had h1), and
   no predicate of the arm states t2 = As+56.  The level-2 loop also moves next to s10, left to s6, bits to t3 / t5. *)
Definition len_K (X : ictx) (s : inflate_state) (r0 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (il_As (ix_L X) + 8) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 7164) 3 + SHB)
  /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) /\ h31 q = wz (il_As (ix_L X) + 108)
  /\ h28 q = wz (il_As (ix_L X) + 28) /\ h23 q = wz (il_As (ix_L X) + 116) /\ h29 q = wz (ir_left r0).

Definition len_Q1 (X : ictx) (s : inflate_state) (r0 : iregs) (r1 : iregs) (q : iscrh) : Prop :=
  let i := dec_idx1 (is_lenbits s) (ir_hold r1) in
  h11 q = wz (cp_addr haII (ix_L X) (is_lencode s) + 4 * i) /\ h17 q = wz (code_bits (code_at s (is_lencode s) i))
  /\ h5 q = wz (il_NI (ix_L X) + ir_next r1) /\ h6 q = wz (ir_have r1) /\ h15 q = wz (ir_bits r1) /\ h20 q = wz (ir_hold r1)
  /\ len_K X s r0 q.

Definition PC_LEN_T : Z := 0x9fafc.
Definition PC_LEN_J2 : Z := 0x9fa9c.
Definition PC_LEN_P2 : Z := 0x9fa0c.

Definition len_QT (X : ictx) (here : Z) (rt : iregs) (r0 : iregs) (q : iscrh) : Prop :=
  h13 q = wz (code_bits here) /\ h11 q = wz (code_op here) /\ h7 q = wz (code_val here)
  /\ h15 q = wz (ir_bits rt) /\ h26 q = wz (il_NI (ix_L X) + ir_next rt) /\ h27 q = wz (ir_have rt) /\ h20 q = wz (ir_hold rt)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 7164) 3 + SHB) /\ h1 q = wz (il_As (ix_L X) + 8)
  /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) /\ h31 q = wz (il_As (ix_L X) + 108)
  /\ h28 q = wz (il_As (ix_L X) + 28) /\ h23 q = wz (il_As (ix_L X) + 116) /\ h29 q = wz (ir_left r0).

Lemma len_two_cases : forall op, 0 <= op < 256 -> len_two op = false -> op = 0 \/ 16 <= op.
Proof.
  intros op Hop H. unfold len_two in H. destruct (Z.eqb_spec op 0) as [E|NE]; [left; exact E| right].
  cbn [negb andb] in H. rewrite (land240_le15 _ Hop) in H. apply Z.leb_gt in H. lia.
Qed.
Lemma len_two_true : forall op, 0 <= op < 256 -> len_two op = true -> 1 <= op <= 15.
Proof.
  intros op Hop H. unfold len_two in H. apply andb_prop in H. destruct H as [H1 H2].
  rewrite (land240_le15 _ Hop) in H2. apply Z.leb_le in H2. apply negb_true_iff in H1. apply Z.eqb_neq in H1. lia.
Qed.

Lemma opm1_u64 : forall op, 0 <= op < 256 -> (14 < Z.land (op + -1) 18446744073709551615 <-> (op = 0 \/ 16 <= op)).
Proof.
  intros op H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  destruct (Z.eq_dec op 0) as [->|NE]; [change ((0 + -1) mod 2 ^ 64) with 18446744073709551615; lia|].
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma lenA_direct : forall X s c r0 r1 Σ q ms,
  ILOOPk RT X (mkW s c r0) Σ PC_LEN_J1 q ms -> len_Q1 X s r0 r1 q -> ix_ok X -> IΣ RT X Σ ->
  0 <= dec_idx1 (is_lenbits s) (ir_hold r1) < ctab_size (is_lencode s) -> cp_ofs_ok (is_lencode s) ->
  len_two (code_op (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)))) = false ->
  evt asegs (fun ms' => exists q', ILOOPk RT X (mkW s c r0) Σ PC_LEN_T q' ms'
                        /\ len_QT X (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) r1 r0 q') ms.
Proof.
  intros X s c r0 r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS RI CPO TWO.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_Q1, len_K in HQ. hred_in HQ. destruct HQ as (E11 & E17 & E5 & E6 & E15 & E20 & E22 & E16 & E14 & E10 & E30 & E31 & E28 & E7 & E29). subst. hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY].
  set (p := is_lencode s) in *. set (i := dec_idx1 (is_lenbits s) (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_op_range e) as ROP. pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI.
  pose proof (cp_addr_bnd (ix_L X) p i CPO RI ltac:(lia)) as CPR.
  pose proof (len_two_cases _ ROP TWO) as K16.
  zhide. unfold PC_LEN_J1.
  zs. pose proof (code_granule0 RT AF Σ m (ix_L X) p i 2 (cp_addr haII (ix_L X) p + 4 * i + 2) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_true.
  pose proof (code_granule0 RT AF Σ m (ix_L X) p i 0 (cp_addr haII (ix_L X) p + 4 * i) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD.
  pose proof (code_rd_valA m (ix_L X) s p i (wa (cp_addr haII (ix_L X) p + 4 * i + 2)) MI Gc CPO RI ltac:(f_equal; lia)) as RD.
  fold e in RD. zs. rewrite zx16_small by lia. clear RD. zs. if_true.
  pose proof (code_rd_opA m (ix_L X) s p i (wa (cp_addr haII (ix_L X) p + 4 * i)) MI Gc CPO RI ltac:(f_equal; lia)) as RD.
  fold e in RD. zs. cbv beta. rewrite (bv8_small (code_op e)) by lia. clear RD.
  zs. zs. zs. br_cases K.
  2:{ exfalso. pose proof (proj2 (opm1_u64 _ ROP) K16) as K'. clear - K K'. lia. }
  zs. zs. zs. zs.
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|].
  unfold len_QT. hred. repeat split; reflexivity.
Qed.

Definition len_Q2 (X : ictx) (s : inflate_state) (last : Z) (r0 r1 r2 : iregs) (q : iscrh) : Prop :=
  let i := dec_idx2 last (ir_hold r2) in
  h11 q = wz (cp_addr haII (ix_L X) (is_lencode s) + 4 * i) /\ h13 q = wz (code_bits (code_at s (is_lencode s) i))
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r2) /\ h27 q = wz (ir_have r2) /\ h28 q = wz (ir_bits r2) /\ h20 q = wz (ir_hold r2)
  /\ h17 q = wz (code_bits last) /\ h7 q = wz (code_val last) /\ h22 q = wz (ir_left r0)
  /\ h1 q = wz (il_As (ix_L X) + 8) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 7164) 3 + SHB)
  /\ h10 q = wz (ix_Fr X) /\ h23 q = wz (il_As (ix_L X) + 116).

End A_LEN.
