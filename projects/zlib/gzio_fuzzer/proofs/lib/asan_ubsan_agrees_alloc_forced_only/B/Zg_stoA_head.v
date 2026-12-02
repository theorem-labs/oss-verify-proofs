(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_sto_head.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 239 of its 273 lines of code are new or changed and 168 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_stoA_head.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_dkit Zg_sto_head.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Z_bkit Zg_defl_ifaceA Zg_stoA_kit Zg_stoA_pro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.

Lemma slt0_lxor : forall b, 0 <= b < 2^63 -> (9223372036854775808 <? Z.lxor b 9223372036854775808) = (0 <? b).
Proof.
  intros b Hb. change 9223372036854775808 with (2^63). rewrite zb_lxor_pow2_small by lia.
  destruct (Z.ltb_spec 0 b); [apply Z.ltb_lt; lia| apply Z.ltb_ge; lia].
Qed.

Lemma lss_guard : forall bs ss, 0 <= bs <= ss -> ss < 2^62 ->
  (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808) = (0 <? bs).
Proof.
  intros bs ss H1 H2. rewrite slt_lxor by lia.
  destruct (Z.ltb_spec 0 bs); [apply Z.ltb_lt; lia| apply Z.ltb_ge; lia].
Qed.

Lemma or_f4_len : forall flush len, 0 <= flush <= 5 -> 0 <= len < 2^63 ->
  Z.lor (Z.b2z ((flush + -4) mod 18446744073709551616 <? 1)) (Z.b2z (0 <? len)) = (if (len =? 0) && negb (flush =? Z_FINISH) then 0 else 1).
Proof.
  intros flush len Hf Hl. unfold Z_FINISH.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct (Z.eqb_spec len 0) as [->|NE].
  - destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
  - replace (0 <? len) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
    destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
Qed.

Lemma swrap32_cases : forall v, 0 <= v < 2^32 -> (v < 2^31 /\ bv_swrap 32 v mod 18446744073709551616 = v) \/ (2^31 <= v /\ bv_swrap 32 v mod 18446744073709551616 = v + 2^64 - 2^32). Proof. intros v Hv. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul Z.div]. change (4294967296 `div` 2) with 2147483648. change (2^31) with 2147483648 in *. change (2^32) with 4294967296 in *. change (2^64) with 18446744073709551616. destruct (Z_lt_le_dec v 2147483648); [left|right]; split; try lia; Z.div_mod_to_equations; lia. Qed.
Lemma lor_lxor_zero : forall a b c d, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d -> Z.b2z (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) = (if (a =? b) && (c =? d) then 1 else 0). Proof. intros a b c d Ha Hb Hc Hd. assert (N1 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia). assert (N2 : 0 <= Z.lxor c d) by (apply Z.lxor_nonneg; lia). assert (N3 : 0 <= Z.lor (Z.lxor a b) (Z.lxor c d)) by (apply Z.lor_nonneg; lia). destruct (Z.eq_dec (Z.lor (Z.lxor a b) (Z.lxor c d)) 0) as [Z0|NZ]. - pose proof Z0 as Z0'. apply Z.lor_eq_0_iff in Z0 as [Z1 Z2]. apply Z.lxor_eq in Z1. apply Z.lxor_eq in Z2. subst. rewrite Z0', !Z.eqb_refl. reflexivity. - replace (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) with false by (symmetry; apply Z.ltb_ge; lia). destruct (Z.eqb_spec a b); [| reflexivity]. destruct (Z.eqb_spec c d); [| reflexivity]. subst. exfalso. apply NZ. rewrite !Z.lxor_nilpotent. reflexivity. Qed.
Lemma lastv_mach : forall flush a v, 0 <= flush <= 5 -> 0 <= a <= 65535 -> 0 <= v < 2^32 -> Z.b2z (Z.lor (Z.lxor flush 4) (Z.lxor a (bv_swrap 32 v mod 18446744073709551616)) <? 1) = (if (flush =? 4) && (a =? v) then 1 else 0). Proof. intros flush a v Hf Ha Hv. destruct (swrap32_cases v Hv) as [[C E]|[C E]]; rewrite E. - apply lor_lxor_zero; lia. - rewrite lor_lxor_zero by lia. destruct (Z.eqb_spec a (v + 2^64 - 2^32)); destruct (Z.eqb_spec a v); try reflexivity; exfalso; lia. Qed.
Lemma lastA14 : forall flush b, 0 <= flush <= 5 ->
  Z.land (Z.b2z ((flush + -4) mod 18446744073709551616 <? 1)) (Z.b2z b) = (if (flush =? 4) && b then 1 else 0).
Proof.
  intros flush b H.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; destruct b; reflexivity.
Qed.

Lemma t254A14 : forall flush b len, 0 <= flush <= 5 -> 0 <= len ->
  Z.land (Z.land (Z.b2z (0 <? flush)) (Z.b2z b)) (Z.lor (Z.b2z ((flush + -4) mod 18446744073709551616 <? 1)) (Z.b2z (0 <? len)))
  = (if negb (flush =? 0) && b && ((flush =? 4) || (0 <? len)) then 1 else 0).
Proof.
  intros flush b len H Hl.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; destruct b; destruct (0 <? len); reflexivity.
Qed.

Lemma eqA14 : forall a b, 0 <= a -> 0 <= b -> Z.b2z (Z.lxor a b <? 1) = Z.b2z (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|N].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - assert (NZ : Z.lxor a b <> 0) by (intro E; apply Z.lxor_eq in E; contradiction).
    assert (P : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
    replace (Z.lxor a b <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Ltac bool_lia :=
  repeat match goal with
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  end; lia.

Section HEAD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).

Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.

Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.
Let left := ds_strstart X - ds_block_start X.

Definition KBRK1 : Prop := forall x1 x10 x11 x12 x13 x18 x21 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_BREAK Σ c Q x1 x10 x11 x12 x13 x18 (wz 1) x21 x22 x25 x26 x27 X.
Definition KTSB1 : Prop :=
  KG RT Σ0 L flush ai0 j0 rest0 lo r me ZA_TR_STORED_BLOCK_G Σ c Q (wz STB_TSB1_RA) (wz (dl_As L)) (wz 0) (wz 0) (wz (sb_lastv X flush))
     (wz 65535) (wz 1) (wz (sb_lastv X flush)) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz (sb_len X)) X.
Hypothesis KB : sb_broke X flush 32768 = true -> KBRK1.
Hypothesis KE : sb_broke X flush 32768 = false -> KTSB1.

Lemma HFL : 0 <= flush <= 5. Proof. exact (sc_fl _ _ _ _ _ _ _ _ _ CTX). Qed.
Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.

(* EMIT 0x8b998: seqz a1,a1; and s6,a1,a0 (last); mv a0,s0; li a1,0; li a2,0; mv a3,s6; jal _tr_stored_block *)
Lemma head_goB : forall (x1 x5 x6 x7 w10 x12 x13 x14 x15 x16 x17 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> sb_hdr X <= cs_avail_out (ds_strm X) -> sb_broke X flush 32768 = false -> w10 = wz (Z.b2z (sb_len X =? v)) ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) w10 (wz (flush + -4)) x12 x13 x14 x15 x16 x17
                    (wz (gsh (dl_As L))) (wz 65535) (wz (gsh (dl_As L + 152))) (wz (sb_len X)) x22 (wz left) (wz SHB) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz 1) x28 x29 x30 x31)
               F (wz 0xa2264) fc None m' (seg_rom bsegs)).
Proof.
  intros until m'. intros DI0 HH NB ->. pose proof HGEOM as (LO & SPH & LOS). pose proof HFL as HFL'.
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  zstep. zstep. zstep. zstep. zstep. zstep.
  assert (ELV : (if (flush =? 4) && (sb_len X =? v) then 1 else 0) = sb_lastv X flush).
  { unfold sb_lastv, Z_FINISH. rewrite (P.Zg_sto_head.sb_left_eq' X RBS RSTR). subst v. rewrite wrap32_mod, Z.mod_small by lia. reflexivity. }
  rewrite (lastA14 flush (sb_len X =? v) HFL'), ELV.
  zstep.
  unfold KTSB1, KG in KE. eapply (KE NB). exact DI0.
Qed.

(* T254 0x8b97c: a2 = (flush != 0) & eq & ((flush - 4 == 0) | (len != 0)); beqz a2 -> BREAK, else EMIT *)
Lemma head_testsB : forall (x1 x5 x6 x7 w10 x12 x13 x14 x15 x16 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> sb_hdr X <= cs_avail_out (ds_strm X) -> sb_len X < 32768 -> w10 = wz (Z.b2z (sb_len X =? v)) ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) w10 (wz (flush + -4)) x12 x13 x14 x15 x16 (wz flush)
                    (wz (gsh (dl_As L))) (wz 65535) (wz (gsh (dl_As L + 152))) (wz (sb_len X)) x22 (wz left) (wz SHB) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz 1) x28 x29 x30 x31)
               F (wz 0xa2248) fc None m' (seg_rom bsegs)).
Proof.
  intros until m'. intros DI0 HH HLEN ->. pose proof HGEOM as (LO & SPH & LOS). pose proof HFL as HFL'.
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (t254A14 flush (sb_len X =? v) (sb_len X) HFL' ltac:(lia)).
  assert (EBRK : sb_brk X flush 32768 = (((sb_len X =? 0) && negb (flush =? Z_FINISH)) || (flush =? Z_NO_FLUSH) || negb (sb_len X =? v))).
  { unfold sb_brk. replace (sb_len X <? 32768) with true by (symmetry; apply Z.ltb_lt; exact HLEN). cbn [andb].
    rewrite (P.Zg_sto_head.sb_left_eq' X RBS RSTR). subst v. rewrite wrap32_mod, Z.mod_small by lia. reflexivity. }
  assert (EBROKE : sb_broke X flush 32768 = sb_brk X flush 32768).
  { rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH). reflexivity. }
  unfold Z_FINISH, Z_NO_FLUSH in EBRK.
  destruct (negb (flush =? 0) && (sb_len X =? v) && ((flush =? 4) || (0 <? sb_len X))) eqn:C.
  - if_false.
    apply (head_goB x1 x5 x6 x7 _ _ _ _ _ _ _ x22 x28 x29 x30 x31 F fc m' DI0 HH); [| reflexivity].
    rewrite EBROKE, EBRK.
    destruct (flush =? 0) eqn:E1; destruct (sb_len X =? v) eqn:E2; destruct (flush =? 4) eqn:E3; destruct (0 <? sb_len X) eqn:E4;
      destruct (sb_len X =? 0) eqn:E5; cbn in C |- *; try discriminate; try reflexivity; bool_lia.
  - if_true. unfold KBRK1, KG in KB. eapply KB; [| exact DI0]. rewrite EBROKE, EBRK.
    destruct (flush =? 0) eqn:E1; destruct (sb_len X =? v) eqn:E2; destruct (flush =? 4) eqn:E3; destruct (0 <? sb_len X) eqn:E4;
      destruct (sb_len X =? 0) eqn:E5; cbn in C |- *; try discriminate; try reflexivity; bool_lia.
Qed.

(* the join 0x8b934 (len in s5, left in s7 and a2, strm in a1, flush in a7): bgeu len,left and the min_block tests *)
Lemma head_tailB : forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x22 x28 x29 x30 x31 w21 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> sb_hdr X <= cs_avail_out (ds_strm X) -> w21 = wz (sb_len X) ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 (wz (dl_S L)) (wz left) x13 x14 x15 x16 (wz flush)
                    (wz (gsh (dl_As L))) (wz 65535) (wz (gsh (dl_As L + 152))) w21 x22 (wz left) (wz SHB) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz 1) x28 x29 x30 x31)
               F (wz 0xa2200) fc None m' (seg_rom bsegs)).
Proof. assert (MBR : 507 <= 32768 <= 32768) by lia.
  intros until m'. intros DI0 HH ->. pose proof HGEOM as (LO & SPH & LOS). pose proof HFL as HFL'.
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC _ CR TP].
  assert (EU : bv_unsigned fbw = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof (la_S _ _ LAY) as (_ & AL16S & _).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bsegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  cbv delta [fbw] in *.
  zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
  - (* len >= left: 0x8b94c *)
    zstep. ck3. sl. zs. zs. zstep. zstep. zstep. zstep.
    assert (E1 : wz (Z.b2z (Z.lxor (sb_len X - left) (cs_avail_in (ds_strm X)) <? 1)) = wz (Z.b2z (sb_len X =? v))).
    { rewrite eqA14 by (cbv delta [left]; lia). f_equal. f_equal. apply Bool.eq_iff_eq_true. rewrite !Z.eqb_eq. cbv delta [v left]. lia. }
    zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    + apply (head_goB x1 x5 x6 x7 _ _ _ _ _ _ _ x22 x28 x29 x30 x31 F fc m' DI0 HH); [| exact E1].
      rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH).
      unfold sb_brk. replace (sb_len X <? (32768)) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + apply (head_testsB x1 x5 x6 x7 _ _ _ _ _ _ x22 x28 x29 x30 x31 F fc m' DI0 HH ltac:(lia) E1).
  - (* len < left: 0x8b938, a0 = 0 *)
    assert (E0 : wz 0 = wz (Z.b2z (sb_len X =? v))) by (replace (sb_len X =? v) with false by (symmetry; apply Z.eqb_neq; cbv delta [v left] in *; lia); reflexivity).
    zstep. zstep. zstep. zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
    + apply (head_testsB x1 x5 x6 x7 _ _ _ _ _ _ x22 x28 x29 x30 x31 F fc m' DI0 HH ltac:(lia) E0).
    + zstep.
      apply (head_goB x1 x5 x6 x7 _ _ _ _ _ _ _ x22 x28 x29 x30 x31 F fc m' DI0 HH); [| exact E0].
      rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH).
      unfold sb_brk. replace (sb_len X <? (32768)) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma stoB_head : forall x1 x10 x11 x12 x13 x20 x21 x22 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_BODY Σ c Q x1 x10 x11 x12 x13 (wz 65535) x20 x21 x22 (wz (dl_As L + 16)) (wz (dl_As L + 40)) x27 X.
Proof.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. pose proof HGEOM as (LO & SPH & LOS). pose proof HFL as HFL'.
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC _ CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  pose proof (la_S _ _ LAY) as (_ & AL16S & _).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bsegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof (sb_hdr_eq X RBV) as [EH RH].
  unfold STB_BODY.

  (* 0x8b864 .. 0x8b8b8 *)
  zs. zstep. sl.
  zstep. slT.
  zs. gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. zs. zs. sl. zs.
  zstep. zstep. zstep. zstep.
  replace (bv_wrap 32 (ds_bi_valid X + 42)) with (ds_bi_valid X + 42) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; rewrite Z.mod_small by lia; reflexivity).
  rewrite (Z.shiftr_div_pow2 (ds_bi_valid X + 42) 3) by lia. rewrite (P.Z_dkit.bv_swrap32_id ((ds_bi_valid X + 42) / 2^3)) by lia. rewrite <- EH.
  if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  {   unfold KBRK1, KG in KB. eapply KB; [| exact DI0].
    rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with true by (symmetry; apply Z.ltb_lt; exact K0). reflexivity. }
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)) by lia. clear K0.
  pose proof (P.Zg_sto_head.sb_len1_mach X RBS RSTR RAI) as EL1. pose proof (P.Zg_sto_head.sb_len_mach X) as EL. fold v in EL1. fold have in EL.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).

  (* 0x8b8bc .. 0x8b900 *)
  zs. zstep. zs. sl.
  zstep. slT.
  zs. zs. zs.
  zstep. zstep. zstep.
  rewrite (slt0_lxor (ds_block_start X)) by lia. rewrite (lss_guard (ds_block_start X) (ds_strstart X)) by lia.
  zstep. rewrite bv_eqb_refl. change (negb true) with false. cbv iota.
  replace (ds_strstart X + - ds_block_start X) with left by (cbv delta [left]; lia).
  zs. zstep. zs.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  - (* left > 65534: 0x8b928, len1 = 65535 *)
    replace (v <? 65535) with false in EL1 by (symmetry; apply Z.ltb_ge; cbv delta [v left] in *; lia).
    zs. rewrite ?(P.Z_dkit.bv_swrap32_id (cs_avail_out (ds_strm X) - sb_hdr X)) by lia. fold have.
    zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + assert (ELEN : sb_len X = 65535) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
      apply (head_tailB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 HH). rewrite ELEN. reflexivity.
    + zstep. assert (ELEN : sb_len X = have) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
      apply (head_tailB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 HH). rewrite ELEN. reflexivity.
  - (* left <= 65534: 0x8b904 *)
    zstep. ck3. sl. zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    + (* avail_in < 65535 - left: 0x8bd4c, len1 = v *)
      replace (v <? 65535) with true in EL1 by (symmetry; apply Z.ltb_lt; cbv delta [v left] in *; lia).
      zs. zs. rewrite ?(P.Z_dkit.bv_swrap32_id (cs_avail_out (ds_strm X) - sb_hdr X)) by lia. fold have.
      zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * (* v >= have: 0x8b930 mv s5,a3 *)
        zstep. assert (ELEN : sb_len X = have) by (rewrite EL, EL1; destruct (Z.ltb_spec have v); lia).
        apply (head_tailB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 HH). rewrite ELEN. reflexivity.
      * (* v < have: 0x8bd58 j 0x8b934 *)
        zstep. assert (ELEN : sb_len X = v) by (rewrite EL, EL1; destruct (Z.ltb_spec have v); lia).
        apply (head_tailB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 HH).
        rewrite ELEN. cbv delta [v left] in *. rewrite ?P.Z_dkit.bv_swrap32_id by lia. f_equal. lia.
    + (* 0x8b924 mv s5,s3: len1 = 65535 *)
      replace (v <? 65535) with false in EL1 by (symmetry; apply Z.ltb_ge; cbv delta [v left] in *; lia).
      zstep. zs. rewrite ?(P.Z_dkit.bv_swrap32_id (cs_avail_out (ds_strm X) - sb_hdr X)) by lia. fold have.
      zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
      * assert (ELEN : sb_len X = 65535) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
        apply (head_tailB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 HH). rewrite ELEN. reflexivity.
      * zstep. assert (ELEN : sb_len X = have) by (rewrite EL, EL1; destruct (Z.ltb_spec have 65535); lia).
        apply (head_tailB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 HH). rewrite ELEN. reflexivity.
Qed.

End HEAD.
