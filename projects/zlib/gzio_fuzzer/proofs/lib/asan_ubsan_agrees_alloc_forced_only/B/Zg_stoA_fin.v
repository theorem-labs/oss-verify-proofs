(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_sto_head.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 289 of its 311 lines of code are new or changed and 180 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_stoA_fin.v of this fuzz target, with its module paths changed. *)
                                                  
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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_dkit Z_fw_model Zg_fw_model Zg_sto_head.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit Z_trees_iface Z_defl_iface Z_defl_kitA Z_bkit Zg_defl_ifaceA Zg_readbufA Zg_stoA_kit Zg_stoA_head.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Z_fwA.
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
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.
Ltac gU := zstep; gdecide_false.

Lemma and_l0_f4 : forall flush left, 0 <= flush <= 5 -> 0 <= left < 2^63 ->
  Z.land (Z.b2z (0 <? (flush + -4) mod 18446744073709551616)) (Z.b2z (left <? 1)) = (if (left =? 0) && negb (flush =? Z_FINISH) then 1 else 0).
Proof.
  intros flush left Hf Hl. unfold Z_FINISH.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct (Z.eqb_spec left 0) as [->|NE].
  - destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; reflexivity.
  - replace (left <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb Z.b2z]. rewrite Z.land_0_r. reflexivity.
Qed.

Section FIN.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).
Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis PBS : ds_pending_buf_size X = 65536.
Hypothesis WS : ds_w_size X = 32768.
Hypothesis RHW : 0 <= ds_high_water X < 2^64.
Let left := ds_strstart X - ds_block_start X.

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.
Lemma HFL : 0 <= flush <= 5. Proof. exact (sc_fl _ _ _ _ _ _ _ _ _ CTX). Qed.
Lemma Eleft : wrap32 (ds_strstart X - ds_block_start X) = left.
Proof. subst left. rewrite wrap32_mod. apply Z.mod_small. lia. Qed.
Lemma THV : t_have X = (if 65536 - (ds_bi_valid X + 42) / 2 ^ 3 <? 65536 then 65536 - (ds_bi_valid X + 42) / 2 ^ 3 else 65535)
  /\ 0 <= t_have X <= 65535 /\ 5 <= (ds_bi_valid X + 42) / 2 ^ 3 <= 7.
Proof. pose proof (t_have_eq X RBV ltac:(rewrite PBS; lia)) as T. rewrite PBS in T. exact T. Qed.

Definition KFIN (X' : deflate_state) : Prop := forall x1 x11 x12 x13 x18 x20 x21 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_FIN Σ c Q x1 (wz (ds_strstart X)) x11 x12 x13 x18 x27 x21 x22 x25 x26 x20 X'.
Definition KTSB2 : Prop := forall x21 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me ZA_TR_STORED_BLOCK_G Σ c Q (wz STB_TSB2_RA) (wz (dl_As L)) (wz (dl_Aw L + ds_block_start X)) (wz (fin_len X)) (wz (fin_last X flush))
     (wz (fin_last X flush)) x27 x21 x22 x25 x26 (wz (fin_len X)) X.
Hypothesis KE0 : fin_cond X flush = false -> KEPI RT Σ0 L flush ai0 j0 rest0 lo r me Σ c Q (wz 0) X.
Hypothesis KT : fin_cond X flush = true -> KTSB2.

Local Ltac prep DI0 m' :=
  pose proof HGEOM as (LO & SPH & LOS);
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO);
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia);
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM); unfold stoB_spills, deflA_saved in FR; cbv zeta in FR; cbn [app] in FR;
  pose proof ENV as ENV0; destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB];
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)); cbn [di_top haI] in RSt;
  pose proof BEL as BEL'; below_openA BEL'; pose proof IO as IO'; io_openA IO'; unfold zlength in *;
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia); assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia);
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR; unfold SHB, K_HIGH_SHADOW_hi in SR;
  pose proof (la_Ss _ _ LAY) as SEPSs; pose proof (la_zs _ _ LAY) as SEPzs; pose proof (la_zS _ _ LAY) as SEPzS; unfold apart, sh_apart in SEPSs, SEPzs, SEPzS;
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity);
  pose proof (munch_refl (deflA_W L rest0 lo r) m') as MU; unfold deflA_W, slow_W in MU; pose proof (wmono_refl bsegs m') as WM;
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c _ m' DI0) as AM; unfold deflA_W, slow_W in AM;
  pose proof DR as [ZS ST]; open_zs ZS; cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS; unfold ZA_ZCALLOC, ZA_ZCFREE in ZS;
  pose proof ST as ST0.

Lemma stoB_blk : forall (x1 x5 x6 x7 x11 x13 x14 x15 x16 x17 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> fin_cond X flush = true ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (dl_As L + 96)) x11 (wz (ds_block_start X)) x13 x14 x15 x16 x17
                    (wz (gsh (dl_As L))) (wz (fin_last X flush)) (wz (gsh (dl_As L + 152))) (wz (fin_len X)) x21 x22 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
               F (wz 0xa2e48) fc None m' (seg_rom bsegs)).
Proof.
  intros until m'. intros DI0 FC. cbv delta [fbw]. prep DI0 m'. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof THV as (_ & RHV & _).
  assert (RLN : 0 <= fin_len X <= left) by (unfold fin_len; rewrite Eleft; unfold MIN; cbv delta [left]; destruct (Z.ltb_spec (t_have X) (ds_strstart X - ds_block_start X)); lia).
  assert (RLV : 0 <= fin_last X flush <= 1) by (unfold fin_last; destruct (_ && _); lia).
  zs. zstep. zstep. zstep. gU. zstep. zstep. zstep. zstep. gU.
  zstep. zstep. zstep. zstep.
  unfold KTSB2, KG in KT. replace (ds_block_start X + dl_Aw L) with (dl_Aw L + ds_block_start X) by lia. eapply (KT FC). exact DI0.
Qed.

Lemma stoB_25c : forall (x1 x5 x6 x7 x10 x15 x16 x18 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> fin_cond X flush = true ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 (wz (t_have X)) (wz (ds_block_start X)) (wz left) (wz left) x15 x16 (wz flush)
                    (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) (wz (fin_len X)) x21 x22 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
               F (wz 0xa2df4) fc None m' (seg_rom bsegs)).
Proof.
  intros until m'. intros DI0 FC. cbv delta [fbw]. prep DI0 m'. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac. pose proof HFL as HFL'.
  pose proof THV as (_ & RHV & _).
  assert (RLN : 0 <= fin_len X <= left) by (unfold fin_len; rewrite Eleft; unfold MIN; cbv delta [left]; destruct (Z.ltb_spec (t_have X) (ds_strstart X - ds_block_start X)); lia).
  assert (ELV : fin_last X flush = (if (flush =? 4) && (cs_avail_in (ds_strm X) =? 0) && negb (t_have X <? left) then 1 else 0)).
  { unfold fin_last, Z_FINISH, fin_len. rewrite Eleft. unfold MIN. cbv delta [left].
    destruct (Z.eqb_spec flush 4); [| reflexivity]. destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [| reflexivity]. cbn [andb].
    destruct (Z.ltb_spec (t_have X) (ds_strstart X - ds_block_start X)); cbn [negb];
      [ replace (t_have X =? ds_strstart X - ds_block_start X) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity | rewrite Z.eqb_refl; reflexivity ]. }
  zstep. zstep. if_cases Kf; zify_cond Kf; rewrite ?unsigned_lit in Kf by lia.
  -
    zstep. zs. ck3. sl.
    replace (wz 0) with (wz (fin_last X flush)) by (rewrite ELV; replace (flush =? 4) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    apply (stoB_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 FC).
  -
    zstep. sl. zs. gF. zstep. al8 (dl_S L). gF. zstep. ck3. sl. zs.
    zstep. if_cases Ka; zify_cond Ka; rewrite ?unsigned_lit in Ka by lia.
    +
      zs. zs. zstep. zstep. zs. ck3. slT.
      replace (Z.lxor (Z.b2z (t_have X <? left)) 1) with (fin_last X flush)
        by (rewrite ELV; replace (flush =? 4) with true by (symmetry; apply Z.eqb_eq; lia); rewrite (proj2 (Z.eqb_eq _ _) Ka); cbn [andb]; destruct (t_have X <? left); reflexivity).
      apply (stoB_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 FC).
    + zstep. zs. ck3. sl.
      replace (wz 0) with (wz (fin_last X flush)) by (rewrite ELV; replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; lia); rewrite Bool.andb_false_r; reflexivity).
      apply (stoB_blk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 FC).
Qed.

Lemma stoB_250 : forall (x1 x5 x6 x7 x10 x15 x16 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> fin_cond X flush = true ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 (wz (t_have X)) (wz (ds_block_start X)) (wz left) (wz left) x15 x16 (wz flush)
                    (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x20 x21 x22 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
               F (wz 0xa2de8) fc None m' (seg_rom bsegs)).
Proof.
  intros until m'. intros DI0 FC. cbv delta [fbw]. pose proof HGEOM as (LO & SPH & LOS).
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof THV as (_ & RHV & _).
  assert (ELN : fin_len X = (if t_have X <? left then t_have X else left)) by (unfold fin_len, MIN; rewrite Eleft; reflexivity).
  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  - replace (t_have X) with (fin_len X) at 2 by (rewrite ELN; replace (t_have X <? left) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    apply (stoB_25c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 FC).
  - zstep. pose proof (stoB_25c x1 x5 x6 x7) as W. rewrite ELN in W. replace (t_have X <? left) with false in W by (symmetry; apply Z.ltb_ge; lia).
    apply (W _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 FC).
Qed.

Lemma stoB_1e0 : forall (x1 x5 x6 x7 w10 x14 x15 x16 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> w10 = wz (t_mb X) ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) w10 (wz (t_have X)) (wz (ds_block_start X)) (wz left) x14 x15 x16 (wz flush)
                    (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x20 x21 x22 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
               F (wz 0xa2d78) fc None m' (seg_rom bsegs)).
Proof.
  intros until m'. intros DI0 ->. cbv delta [fbw]. prep DI0 m'. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac. pose proof HFL as HFL'.
  pose proof THV as (_ & RHV & _).
  assert (RL : 0 <= left <= 65536) by (cbv delta [left]; lia).
  pose proof (t_mb_eq X ltac:(lia)) as EMB. rewrite WS in EMB.
  assert (RMB : 0 <= t_mb X <= 32768) by (rewrite EMB; destruct (Z.leb_spec (t_have X) 32768); lia).
  assert (EFC : fin_cond X flush = ((t_mb X <=? left) || ((negb (left =? 0) || (flush =? Z_FINISH)) && negb (flush =? Z_NO_FLUSH) && (cs_avail_in (ds_strm X) =? 0) && (left <=? t_have X))))
    by (unfold fin_cond; rewrite Eleft; reflexivity).
  unfold KEPI, KG in KE0.

  zs. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { apply (stoB_250 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0). rewrite EFC. replace (t_mb X <=? left) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  replace (t_mb X <=? left) with false in EFC by (symmetry; apply Z.leb_gt; lia). cbn [orb] in EFC.

  zstep. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { eapply KE0; [| exact DI0]. rewrite EFC. replace (flush =? Z_NO_FLUSH) with true by (symmetry; apply Z.eqb_eq; unfold Z_NO_FLUSH; lia). cbn [negb]. rewrite Bool.andb_false_r. reflexivity. }
  replace (flush =? Z_NO_FLUSH) with false in EFC by (symmetry; apply Z.eqb_neq; unfold Z_NO_FLUSH; lia). cbn [negb] in EFC. rewrite Bool.andb_true_r in EFC.

  zs. zstep. zstep. zstep. zstep. rewrite (and_l0_f4 flush left HFL' ltac:(lia)).
  destruct ((left =? 0) && negb (flush =? Z_FINISH)) eqn:T3.
  { zstep. if_true. eapply KE0; [| exact DI0]. rewrite EFC. apply Bool.andb_true_iff in T3. destruct T3 as [T3a T3b]. apply Bool.negb_true_iff in T3b. rewrite T3a, T3b. reflexivity. }
  zstep. if_false.
  assert (E3 : (negb (left =? 0) || (flush =? Z_FINISH)) = true) by (destruct (left =? 0); destruct (flush =? Z_FINISH); cbn in T3 |- *; congruence).
  rewrite E3 in EFC. cbn [andb] in EFC.

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF. zstep. ck3. sl. zs. zstep.
  zstep. if_cases K4; zify_cond K4; rewrite ?unsigned_lit in K4 by lia.
  { eapply KE0; [| exact DI0]. rewrite EFC. replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  replace (cs_avail_in (ds_strm X) =? 0) with true in EFC by (symmetry; apply Z.eqb_eq; lia). cbn [andb] in EFC.

  zs. zs. zs. zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  { eapply KE0; [| exact DI0]. rewrite EFC. apply (proj2 (Z.leb_gt _ _)). lia. }
  apply (stoB_250 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0). rewrite EFC. apply (proj2 (Z.leb_le _ _)). lia.
Qed.

Lemma stoB_1a4 : forall (x1 x5 x6 x7 w11 x12 x13 x14 x15 x16 x18 x20 x21 x22 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X m' -> w11 = wz (t_have X) ->
  evt bsegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) (wz (ds_strstart X)) w11 x12 x13 x14 x15 x16 (wz flush)
                    (wz (gsh (dl_As L))) x18 (wz (gsh (dl_As L + 152))) x20 x21 x22 (wz SHB) x25 x26 x27 x28 x29 x30 x31)
               F (wz 0xa2d3c) fc None m' (seg_rom bsegs)).
Proof.
  intros until m'. intros DI0 ->. cbv delta [fbw]. prep DI0 m'. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac. pose proof HFL as HFL'.
  pose proof THV as (EHV & RHV & RH). rewrite WS in GA.
  assert (RL : 0 <= left <= 65536) by (cbv delta [left]; lia).
  pose proof (t_mb_eq X ltac:(lia)) as EMB. rewrite WS in EMB.

  zstep. sl. zs. zstep. zstep. zstep.
  rewrite (slt0_lxor (ds_block_start X)) by lia. rewrite (lss_guard (ds_block_start X) (ds_strstart X)) by lia.
  zstep. rewrite bv_eqb_refl. change (negb true) with false. cbv iota.
  replace (ds_strstart X + - ds_block_start X) with left by (cbv delta [left]; lia).

  zs. zstep. sl. zs. zs. zs.
  zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  - apply (stoB_1e0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0). rewrite EMB. replace (t_have X <=? 32768) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - zstep. apply (stoB_1e0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0). rewrite EMB. replace (t_have X <=? 32768) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

Lemma stoB_fin : KFIN X.
Proof.
  unfold KFIN, KG. intros. rename m' into m0. rename H into DI0. cbv delta [fbw]. prep DI0 m0. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac. pose proof HFL as HFL'.
  pose proof THV as (EHV & RHV & RH). rewrite PBS in GA. rewrite WS in GA.
  assert (RL : 0 <= left <= 65536) by (cbv delta [left]; lia).
  pose proof (t_mb_eq X ltac:(lia)) as EMB. rewrite WS in EMB.
  unfold STB_FIN.

  (* 1.4 FIN 0x8c428: the hdr is add + srlw (1.3.1: addw, its blt overflow test, sra and a zero-extension), and flush
     is loaded into a7 between the shadow load of s + 24 and its bnez *)
  zs. zstep. sl.
  zs. zstep. zs. sl.
  zs. zs. zs. zs.
  zstep. zstep.
  replace (bv_wrap 32 (ds_bi_valid X + 42)) with (ds_bi_valid X + 42) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; rewrite Z.mod_small by lia; reflexivity).
  rewrite (Z.shiftr_div_pow2 (ds_bi_valid X + 42) 3) by lia. rewrite (P.Z_dkit.bv_swrap32_id ((ds_bi_valid X + 42) / 2^3)) by lia.
  zstep. zstep. zs.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  - apply (stoB_1a4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 DI0). f_equal. rewrite EHV. replace (_ <? 65536) with true by (symmetry; apply Z.ltb_lt; lia). change (2 ^ 3) with 8. lia.
  - zstep. apply (stoB_1a4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m0 DI0). f_equal. rewrite EHV. replace (_ <? 65536) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(* 1.4 RETL 0x8c5f0 (1.3.1 returned `last << 1` directly): beqz s3 (last) -> 0x8c650 li a0,0; j EPI. Else li a0,2;
   add s2,s5,16 (s + 5944, bi_used = the D group's junk word h3); its shadow check; li a1,8; sw a1,0(s2); EPI. The state
   is unchanged; s2 is the store's address at EPI, so the epilogue is the kit's KEPI2 (s2 free). *)
Lemma stoB_retl : forall (XF : deflate_state) (last : Z), 0 <= last <= 1 ->
  KEPI2 RT Σ0 L flush ai0 j0 rest0 lo r me Σ c Q (wz (2 * last)) XF ->
  forall x10 x11 x12 x13 x21 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_RETL Σ c Q (wz STB_FP2_RA) x10 x11 x12 x13 (wz last) x27 x21 x22 x25 x26 (wz (dl_As L + 5928)) XF.
Proof using AF CTX X left.
  intros XF last RL KE. intros. unfold KG. intros until m'. intros DI0.
  prep DI0 m'. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac.
  unfold STB_RETL. zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  { zstep. zstep. replace (wz 0) with (wz (2 * last)) by (f_equal; lia). unfold KEPI2 in KE. eapply KE. exact DI0. }
  assert (EL1 : last = 1) by lia.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf1. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  zstep. zstep. zstep. zstep. zstep. sl. zstep. zs. name_mem mB.
  replace (wz 2) with (wz (2 * last)) by (f_equal; lia).
  assert (DI2 : DI Σ c XF mB).
  { apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c XF m' mB XF DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
    - clear -ZS ST0 GA GD MUf1 LAY. split.
      + exists zp1, zp2, zp3, zresv. first [exact ZS | eapply dzs_munch_cells; [exact ZS| exact MUf1| cbn [disjoint_from]; lia] | close_cells ZS].
      + destruct ST0 as [_ GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsA MUf1.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; first [exact GA | unfold dsA_cells; dsred; close_cells GA]| exact GB| exact GC
                     | exists hD0, hD1, hD2; eexists; exists hD4; unfold dsD_cells; dsred; eapply rw_cells_sim; [exact GD| cells_sim_tac]
                     | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY].
    - pose proof (unbox _ BOUT) as DOUT. clear -DOUT ROOM MUf1 IO LO SPH. pose proof (io_os _ _ _ _ _ _ IO) as S1. pose proof (io_no _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      apply (dout_agree bsegs m' mB L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; lia].
    - exact ROOM. }
  unfold KEPI2 in KE. eapply KE. exact DI2.
Qed.

Section FINB.
Variable X1 : deflate_state.
Hypothesis EX1 : X1 = tr_stored_block X (Some (ds_block_start X)) (fin_len X) (fin_last X flush).
Let X2 := set_block_start X1 (ds_block_start X1 + fin_len X).
Definition KFP2 : Prop := forall x11 x12 x13 x21 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me ZA_FLUSH_PENDING Σ c Q (wz STB_FP2_RA) (wz (dl_S L)) x11 x12 x13 (wz (fin_last X flush)) x27 x21 x22 x25 x26 (wz (dl_As L + 5928)) X2.
Hypothesis KF : KFP2.

Lemma stoB_finb : forall x1 x10 x11 x12 x13 x21 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_TSB2_RA Σ c Q x1 x10 x11 x12 x13 (wz (fin_last X flush)) x27 x21 x22 x25 x26 (wz (fin_len X)) X1.
Proof.
  intros. unfold KG. intros until m'. intros DI0. prep DI0 m'. open_DST ST. open_A GA. clear LAY0 || idtac.
  pose proof THV as (_ & RHV & _).
  assert (RLN : 0 <= fin_len X <= left) by (unfold fin_len; rewrite Eleft; unfold MIN; cbv delta [left]; destruct (Z.ltb_spec (t_have X) (ds_strstart X - ds_block_start X)); lia).
  pose proof (sb_keep X (Some (ds_block_start X)) (fin_len X) (fin_last X flush)) as KK. cbv zeta in KK. rewrite <- EX1 in KK. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
  rewrite K1bs in GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m') as MUf. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_TSB2_RA.

  zstep. sl. zs. zstep. zstep. zstep.
  rewrite (slti0_false (fin_len X)) by lia. rewrite (slt_lxor (ds_block_start X + fin_len X) (ds_block_start X)) by (cbv delta [left] in RLN; lia).
  replace (ds_block_start X + fin_len X <? ds_block_start X) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
  gF. zstep. sl. zs.

  (* 1.4: `ld s5,64(sp)` (s + 5928, for the bi_used arm after the call) sits between the shadow load and its bnez *)
  zstep. zs. sl. zs. zstep. name_mem mC.
  assert (DI2 : DI Σ c X2 mC).
  { apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mC X2 ENV0 PR ZSM MU WM WM0); [assumption| exact STK| exact ZSH| | | | exact FR].
    - unfold X2. split.
      + exists zp1, zp2, zp3, zresv. dsred. exact ZS.
      + clear - ST0 GA MUf LAY K1bs. destruct ST0 as [_ GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsA MUf.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite K1bs; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY].
    - pose proof (unbox _ BOUT) as DOUT. clear - DOUT ROOM MUf IO LO SPH. pose proof (io_os _ _ _ _ _ _ IO) as S1. pose proof (io_no _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold X2, dout. dsred. apply (dout_agree bsegs m' mC L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mC _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
    - unfold X2. dsred. exact ROOM. }
  unfold KFP2, KG in KF. eapply KF. exact DI2.
Qed.
End FINB.

Hypothesis KFN : KFIN (hw_st X).
Lemma stoB_hw2 : forall x1 x10 x11 x12 x13 x20 x22 x25 x26 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_HW2 Σ c Q x1 x10 x11 x12 x13 (wz (gsh (dl_As L + 5952))) x20 (wz (dl_As L + 5952)) x22 x25 x26 x27 X.
Proof.
  intros. unfold KG. intros until m'. intros DI0. prep DI0 m'. open_DST ST. open_A GA. open_D GD. clear LAY0 || idtac.
  pose proof (hw_st_facts X) as (H1 & _).
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_HW2. unfold KFIN, KG in KFN.

  zstep. sl. zs. zstep. zs. sl. zs. zs.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  -
    assert (EH : hw_st X = X) by (unfold hw_st; replace (ds_high_water X <? ds_strstart X) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
    rewrite EH in KFN. eapply KFN. exact DI0.
  - zstep. sl. zs. name_mem mC.
    assert (EH : hw_st X = set_high_water X (ds_strstart X)) by (unfold hw_st; replace (ds_high_water X <? ds_strstart X) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    rewrite EH in KFN. eapply KFN.
    apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mC _ ENV0 PR ZSM MU WM WM0); [assumption| exact STK| exact ZSH| | | | exact FR].
    + split.
      * exists zp1, zp2, zp3, zresv. dsred. exact ZS.
      * clear - ST0 GD MUf LAY. destruct ST0 as [GA GB GC _ Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsA MUf.
        constructor; [exact GA| exact GB| exact GC| exists hD0, hD1, hD2, hD3, hD4; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY].
    + pose proof (unbox _ BOUT) as DOUT. clear - DOUT ROOM MUf IO LO SPH. pose proof (io_os _ _ _ _ _ _ IO) as S1. pose proof (io_no _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold dout. dsred. apply (dout_agree bsegs m' mC L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mC _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
    + dsred. exact ROOM.
Qed.
End FIN.
