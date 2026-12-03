(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Zg_sto_rdo.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 143 of its 160 lines of code are new or changed and 94 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_stoA_rdo.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path Z_dkit Z_fw_model Zg_fw_model Zg_sto_head.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env ZA_trkit Z_trees_iface Z_defl_iface Z_defl_kitA Z_bkit Zg_defl_ifaceA Zg_readbufA Zg_stoA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Z_fwA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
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

Definition rboB_strm (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := cs_emit (cset_avail_in (ds_strm s) (cs_avail_in (ds_strm s) - n)) l in
  let st2 := if ds_wrap s =? 1 then cset_adler st (adler32_upd (cs_adler (ds_strm s)) l)
             else if ds_wrap s =? 2 then cset_adler st (crc32_upd (cs_adler (ds_strm s)) l) else st in
  cset_total_in (cset_next_in st2 (cs_next_in (ds_strm s) + n)) (wrap64 (cs_total_in (ds_strm s) + n)).
Definition rdoB_strm (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := rboB_strm s l n in cset_total_out (cset_avail_out st (cs_avail_out st - n)) (wrap64 (cs_total_out st + n)).

Lemma read_buf_eqoB : forall s n, 0 < n <= cs_avail_in (ds_strm s) ->
  read_buf s RB_next_out n = (set_strm s (rboB_strm s (rb_bytes s n) n), n).
Proof.
  intros s n Hn. unfold read_buf, rboB_strm, rb_bytes. cbv zeta. rewrite (rb_len_eq n (cs_avail_in (ds_strm s))) by exact Hn.
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; reflexivity.
Qed.
Lemma st_rdo_setB : forall s n, 0 < n <= cs_avail_in (ds_strm s) ->
  st_rdo s n = set_strm s (rdoB_strm s (rb_bytes s n) n).
Proof.
  intros s n Hn. unfold st_rdo. replace (negb (n =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite (read_buf_eqoB s n Hn). reflexivity.
Qed.
Lemma rdo_cellsB : forall L s l n p1 p2 p3 resv,
  zs_call_cells haI L (rdoB_strm s l n) p1 p2 p3 resv =
  [C8 (wz (dl_NI L + (cs_next_in (ds_strm s) + n))); C4 (wz (cs_avail_in (ds_strm s) - n)); CB 4 p1;
   C8 (wz (wrap64 (cs_total_in (ds_strm s) + n)));
   C8 (wz (dl_NO L + Z.of_nat (length (rev_append l (cs_out_rev (ds_strm s)))))); C4 (wz (cs_avail_out (ds_strm s) - n)); CB 4 p2;
   C8 (wz (wrap64 (cs_total_out (ds_strm s) + n)));
   C8 (wz (msg_ptr haI (cs_msg (ds_strm s)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0);
   C4 (wz (cs_data_type (ds_strm s))); CB 4 p3; C8 (wz (P.Zg_fw_model.rbn_adler s l)); C8 resv].
Proof.
  intros. unfold zs_call_cells, zs_priv_cells, rdoB_strm, rboB_strm, P.Zg_fw_model.rbn_adler, cs_emit. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; reflexivity.
Qed.
Lemma rdoB_out : forall s l n, cs_out_rev (rdoB_strm s l n) = rev_append l (cs_out_rev (ds_strm s)).
Proof. intros. unfold rdoB_strm, rboB_strm, cs_emit. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; reflexivity. Qed.

Section RDO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L flush ai0 j0 rest0 lo r me.
Let DIr := SINVr RT Σ0 L flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).

Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X5 : deflate_state) (n last : Z).
Hypothesis RN : 0 <= n < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X5) < 2^31.
Hypothesis RTO : 0 <= cs_total_out (ds_strm X5) < 2^64.
Let nout := dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X5))).
Let l := rb_bytes X5 n.

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.

Definition KLATCH (X' : deflate_state) : Prop := forall x1 x10 x11 x12 x13 x20 x22 x27,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_LATCH Σ c Q x1 x10 x11 x12 x13 (wz 65535) x20 (wz last) x22 (wz (dl_As L + 16)) (wz (dl_As L + 40)) x27 X'.
Definition KRB1 : Prop := forall x13 x20 x22,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me ZB_READ_BUF Σ c Q (wz STB_RB1_RA) (wz (dl_S L)) (wz nout) (wz n) x13
     (wz 65535) x20 (wz last) x22 (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz n) X5.
Hypothesis KL0 : n = 0 -> KLATCH X5.
Hypothesis KRB : n <> 0 -> KRB1.

Lemma stoB_rdoq : forall x1 x10 x11 x12 x13 x20 x22,
  KG RT Σ0 L flush ai0 j0 rest0 lo r me STB_RDOQ Σ c Q x1 x10 x11 x12 x13 (wz 65535) x20 (wz last) x22 (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz n) X5.
Proof.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. pose proof HGEOM as (LO & SPH & LOS).
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  unfold STB_RDOQ.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  {   unfold KLATCH, KG in KL0. eapply (KL0 ltac:(lia)). exact DI0. }
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zS _ _ LAY) as SEPzS. unfold apart, sh_apart in SEPSs, SEPzs, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bsegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X5 m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. clear LAY0 || idtac. fold nout in ZS.

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.
  zstep. ck3. sl. zs. zstep. zstep.
  unfold KRB1, KG in KRB. eapply (KRB ltac:(lia)). exact DI0.
Qed.

Hypothesis KL1 : n <> 0 -> KLATCH (st_rdo X5 n).
Hypothesis RNA : n <> 0 -> n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5).

Lemma stoB_cnt2 : forall x1 x10 x11 x12 x13 x20 x22, n <> 0 ->
  KGr RT Σ0 L flush ai0 j0 rest0 lo r me STB_RB1_RA Σ c Q x1 x10 x11 x12 x13 (wz 65535) x20 (wz last) x22 (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz n) X5 l n.
Proof.
  intros until x22. intros NZ. unfold KGr. intros F fc. intros until m'. intros DI0. pose proof HGEOM as (LO & SPH & LOS). pose proof (RNA NZ) as [RNa RNb].
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as ((zp1 & zp2 & zp3 & zresv & ZS) & ST & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  unfold rbB_cells in ZS.
  pose proof ENV as ENV0. destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zS _ _ LAY) as SEPzS. unfold apart, sh_apart in SEPSs, SEPzs, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bsegs m') as WM.
  pose proof (sinvr_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X5 l n m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] m') as MUf.
  pose proof ST as ST0. open_DST ST. open_A GA. clear LAY0 || idtac.
  assert (LL : length l = Z.to_nat n) by (subst l; apply P.Z_dkit.arr_slice_length').
  assert (KL : (length (cs_out_rev (ds_strm X5)) + Z.to_nat n <= length rest0)%nat) by (pose proof (unbox _ ROOM) as R5; rewrite LL in R5; exact R5).
  assert (OL : length (outv rest0 (cs_emit (ds_strm X5) l)) = length rest0) by (apply outv_length; rewrite P.Z_dkit.cs_emit_out_len, LL; exact KL).
  fold nout in ZS. unfold dout in DOUT. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_RB1_RA.

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.

  zstep. ck3. sl. zs. zstep. zstep. rewrite (Z.mod_small n) by lia. zstep. gF. gF. gF. zstep. sl. zs.

  zstep. ck3. sl. zs. zs. zstep. zs. ck3. sl. zs. zstep. zs.

  zstep. name_mem mC.
  assert (DI6 : DI Σ c (st_rdo X5 n) mC).
  { rewrite (st_rdo_setB X5 n) by lia. fold l.
    apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mC _ ENV0 PR ZSM MU WM WM0); [assumption| exact STK| exact ZSH| | | | exact FR].
    - clear - ZS ST0 GA MUf LAY SEPSs Rs0 Rs1 RS0 RS1 LL KL OL RNa RNb RN RAO RTO. split.
      + exists zp1, zp2, zp3, zresv. dsred. rewrite rdo_cellsB. rewrite rev_append_rev, length_app, length_rev, LL, Nat2Z.inj_add, Z2Nat.id by lia. fold nout. close_cells ZS.
      + pose proof (la_Sw _ _ LAY) as S2. pose proof (la_Sp _ _ LAY) as S3. pose proof (la_Sh _ _ LAY) as S4. pose proof (la_Sb _ _ LAY) as S5. unfold apart in S2, S3, S4, S5.
        apply Z_fwA.DST_set_strmA. apply (DST_agree haI bsegs m' mC L X5 ST0). eapply (ag_blocks_munch haI); [exact LAY| exact MUf| ..]; cbn [disjoint_from]; lia.
    - pose proof (unbox _ BOUT) as DOUT. clear - DOUT MUf OL IO LO SPH. pose proof (io_oS _ _ _ _ _ _ IO) as S1. pose proof (io_no _ _ _ _ _ _ IO) as S3. unfold apart in S1.
      unfold dout. dsred. replace (outv rest0 (rdoB_strm X5 l n)) with (outv rest0 (cs_emit (ds_strm X5) l)) by (unfold outv; rewrite rdoB_out; reflexivity).
      apply (u8arr_agree bsegs m' mC _ _ DOUT). rewrite OL. apply (agree_iv_of_munch _ m' mC _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
    - clear - KL LL. dsred. constructor. rewrite rdoB_out, rev_append_rev, length_app, length_rev, LL. lia. }
  unfold KLATCH, KG in KL1. eapply (KL1 NZ). exact DI6.
Qed.
End RDO.
