(* W5BD clone (                         ,                       ): W5BR/G/Zg_stoA_emit.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_stoA_emit.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA_emit.v from live:BOBb/Zg_stoA_emit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_slow_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_defl_path.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dkit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_head.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Zg_sto_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored7.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored8.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_defl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Zg_stoA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_tr_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.ZA_tremit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_slowA_pass.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)







































(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.

Lemma srliw8' : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 8) = Z.shiftr x 8. Proof. intros x Hx. assert (E : bv_wrap 32 x = x) by (apply bv_wrap_small; unfold bv_modulus; cbn; lia). rewrite E. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256. pose proof (Z.div_pos x 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound x 256 x ltac:(lia) ltac:(lia)). lia. Qed.
Lemma patbA1 : forall len, 0 <= len < 2^31 -> bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 len) 8))) mod 2^8 = wrap8 (Z.shiftr len 8) mod 2^8. Proof. intros len H. rewrite srliw8' by lia. apply P.Zg_sto_emit.patb1. lia. Qed.
Lemma wrap32_lxor_ones : forall len, 0 <= len -> bv_wrap 32 (Z.lxor len 18446744073709551615) = wrap32 (Z.lnot len). Proof. intros len H. unfold bv_wrap, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. rewrite wrap32_mod. change 4294967296 with (2^32). rewrite <- !Z.land_ones by lia. change 18446744073709551615 with (Z.ones 64). apply Z.bits_inj'; intros n Hn. rewrite !Z.land_spec, Z.lxor_spec, Z.lnot_spec, !Z.testbit_ones_nonneg by lia. destruct (Z.ltb_spec n 32); destruct (Z.ltb_spec n 64); cbn [andb]; rewrite ?andb_false_r, ?andb_true_r, ?xorb_true_r; try reflexivity; lia. Qed.
Lemma patbA3 : forall len, 0 <= len -> bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.lxor len 18446744073709551615)) 8))) mod 2^8 = wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8) mod 2^8. Proof. intros len H. rewrite wrap32_lxor_ones by lia. assert (R : 0 <= wrap32 (Z.lnot len) < 2^32) by (rewrite wrap32_mod; apply Z.mod_pos_bound; lia). assert (E : bv_swrap 32 (Z.shiftr (wrap32 (Z.lnot len)) 8) = Z.shiftr (wrap32 (Z.lnot len)) 8). { apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 `div` 2) with 2147483648. rewrite Z.shiftr_div_pow2 by lia. change (2^8) with 256. pose proof (Z.div_pos (wrap32 (Z.lnot len)) 256 ltac:(lia) ltac:(lia)). pose proof (Z.div_lt_upper_bound (wrap32 (Z.lnot len)) 256 (2^24) ltac:(lia) ltac:(lia)). lia. } rewrite E. rewrite P.Z_tr_emit.lo8_wz_wrap8; [reflexivity|]. rewrite Z.shiftr_div_pow2 by lia. pose proof (Z.div_pos (wrap32 (Z.lnot len)) (2^8) ltac:(lia) ltac:(lia)). pose proof (Z.div_le_upper_bound (wrap32 (Z.lnot len)) (2^8) (wrap32 (Z.lnot len)) ltac:(lia) ltac:(lia)). lia. Qed.
Section EMIT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).

Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X X1 : deflate_state).
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 65536.
Hypothesis HH : sb_hdr X <= cs_avail_out (ds_strm X).
Hypothesis EX1 : X1 = tr_stored_block X None 0 (sb_lastv X flush).
Hypothesis RP1 : 4 <= ds_pending X1 <= 4 * lbG.
Let left := ds_strstart X - ds_block_start X.
Let last := sb_lastv X flush.
Let X2 := sb_patch X1 (sb_len X).

(* 1.4: no `sext.w s4,s6` before the call; the break flag s11 (x20 here) is still 1, left stays in s7 (x22). *)
Definition KFP1 : Prop := forall x11 x12 x13,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me ZA_FLUSH_PENDING Σ c Q (wz STB_FP1_RA) (wz (dl_S L)) x11 x12 x13
     (wz 65535) (wz 1) (wz last) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz (sb_len X)) X2.
Hypothesis KF : KFP1.

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.

Lemma stoB_emit : forall x1 x10 x11 x12 x13,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_TSB1_RA Σ c Q x1 x10 x11 x12 x13 (wz 65535) (wz 1) (wz last) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz (sb_len X)) X1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. pose proof HGEOM as (LO & SPH & LOS).
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & Rb16 & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zb _ _ _ _ _ LAY) as SEPzb. pose proof (lag_sb _ _ _ _ _ LAY) as SEPsb. pose proof (lag_Sb _ _ _ _ _ LAY) as SEPSb.
  unfold apart, sh_apart in SEPSs, SEPzs, SEPzb, SEPsb, SEPSb.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 4 * lbG) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bosegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X1 m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof (munch_refl [(dl_Ab L, dl_Ab L + 4 * lbG)] m') as MUf.
  pose proof DR as [ZS ST]. pose proof ST as ST0. open_DSTAGs ST. open_A GA. open_pendGs Gpend. pose proof (lnag_pend _ LENS) as LNP. clear LAY0 || idtac.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  pose proof (sb_keep X None 0 last) as KK. cbv zeta in KK. rewrite <- EX1 in KK. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
  unfold STB_TSB1_RA.

  zstep. zstep. zstep. slT. zstep. zstep. zstep. slT.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl.
  pb_store Gpend (ds_pending_buf X1) (4 * lbG) (dl_Ab L) (ds_pending X1 - 4) (wrap8 (sb_len X)) ltac:(apply P.Zg_sto_emit.patb0).

  zstep. slT. zstep. slT.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 (sb_len X))) (4 * lbG) (dl_Ab L) (ds_pending X1 - 3) (wrap8 (Z.shiftr (sb_len X) 8)) ltac:(apply patbA1; lia).

  zstep. slT. zstep. slT.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 (sb_len X))) (ds_pending X1 - 3) (wrap8 (Z.shiftr (sb_len X) 8))) (4 * lbG) (dl_Ab L)
           (ds_pending X1 - 2) (wrap8 (Z.lnot (sb_len X))) ltac:(apply P.Zg_sto_emit.patb2; lia).

  zstep. sl. zstep. sl.
  zs. zs. zstep. zstep. gF. zstep. zstep. zstep. gX. gF.
  ck3. sl. zstep.
  pb_store Gpend (arr_set (arr_set (arr_set (ds_pending_buf X1) (ds_pending X1 - 4) (wrap8 (sb_len X))) (ds_pending X1 - 3) (wrap8 (Z.shiftr (sb_len X) 8))) (ds_pending X1 - 2) (wrap8 (Z.lnot (sb_len X))))
           (4 * lbG) (dl_Ab L) (ds_pending X1 - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot (sb_len X))) 8)) ltac:(apply patbA3; lia).
  name_mem mB.

  (* 1.4: lbu / bnez / ld a0,0(s0) / jal flush_pending (the 1.3.1 `sext.w s4,s6` is gone) *)
  zstep. sl. zs.
  zstep.

  pose proof (sb_patch_keep X1 (sb_len X)) as KK. cbv zeta in KK. fold X2 in KK. destruct KK as (K2s & K2w & K2ws & K2hs & K2lbs & K2bs & K2str & K2p & K2wr & K2bv).
  assert (ES : ds_strm X2 = ds_strm X1) by exact K2s.
  assert (ST2 : DSTAGs haI bosegs mB L X2 wsG hsG lbG).
  { clear - GRw GRh GRl GRwa GRha GRla ST0 MUf GA Gpend LENS LAY LNP SEPsb Rb0 Rb1 Rs0 Rs1 RP1.
    destruct ST0 as [_ GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead _ _ _].
    tr_groupsAGs MUf.
    unfold X2, sb_patch. cbv zeta.
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| unfold dpendGs; dsred; exact Gpend| | exact LAY| assumption| assumption].
    constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| ].
    dsred. rewrite !arr_len_set. exact LNP. }
  assert (DI2 : DI Σ c X2 mB).
  { apply (sinv_silent RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X1 m' mB X2 DI0 MU WM); [assumption| exact STK| exact ZSH| | | | exact FR].
    - split; [| exact ST2]. rewrite ES. clear - GRw GRh GRl GRwa GRha GRla ZS MUf SEPSb. apply (dzs_munch haI bosegs m' mB L _ _ ZS MUf). cbn [disjoint_from]. lia.
    - rewrite ES. clear - GRw GRh GRl GRwa GRha GRla DOUT ROOM MUf IO LO SPH. pose proof (iog_ob _ _ _ _ _ _ _ _ _ IO) as S1. unfold apart in S1.
      apply (dout_agree bosegs m' mB L rest0 _ DOUT (unbox _ ROOM)). apply (agree_iv_of_munch _ m' mB _ _ MUf); [pose proof (iog_no _ _ _ _ _ _ _ _ _ IO); lia| pose proof (iog_no _ _ _ _ _ _ _ _ _ IO); lia| cbn [disjoint_from]; lia].
    - rewrite ES. exact ROOM. }
  unfold KFP1, KG in KF. eapply KF. exact DI2.
Qed.
End EMIT.
Arguments KFP1 : clear implicits.
