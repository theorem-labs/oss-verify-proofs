(* W5BD clone (                         ,                       ): W5BR/G/Zg_stoA_copy.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_stoA_copy.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_stoA_copy.v from live:BOBB/Zg_stoA_copy.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb 0ca1adf1a2ac8ec4491661d9abd7d30b *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflStored4.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_dioG.slia_W5BR_A_ZG_dioG. (* slia pin (        applier): winner W5BR/A/ZG_dioG.v *)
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
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac pg := match goal with |- ?g => idtac g end.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into id end.

Ltac gU := zstep; gdecide_false.

Section COPY.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush ai0 : Z) (j0 : list byte) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : sto_ctxB RT Σ0 L wsG hsG lbG flush inp rest0 lo r me.
Let DI := SINV RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let DIo := SINVo RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me.
Let fbw : word := wz (bv_unsigned (r_sp r) + -240).

Variables (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X4 : deflate_state) (left len last : Z).
Hypothesis RBS : 0 <= ds_block_start X4 <= ds_strstart X4.
Hypothesis RSTR : ds_strstart X4 <= (2 * wsG).
Hypothesis ELEFT : left = ds_strstart X4 - ds_block_start X4.
Hypothesis RLEN : 0 <= len <= 65535.
Hypothesis RAO4 : 0 <= cs_avail_out (ds_strm X4) < 2^31.
Hypothesis RTO4 : 0 <= cs_total_out (ds_strm X4) < 2^64.
Let n1 := lc_len left len.
Hypothesis RN1 : left <> 0 -> n1 <= cs_avail_out (ds_strm X4).
Let nout := dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X4))).
Let l1 := arr_slice (ds_window X4) (ds_block_start X4) n1.
Let X5 := st_lcopy X4 n1.

Lemma HGEOM : lo + 0x10180 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo.
Proof. pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (A1 & A2 & A3 & _). split; [exact A1| split; [exact A2| exact A3]]. Qed.
Lemma RNL : 0 <= n1 <= len /\ n1 <= left.
Proof. pose proof RBS. subst n1 left. unfold lc_len. destruct (Z.ltb_spec len (ds_strstart X4 - ds_block_start X4)); lia. Qed.

Definition KRDOQ (X' : deflate_state) (rest : Z) : Prop := forall x1 x10 x11 x12 x13 x20 x22,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_RDOQ Σ c Q x1 x10 x11 x12 x13 (wz 65535) x20 (wz last) x22 (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz rest) X'.
(* 1.4: n1 = MIN (len, left) is in s11 (x20 here) and a2; left stays in s7 (x22) *)
Definition KMC1 : Prop := forall x13,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me e_asan_memcpy Σ c Q (wz STB_MC1_RA) (wz nout) (wz (dl_Aw L + ds_block_start X4)) (wz n1) x13
     (wz 65535) (wz n1) (wz last) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz len) X4.
Hypothesis KR0 : left = 0 -> KRDOQ X4 len.
Hypothesis KM : left <> 0 -> KMC1.

Lemma stoB_disp2 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 w22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m' : mem),
  DI Σ c X4 m' -> left <> 0 -> w22 = wz n1 ->
  evt bosegs Q (MS (mkR x1 fbw (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 152)) x10 x11 x12 x13 x14 x15 x16 x17
                    (wz (gsh (dl_As L))) (wz 65535) (wz (gsh (dl_As L + 152))) (wz len) (wz last) (wz left) (wz SHB) (wz (dl_As L + 16)) (wz (dl_As L + 40)) w22 x28 x29 x30 x31)
               F (wz 0x8e6d8) fc None m' (seg_rom bosegs)).
Proof.
  intros until m'. intros DI0 NZ ->. cbv delta [fbw]. pose proof HGEOM as (LO & SPH & LOS). pose proof RNL as (Rn1 & Rn2).
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. unfold apart, sh_apart in SEPSs, SEPzs, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bosegs m') as WM.
  pose proof (sinv_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X4 m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.

  (* 1.4: s+96 is loaded once (ld a0,72(sp)), no second `ld a1,112(sp)` *)
  zs. ck3. sl. zstep. sl. zs. zs.

  zstep. zstep. zstep. gU. zstep. zstep. zstep. zstep. gU.

  (* 1.4: `mv a2,s11` (n1 is already 64-bit), no sll / srl zero-extension *)
  zstep. ck3. sl. zs. zstep. zstep.
  unfold KMC1, KG in KM. fold nout. replace (ds_block_start X4 + dl_Aw L) with (dl_Aw L + ds_block_start X4) by lia. eapply (KM NZ). exact DI0.
Qed.

Lemma stoB_disp : forall x1 x10 x11 x12 x13,
  KG RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_FP1_RA Σ c Q x1 x10 x11 x12 x13 (wz 65535) (wz 1) (wz last) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz len) X4.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros. unfold KG. intros F fc. intros until m'. intros DI0. pose proof HGEOM as (LO & SPH & LOS). pose proof RNL as (Rn1 & Rn2).
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  assert (RL : 0 <= left <= (2 * wsG)) by lia.
  unfold STB_FP1_RA.
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  {   unfold KRDOQ, KG in KR0. eapply (KR0 ltac:(lia)). exact DI0. }
  zstep. zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  -
    apply (stoB_disp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 ltac:(lia)). f_equal. cbv delta [n1]. unfold lc_len. destruct (Z.ltb_spec len left); lia.
  - zstep. apply (stoB_disp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' DI0 ltac:(lia)). f_equal. cbv delta [n1]. unfold lc_len. destruct (Z.ltb_spec len left); lia.
Qed.

Hypothesis KR1 : left <> 0 -> KRDOQ X5 (len - n1).

Lemma stoB_cnt1 : forall x1 x10 x11 x12 x13, left <> 0 ->
  KGo RT Σ0 L wsG hsG lbG flush ai0 j0 rest0 lo r me STB_MC1_RA Σ c Q x1 x10 x11 x12 x13 (wz 65535) (wz n1) (wz last) (wz left) (wz (dl_As L + 16)) (wz (dl_As L + 40)) (wz len) X4 l1.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  intros until x13. intros NZ. unfold KGo. intros F fc. intros until m'. intros DI0. pose proof HGEOM as (LO & SPH & LOS). pose proof RNL as (Rn1 & Rn2).
  pose proof (RN1 NZ) as RN.
  pose proof (ctx_geomB RT Σ0 L flush inp rest0 lo r me CTX) as (_ & _ & _ & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP].
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -240)) = bv_unsigned (r_sp r) + -240) by (apply unsigned_lit; lia).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM). unfold stoB_spills, deflA_saved in FR. cbv zeta in FR. cbn [app] in FR.
  pose proof ENV as ENV0. destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as ((Rs0 & Rs16 & Rs1) & (Rw0 & _ & Rw1) & (Rp0 & _ & Rp1) & (Rh0 & _ & Rh1) & (Rb0 & _ & Rb1) & (RS0 & RS8 & RS1 & RSt)). cbn [di_top haI] in RSt.
  pose proof BEL as BEL'. below_openAG BEL'. pose proof IO as IO'. io_openAG IO'. unfold zlength in *.
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (lag_Ss _ _ _ _ _ LAY) as SEPSs. pose proof (lag_zs _ _ _ _ _ LAY) as SEPzs. pose proof (lag_zS _ _ _ _ _ LAY) as SEPzS. unfold apart, sh_apart in SEPSs, SEPzs, SEPzS.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  pose proof (munch_refl (deflA_W L wsG hsG lbG rest0 lo r) m') as MU. unfold deflA_W, slow_W in MU. pose proof (wmono_refl bosegs m') as WM.
  pose proof (sinvo_AM RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c X4 l1 m' DI0) as AM. unfold deflA_W, slow_W in AM.
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] m') as MUf.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DSTAGs ST. open_A GA. clear LAY0 || idtac.
  unfold dout in DOUT.
  assert (LL1 : length l1 = Z.to_nat n1) by (subst l1; apply P.Z_dkit.arr_slice_length').
  assert (KL : (length (cs_out_rev (ds_strm X4)) + Z.to_nat n1 <= length rest0)%nat) by (pose proof (unbox _ ROOM) as R5; rewrite LL1 in R5; exact R5).
  assert (OL : length (outv rest0 (cs_emit (ds_strm X4) l1)) = length rest0) by (apply outv_length; rewrite P.Z_dkit.cs_emit_out_len, LL1; exact KL).
  fold nout in ZS. pose proof (P.Z_slow_kit.box _ DOUT) as BOUT. clear DOUT.
  unfold STB_MC1_RA.

  zstep. sl. zs. gF. zstep. al8 (dl_S L). gF.

  zstep. ck3. sl. zs. zstep. gF. zstep. zstep. zstep. gU. zstep. sl. zs.

  zstep. ck3. sl. zs. zs. zs.

  zstep. ck3. sl. zs. zstep. zs.

  zstep. sl. zs. zstep. zstep. zstep.
  rewrite (slti0_false n1) by lia. rewrite (slt_lxor (ds_block_start X4 + n1) (ds_block_start X4)) by lia.
  replace (ds_block_start X4 + n1 <? ds_block_start X4) with false by (symmetry; apply Z.ltb_ge; lia). cbn [Z.b2z].
  gF. zstep. sl. zs.

  zs. name_mem mC.

  assert (DI5 : DI Σ c X5 mC).
  { apply (sinv_rebuild RT Σ0 L flush ai0 j0 inp rest0 lo r me AF CTX Σ c m' mC X5 ENV0 PR ZSM MU WM WM0); [assumption| exact STK| exact ZSH| | | | exact FR].
    - clear - GRw GRh GRl GRwa GRha GRla ZS ST0 GA MUf LAY SEPSs Rs0 Rs1 RS0 RS1 LL1 KL OL Rn1 Rn2 RN RAO4 RTO4 RBS RSTR. unfold X5, st_lcopy. fold l1. split.
      + exists zp1, zp2, zp3, zresv. unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold ZA_ZCALLOC, ZA_ZCFREE. dsred.
        rewrite P.Z_dkit.cs_emit_out_len, LL1, Nat2Z.inj_add, Z2Nat.id by lia. fold nout. close_cells ZS.
      + destruct ST0 as [_ GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS _]. tr_groupsAGs MUf.
        constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                     | unfold dwinGs; dsred; exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY| assumption| assumption].
    - pose proof (unbox _ BOUT) as DOUT. clear - GRw GRh GRl GRwa GRha GRla DOUT MUf OL IO LO SPH. pose proof (iog_oS _ _ _ _ _ _ _ _ _ IO) as S1. pose proof (iog_os _ _ _ _ _ _ _ _ _ IO) as S2. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as S3. unfold apart in S1, S2.
      unfold X5, st_lcopy, dout. fold l1. dsred. apply (u8arr_agree bosegs m' mC _ _ DOUT). rewrite OL.
      apply (agree_iv_of_munch _ m' mC _ _ MUf); [lia| lia| cbn [disjoint_from]; lia].
    - clear - GRw GRh GRl GRwa GRha GRla KL LL1. unfold X5, st_lcopy. dsred. constructor. rewrite P.Z_dkit.cs_emit_out_len, LL1. exact KL. }
  unfold KRDOQ, KG in KR1. eapply (KR1 NZ). exact DI5.
Qed.

End COPY.
Arguments KRDOQ : clear implicits.
Arguments KMC1 : clear implicits.
