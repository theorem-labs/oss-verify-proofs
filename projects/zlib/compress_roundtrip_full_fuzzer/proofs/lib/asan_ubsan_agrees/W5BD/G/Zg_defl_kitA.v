(* W5BD clone (                         ,                       ): W5BR/G/Zg_defl_kitA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Zg_defl_kitA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Zg_defl_kitA.v from live:BOBB/Zg_defl_kitA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb c5410e465dc15e7ae81c68be84e1d247 *)
(* [comment removed for export] *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBLib.ZZExN.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateBlk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.SendModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_defl_kitA.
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma ro_cells_pick : forall (m : mem) A cs pre c post, ro_cells bosegs m A cs -> cs = pre ++ c :: post ->
  ro_cells bosegs m (A + Z.of_nat (cells_size pre)) [c].
Proof.
  intros m A cs pre c post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2. change (c :: post) with ([c] ++ post) in W2, B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

Definition ZA_CFG_TABLE : Z := 0xc0ea0.

Lemma cfgA_cell_lib : forall (m : mem) lv, LIB_A m -> 4 <= lv <= 9 -> ro_cells bosegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_SLOW)].
Proof.
  intros m lv LB H. pose proof (LIB_A_configuration_table m LB) as T. unfold ZA_CFG_TABLE, ZA_DEFLATE_SLOW.
  assert (C : lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]].
  - exact (ro_cells_pick m 0xc0ea0 _ (firstn 24 LIBC_configuration_table) _ (skipn 25 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc0ea0 _ (firstn 29 LIBC_configuration_table) _ (skipn 30 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc0ea0 _ (firstn 34 LIBC_configuration_table) _ (skipn 35 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc0ea0 _ (firstn 39 LIBC_configuration_table) _ (skipn 40 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc0ea0 _ (firstn 44 LIBC_configuration_table) _ (skipn 45 LIBC_configuration_table) T eq_refl).
  - exact (ro_cells_pick m 0xc0ea0 _ (firstn 49 LIBC_configuration_table) _ (skipn 50 LIBC_configuration_table) T eq_refl).
Qed.

Section KITG.
Variable RT : rt_sig.

Record defl_ctxG (Σ0 : rts RT) (L : dlay) (wsG hsG lbG : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop := mkDctxG {
  dg_lo : lo + ZA_DEFL_STACK <= bv_unsigned (r_sp r);
  dg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dg_top : bv_unsigned (r_sp r) + 16 <= USTACK_TOP;
  dg_los : 0x7fff7f800000 <= lo;
  dg_lay : dlay_okAG haI L wsG hsG lbG;
  dg_bel : dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r));
  dg_io : dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r));
  dg_din : din bosegs me L inp;
  dg_low : rt_sp0 RT Σ0 - STACK_WIN <= lo;
  dg_sp0 : bv_unsigned (r_sp r) <= rt_ceil RT Σ0;
  dg_live : forall c, In c (dchunksAG L wsG hsG lbG) -> In c (rt_live RT Σ0);
  dg_frame : shome (rt_live RT Σ0) (rt_frames RT Σ0) (dchunksAG L wsG hsG lbG) (dl_S L);
  dg_frames : (length (rt_frames RT Σ0) + ZA_FRAMES <= FRAMES_MAX)%nat;
  dg_inch : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 (bv_unsigned (r_sp r)) (dl_NI L) (zlength inp);
  dg_outch : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0));
  dg_fl : 0 <= flush <= Z_BLOCK;
  dg_credit : 0 <= rt_credit RT Σ0;
  dg_tp : r_tp r = wz TP_A }.

Section CTXG.
Variables (Σ0 : rts RT) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : fcsr0) (me : mem).
Let fbw : word := wz (bv_unsigned (r_sp r) + -256).
Let DI := DINVA RT Σ0 L wsG hsG lbG rest0 lo r me.
Hypothesis AF : art_facts RT.
Hypothesis CTX : defl_ctxG Σ0 L wsG hsG lbG flush inp rest0 lo r me.

Lemma ctx_geomG :
  lo + 0x10800 <= bv_unsigned (r_sp r) /\ bv_unsigned (r_sp r) + 16 <= 2^47 /\ 0x7fff7f800000 <= lo
  /\ dlay_okAG haI L wsG hsG lbG /\ dlay_belowAG L wsG hsG lbG lo (bv_unsigned (r_sp r)) /\ dio_sepAG haI L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo (bv_unsigned (r_sp r)).
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP]. unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact LAY|]. split; [exact BEL| exact IO].
Qed.

Lemma defl_dinG : forall m, rt_pres_fp (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r)) (deflA_W L wsG hsG lbG rest0 lo r) me m -> din bosegs m L inp.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m PR. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof BEL as B0. below_openAG B0. unfold USTACK_TOP in TOP.
  (* gzio (io_in): with no input the input's bytes are an empty interval *)
  destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ].
  { apply (din_agree bosegs me m L inp DIN). intros a Ha. unfold zlength in Z0. lia. }
  assert (Pn : 0 < zlength inp) by (unfold zlength in *; lia).
  pose proof (iog_ni _ _ _ _ _ _ _ _ _ IO Pn) as IOi. pose proof (iog_no _ _ _ _ _ _ _ _ _ IO) as IOo. unfold zlength in *.
  destruct INC as [E|[(p & k & INp & P1 & P2)|(K1 & K2 & _)]]; [exfalso; rewrite E in Pn; cbn in Pn; lia| |];
    (apply (din_agree bosegs me m L inp DIN); intros a Ha; unfold zlength in *; unfold wa; apply PR;
     [| rewrite unsigned_lit by lia; unfold deflA_W, slow_W; cbn [outside];
        pose proof (iog_io _ _ _ _ _ _ _ _ _ IO Pn) as J0; pose proof (iog_is _ _ _ _ _ _ _ _ _ IO Pn) as J1;
        pose proof (iog_iw _ _ _ _ _ _ _ _ _ IO Pn) as J2; pose proof (iog_ip _ _ _ _ _ _ _ _ _ IO Pn) as J3;
        pose proof (iog_ih _ _ _ _ _ _ _ _ _ IO Pn) as J4; pose proof (iog_ib _ _ _ _ _ _ _ _ _ IO Pn) as J5;
        pose proof (iog_iS _ _ _ _ _ _ _ _ _ IO Pn) as J6; unfold apart, io_low in *; repeat split; lia]).
  - right; right; left. exists p, k. split; [exact INp|]. rewrite unsigned_lit by lia. lia.
  - left. rewrite unsigned_lit by lia. lia.
Qed.

Lemma deflG_W_client : forall Σ c, za_same RT Σ0 Σ c -> wclient (deflA_W L wsG hsG lbG rest0 lo r) (rt_live RT Σ) (rt_frames RT Σ) lo.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c (LVe & FRe & SPe & _). destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV HOME FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. pose proof BEL as B0. below_openAG B0. pose proof IO as I0. io_openAG I0. unfold zlength in *.
  unfold deflA_W, slow_W. rewrite LVe, FRe.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP in *; lia|].
  apply wclient_cons; [intros x Hx; home_ac|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_As L), 5968; split; [apply LV; do 4 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Aw L), (2 * wsG); split; [apply LV; do 3 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ap L), (2 * wsG); split; [apply LV; do 2 right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ah L), (2 * hsG); split; [apply LV; right; left; reflexivity| lia]|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (dl_Ab L), (4 * lbG); split; [apply LV; left; reflexivity| lia]|].
  apply wclient_cons; [| apply wclient_nil].
  intros x Hx. destruct OUC as [E|(p & kk & INp & P1 & P2)]; [rewrite E in Hx; cbn in Hx; lia|].
  right; right; left. exists p, kk. split; [exact INp| lia].
Qed.

Lemma deflG_W_lib : forall x, in_ranges LIB_FP x -> outside (deflA_W L wsG hsG lbG rest0 lo r) x.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. pose proof (LIB_FP_range x Hx) as R. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  destruct (lag_s _ _ _ _ _ LAY) as (_ & _ & _ & Hs). destruct (lag_w _ _ _ _ _ LAY) as (_ & _ & _ & Hw). destruct (lag_p _ _ _ _ _ LAY) as (_ & _ & _ & Hp).
  destruct (lag_h _ _ _ _ _ LAY) as (_ & _ & _ & Hh). destruct (lag_b _ _ _ _ _ LAY) as (_ & _ & _ & Hb). destruct (lag_S _ _ _ _ _ LAY) as (_ & _ & _ & HS).
  pose proof (iog_img _ _ _ _ _ _ _ _ _ IO) as Ho. cbn [di_top haI] in Hs, Hw, Hp, Hh, Hb, HS, Ho.
  unfold deflA_W, slow_W. cbn [outside]. unfold SEGTOP_A, ZA_SEGTOP in *. repeat split; lia.
Qed.

Lemma deflG_W_zsh : forall x, shad (dl_S L) <= x < shad (dl_S L) + 14 -> outside (deflA_W L wsG hsG lbG rest0 lo r) x.
Proof using CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros x Hx. destruct CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  pose proof (lag_zs _ _ _ _ _ LAY) as Z1. pose proof (lag_zw _ _ _ _ _ LAY) as Z2. pose proof (lag_zp _ _ _ _ _ LAY) as Z3. pose proof (lag_zh _ _ _ _ _ LAY) as Z4.
  pose proof (lag_zb _ _ _ _ _ LAY) as Z5. pose proof (lag_zS _ _ _ _ _ LAY) as Z6. pose proof (iog_zo _ _ _ _ _ _ _ _ _ IO) as Z7. unfold sh_apart in Z1, Z2, Z3, Z4, Z5, Z6, Z7.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (_ & _ & _ & _ & _ & RS).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold K_HIGH_SHADOW_hi in SR.
  unfold deflA_W, slow_W. cbn [outside]. unfold SHB in *. repeat split; lia.
Qed.

Lemma denvG_AM : forall Σ c (m : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -256) lo -> za_same RT Σ0 Σ c ->
  forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c m ENV ZS m' MU WM.
  apply (ART_of_munch RT AF Σ m m' _ lo (deg_art _ _ _ _ _ _ _ _ _ ENV) (deg_low _ _ _ _ _ _ _ _ _ ENV) MU WM). exact (deflG_W_client Σ c ZS).
Qed.

Lemma dinvG_AM : forall Σ c X spc m, DI Σ c X spc m ->
  forall m', munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> ART RT Σ m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X spc m (_ & _ & _ & _ & ENV & _ & _ & ZS) m' MU WM. exact (denvG_AM Σ c m ENV ZS m' MU WM).
Qed.

Lemma denvG_silent : forall Σ c (m m' : mem), denvAG RT Σ m L wsG hsG lbG (bv_unsigned (r_sp r) + -256) lo -> za_same RT Σ0 Σ c ->
  munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bosegs m' (dl_S L) 14 ->
  denvAG RT Σ m' L wsG hsG lbG (bv_unsigned (r_sp r) + -256) lo.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c m m' ENV ZS MU WM MI STK ZSH. pose proof (denvG_AM Σ c m ENV ZS m' MU WM) as HA.
  destruct ENV as [HA0 MI0 ST0 LOW TOP AL SP0 LV FRM ZSH0 FRS LB]. constructor; try assumption.
  apply (LIB_A_of_munch m m' _ LB MU). exact deflG_W_lib.
Qed.

Lemma za_same_refl0G : za_same RT Σ0 Σ0 0.
Proof. unfold za_same. repeat split; first [lia | exact (fun _ h => h)]. Qed.

Lemma dinvG_intro : forall m' X spc,
  denvAG RT Σ0 me L wsG hsG lbG (bv_unsigned (r_sp r)) lo ->
  munch (deflA_W L wsG hsG lbG rest0 lo r) me m' -> wmono bosegs me m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bosegs m' (dl_S L) 14 ->
  DREPAGs haI bosegs m' L X wsG hsG lbG -> dout bosegs m' L rest0 (ds_strm X) -> Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -256) (spc ++ deflA_saved r) ->
  DI Σ0 0 X spc m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros m' X spc ENV MU WM MI STK ZSH DR DO RM FR. pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  destruct ENV as [HA0 MI0 ST0 LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH0 FRS0 LB0].
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - constructor; try assumption.
    + apply (ART_of_munch RT AF Σ0 me m' _ lo HA0 LOW MU WM). exact (deflG_W_client Σ0 0 za_same_refl0G).
    + unfold USTACK_TOP. lia.
    + replace (bv_unsigned (r_sp r) + -256) with (bv_unsigned (r_sp r) + (-16) * 16) by lia. rewrite Z_mod_plus_full. exact SP16.
    + lia.
    + apply (LIB_A_of_munch me m' _ LB0 MU). exact deflG_W_lib.
  - split; [intros a Ha Ho; exact (MU a Ho)|]. split; [exact WM| exact za_same_refl0G].
Qed.

Lemma dinvG_silent : forall Σ c X spc m m' X' spc',
  DI Σ c X spc m -> munch (deflA_W L wsG hsG lbG rest0 lo r) m m' -> wmono bosegs m m' -> mem_inv bosegs m' ->
  stk bosegs m' lo (bv_unsigned (r_sp r) + -256) -> zsh bosegs m' (dl_S L) 14 ->
  DREPAGs haI bosegs m' L X' wsG hsG lbG -> dout bosegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  rw_cells bosegs m' (bv_unsigned (r_sp r) + -256) (spc' ++ deflA_saved r) ->
  DI Σ c X' spc' m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c X spc m m' X' spc' DI0 MU WM MI STK ZSH DR DO RM FR.
  destruct DI0 as (_ & _ & _ & _ & ENV & PR & WM0 & ZS).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split; [exact FR|]. split.
  - exact (denvG_silent Σ c m m' ENV ZS MU WM MI STK ZSH).
  - split; [| split; [exact (wmono_trans _ _ _ _ WM0 WM)| exact ZS]].
    intros a Ha Ho. rewrite (MU a Ho). exact (PR a Ha Ho).
Qed.

Lemma dinvG_call : forall Σ Σ' c cost X spc m m' X' Wc,
  DI Σ c X spc m -> cells_size spc = 152%nat ->
  rt_after RT Σ' (bv_unsigned (r_sp r) + -256) lo m m' -> za_same RT Σ Σ' cost ->
  rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) Wc m m' ->
  (forall x, outside (deflA_W L wsG hsG lbG rest0 lo r) x -> outside Wc x) ->
  (forall x, bv_unsigned (r_sp r) + -256 <= x < bv_unsigned (r_sp r) -> outside Wc x) ->
  DREPAGs haI bosegs m' L X' wsG hsG lbG -> dout bosegs m' L rest0 (ds_strm X') -> Box (length (cs_out_rev (ds_strm X')) <= length rest0)%nat ->
  DI Σ' (c + cost) X' spc m'.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ Σ' c cost X spc m m' X' Wc DI0 SZ RA ZS' PR' HWo HWf DR DO RM.
  destruct DI0 as (_ & _ & _ & FR & ENV & PR & WM0 & ZS). pose proof CTX as [LO SP16 TOP LOS LAY BEL IO DIN LOW SP0 LV FRM FRS INC OUC FL CR TP].
  unfold ZA_DEFL_STACK, RT_STACK in LO. unfold USTACK_TOP in TOP.
  assert (PW : forall a : word, (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (r_sp r) + -256) x /\ outside Wc x) (bv_unsigned a) -> m' a = m a)
    by (intros a [H1 H2]; exact (PR' a H1 H2)).
  split; [exact DR|]. split; [exact DO|]. split; [exact RM|]. split.
  - apply (rw_cells_agree bosegs m m' _ _ FR). pose proof (rw_cells_bound bosegs m _ _ FR) as B.
    rewrite cells_size_app, SZ in B |- *. change (cells_size (deflA_saved r)) with 104%nat in B |- *.
    apply (agree_iv_of_pw _ m m' _ _ PW); [lia| lia|]. intros x Hx. split; [left; unfold USTACK_TOP; lia| apply HWf; lia].
  - split; [| split; [| split]].
    + apply (denvAG_ret RT AF Σ Σ' m m' L _ lo cost Wc ENV); [destruct (lag_S _ _ _ _ _ LAY) as (_ & H8 & _); exact H8| exact RA| exact ZS'| exact PR'| |].
      * intros x Hx. apply HWo. exact (deflG_W_zsh x Hx).
      * intros x Hx. apply HWo. exact (deflG_W_lib x Hx).
    + intros a Ha Ho. destruct ZS as (LVe & FRe & SPe & _). rewrite (PR' a); [exact (PR a Ha Ho)| | apply HWo; exact Ho].
      apply (aclient_mono (rt_live RT Σ0) (rt_frames RT Σ0) (bv_unsigned (r_sp r))); [exact Ha| rewrite LVe; auto| rewrite FRe; auto| lia].
    + destruct RA as (_ & _ & WM' & _). exact (wmono_trans _ _ _ _ WM0 WM').
    + exact (za_same_trans _ _ _ _ _ _ ZS ZS').
Qed.

Lemma cfgA_cell : forall Σ (m : mem) lv, ART RT Σ m -> LIB_A m -> 4 <= lv <= 9 ->
  ro_cells bosegs m (ZA_CFG_TABLE + lv * 16 + 8) [C8 (wz ZA_DEFLATE_SLOW)] /\ zsh bosegs m ZA_CFG_TABLE 20.
Proof using AF.
  intros Σ m lv HA LB H. split; [exact (cfgA_cell_lib m lv LB H)|]. unfold ZA_CFG_TABLE.
  apply (zsh_of_acc m 0xc0ea0 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
  apply (af_acc_static RT AF Σ m 0xc0ea0 160 HA); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma defl_epiG : forall Σ c (dF : deflate_state) (w : word), DKE RT Σ0 L wsG hsG lbG rest0 lo r me Σ c (defl_retA RT Σ0 L wsG hsG lbG inp rest0 lo r me Σ c dF w) w dF.
Proof using AF CTX GR. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
  intros Σ c dF w. unfold DKE. cbv delta [fbw]. intros F0 fc0. intros until m'. intros DI0 SZ. unfold ZA_DEFL_EPI.
  pose proof ctx_geomG as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & _ & FR & ENV & PR & WM & ZS).
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZSH FRS LB].
  pose proof (rw_cells_app_r' m' _ spc _ FR) as FRS'. rewrite SZ in FRS'. change (Z.of_nat 152) with 152 in FRS'. unfold deflA_saved in FRS'.
  replace (bv_unsigned (r_sp r) + -256 + 152) with (bv_unsigned (r_sp r) + -104) in FRS' by lia.
  assert (EU : bv_unsigned (wz (bv_unsigned (r_sp r) + -256)) = bv_unsigned (r_sp r) + -256) by (apply unsigned_lit; lia).
  do 13 zstep.
  eapply stk_release in FR; [| exact STK| lia]. rewrite cells_size_app, SZ in FR. change (cells_size (deflA_saved r)) with 104%nat in FR.
  replace (bv_unsigned (r_sp r) + -256 + Z.of_nat (152 + 104)) with (bv_unsigned (r_sp r)) in FR by lia.
  zstep. zstep.
  apply evt_done. unfold defl_retA. exn_16. exists m'.
  split; [reflexivity|]. split; [split; [exact HA| split; [exact MI| split; [exact WM| exact FR]]]|].
  split; [exact PR|]. split; [exact ZS|]. split; [exact DR|]. split; [exact (defl_dinG m' PR)| exact DOUT].
Qed.

End CTXG.
End KITG.
