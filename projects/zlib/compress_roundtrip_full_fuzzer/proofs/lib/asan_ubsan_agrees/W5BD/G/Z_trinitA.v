(* W5BD clone (                         ,                       ): W5BR/G/Z_trinitA.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* W5BR geo mover (mmap-port           , B dry run): W5B/A/Z_trinitA.v md5                                  *)
(* w5b-carry P4 (          ): W5B/A/Z_trinitA.v from live:BOBB/Z_trinitA.v, source md5                                 , moved md5                                  *)
(* reloc-p4gzb f21f36f071986e5458250f83c45a55e7 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Trees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_libiface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_trkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.G.Z_trinitA_w.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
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
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.

(* w5b-carry P4: Require of GzBO.BOImage dropped *)


(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section TI.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition init_block_cpsA : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (s : deflate_state) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_As L) -> tp = wz TP_A ->
  DSTAGs haI bosegs m L s wsG hsG lbG -> denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_TRINIT_STACK <= bv_unsigned sp ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_INIT_BLOCK m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
            [(lo, bv_unsigned sp); (dl_As L, dl_As L + DS_SIZE)] 0 m
            (fun _ m' => DSTAGs haI bosegs m' L (init_block s) wsG hsG lbG)).

Local Ltac ul := unfold ZA_TRINIT_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Lemma init_block_proofA : init_block_cpsA.
Proof using AF.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG s lo FDO MST -> ETP ST ENV LOR.
  intros T c Hc Hk.
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  pose proof (stg_lay _ _ _ _ _ _ _ _ _ ST) as LAY.
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.
  pose proof (ib_w RT AF Σ L LAY INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  unfold ZA_INIT_BLOCK in Hc. change 618224 with Z_trinitA_w.ZA_INIT_BLOCK in Hc.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (u0 & u1 & u2 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1 & DST1) & Hc1'). clear Hc1.
  apply Hk. exists Σ. split; [| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]].
  eapply ASTA_conseq; [exact Hc1'|]. intros ms <-. exists v0, m1.
  split; [unfold ret_stF; rewrite ETP; exn_16; reflexivity|].
  split.
  { split; [| split; [exact MI1| split; [exact WM1| exact ST1]]].
    apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1).
    apply wclient_cons; [intros x Hx; left; ul|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil]. }
  split; [| exact DST1].
  intros a Ha Ho. exact (MU1 a Ho).
Qed.

Lemma denvA_munch : forall {wsG hsG lbG : Z} (Σ : rts RT) (m m' : mem) L sp lo W,
  denvAG RT Σ m L wsG hsG lbG sp lo -> dlay_okAG haI L wsG hsG lbG -> munch W m m' -> wmono bosegs m m' -> mem_inv bosegs m' -> stk bosegs m' lo sp ->
  wclient W (rt_live RT Σ) (rt_frames RT Σ) lo -> disjoint_from W (shad (dl_S L)) 14 -> (forall x, in_ranges LIB_FP x -> outside W x) ->
  denvAG RT Σ m' L wsG hsG lbG sp lo.
Proof using AF.
  intros wsG hsG lbG Σ m m' L sp lo W [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm] LAY MU WM MI' STK' WC D DL.
  constructor; try assumption.
  - exact (ART_of_munch RT AF Σ m m' W lo HA LOW MU WM WC).
  - exact (zsh_munch bosegs W m m' (dl_S L) 14 ZS MU D).
  - exact (LIB_A_of_munch m m' W LIBm MU DL).
Qed.

Theorem tr_init_proofA : init_block_cpsA -> tr_init_cpsA RT.
Proof using AF.
  intros IB Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG s lo FDO MST -> ETP ST ENV LOR.
  intros T c Hc Hk.
  pose proof ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  assert (LAY : dlay_okAG haI L wsG hsG lbG) by (destruct ST; assumption).
  pose proof (dlayAG_ranges haI L _ _ _ LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (lag_zs _ _ _ _ _ LAY) as SHs. unfold sh_apart in SHs. pose proof (shad_range (dl_S L) ltac:(lia)) as SHR.
  assert (LO16 : lo + 16 <= bv_unsigned sp) by ul.

  pose proof (ti_w RT AF Σ L LAY INs s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                ST MI (af_client_consts RT AF Σ m HA) HA LOW LV STK LO16 TOP) as W.
  unfold ZA_TR_INIT in Hc. change 617804 with Z_trinitA_w.ZA_TR_INIT in Hc.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (b1 & b2 & b4 & b5 & m1 & -> & MU1 & WM1 & MI1 & ST1 & DST1) & Hc1'). clear Hc1.
  assert (ENV1 : denvAG RT Σ m1 L wsG hsG lbG (bv_unsigned sp) lo).
  { apply (denvA_munch Σ m m1 L (bv_unsigned sp) lo _ ENV LAY MU1 WM1 MI1 ST1).
    - apply wclient_cons; [intros x Hx; left; ul|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INs Hx)| apply wclient_nil].
    - cbn [disjoint_from]. unfold K_HIGH_SHADOW_hi in SHR. split; [left; ul| split; [lia| exact I]].
    - intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *. lia. }

  eapply (cps_realizes bosegs _ _ T c1).
  { apply (IB Σ PMc ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) b1 b2 (wz SHB) b4 b5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 L
             wsG hsG lbG (set_bi_valid (set_bi_buf s 0) 0) lo FDO MST eq_refl ETP DST1 ENV1 LOR). }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ' & Hc2 & SAME). apply Hk. exists Σ'. split; [| exact SAME].
  eapply ASTA_conseq; [exact Hc2|]. intros ms (v & m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & DST2). exists v, m2.
  split; [exact RS2|]. split; [split; [exact ART2| split; [exact MI2| split; [exact (wmono_trans bosegs m m1 m2 WM1 WM2)| exact ST2]]]|].
  split; [| exact DST2].
  intros a Ha Ho. rewrite (PRES2 a Ha Ho). exact (MU1 a Ho).
Qed.
End TI.
