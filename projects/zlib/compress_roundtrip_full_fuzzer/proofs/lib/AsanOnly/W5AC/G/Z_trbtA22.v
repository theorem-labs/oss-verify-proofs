(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ASan 1.4 (       ,           ,           s3: the build_tree bD_cells family): bD_cells takes 1.4's dsD tail
   (P/Z_drep.dsD_cells: bi_valid, then bi_used h3 + a zero pad, high_water at 5952, slid h4 + a zero pad; the state is
   5968 bytes), so its junk lists are five (h0 .. h4), as         cured ZA_tremit's eD_cells; every binder, exists and
   match over them takes the two new ones. *)
(* W5AR geo mover (mmap-port           ): W5A/A/Z_trbtA22.v md5                                  *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* w5a-carry (            ): A/Z_trbtA22.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta d1c69b32a078905726f6aa8a4d583e94 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.P.Z_tr_bt19p.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreeModel ubsan_halts.Z.BuildTreeModel
  ubsan_halts.Z.RefBuildTree1 ubsan_halts.Z.GenBitlenModel ubsan_halts.Z.GenCodesModel ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_clx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_trkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_trrod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.ZA_tremit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trcbA4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA9.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA10.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA_mid.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA13.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_trbtA_pbk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA19.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA20.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trbtA21.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation symaddr x := ltac:(symaddr_of constr:((x)%Z)) (only parsing).
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma blc_zero : forall BC, arr_len BC = 16 -> u16s (av16 (arr_fill BC 0 16 0) 16) = repeat (Z_to_bv 8 0) 32.
Proof.
  intros BC LBC. unfold av16. rewrite Z_tr_bt17.zseq_16. cbn [map]. rewrite !arr_get_fill. unfold arr_inb. rewrite !LBC. cbn. reflexivity.
Qed.

Notation WBT L T N dsc lo usp := [(lo%Z, usp%Z); (T%Z, (T + 4 * N)%Z); ((dsc + 8)%Z, (dsc + 12)%Z); (dl_As L + 2976, dl_As L + 5968)] (only parsing).

Lemma stk_join : forall (m : mem) lo mid hi, stk asegs m lo mid -> stk asegs m mid hi -> lo <= mid -> stk asegs m lo hi.
Proof.
  intros m lo mid hi (A0 & A1 & A) (B0 & B1 & B) LM. split; [exact A0|]. split; [exact B1|]. intros a Ha.
  destruct (Z_lt_le_dec a mid); [apply A; lia| apply B; lia].
Qed.

Lemma fs_size_pos : forall k, 0 < fs_size k.
Proof. intros k. unfold fs_size. rewrite Z.shiftl_mul_pow2 by lia. apply Z.mul_pos_pos; [lia| apply Z.pow_pos_nonneg; lia]. Qed.

Section BT.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM1 : stack_malloc_contractV RT 1.
Hypothesis MSET : memset_icontractV RT e_asan_memset.

Local Ltac ul := repeat match goal with H : _ \/ _ |- _ => clear H end;
  unfold ZA_BT_STACK in *; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition bt_body_post (L : dlay) (s : deflate_state) (t : tree_id) (T N dsc : Z) (m' : mem) : Prop :=
  exists (FC' DL' HP' DP' BC' : arr) (HL' HM' OL' SL' mc' : Z) (hh' g0' g1' g2' g3' g4' : list byte),
    u8arr asegs m' T (u16s (avct FC' DL' N)) /\ u32arr asegs m' (dl_As L + 3008) (av32 HP' 573) /\ u8arr asegs m' (dl_As L + 5308) (av8 DP' 573)
    /\ rw_cells asegs m' (dl_As L + 5300) [C4 (wz HL'); C4 (wz HM')] /\ rw_cells asegs m' (dl_As L + 5881) (bD_cells L s OL' SL' g0' g1' g2' g3' g4')
    /\ rw_cells asegs m' dsc [C8 (wz T); C4 (wz mc'); CB 4 hh'; C8 (wz (SDA_A t))] /\ u8arr asegs m' (dl_As L + 2976) (u16s (av16 BC' 16))
    /\ build_tree s t = bt_upd s t FC' DL' HP' HL' HM' DP' BC' OL' SL' mc'
    /\ arr_len FC' = N /\ arr_len DL' = N /\ arr_len HP' = 573 /\ arr_len DP' = 573 /\ arr_len BC' = 16.

Theorem bt_bodyA : forall {wsG hsG lbG : Z} (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (s : deflate_state) (t : tree_id) (lo : Z) (hh g0 g1 g2 g3 g4 : list byte),
  let T := dl_As L + toff t in let N := tsize t in let dsc := dl_As L + bt_desc t in
  vmgrow_stable PMc -> mat_stable PMc -> tp = wz TP_A -> a0 = wz (dl_As L) -> a1 = wz dsc ->
  u8arr asegs m T (u16s (avct (tree_fc s t) (tree_dl s t) N)) -> u32arr asegs m (dl_As L + 3008) (av32 (ds_heap s) 573) ->
  u8arr asegs m (dl_As L + 5308) (av8 (ds_depth s) 573) -> rw_cells asegs m (dl_As L + 5300) [C4 (wz (ds_heap_len s)); C4 (wz (ds_heap_max s))] ->
  rw_cells asegs m (dl_As L + 5881) (bD_cells L s (ds_opt_len s) (ds_static_len s) g0 g1 g2 g3 g4) ->
  rw_cells asegs m dsc [C8 (wz T); C4 (wz (max_code s t)); CB 4 hh; C8 (wz (SDA_A t))] ->
  u8arr asegs m (dl_As L + 2976) (u16s (av16 (ds_bl_count s) 16)) ->
  arr_len (tree_fc s t) = N -> arr_len (tree_dl s t) = N -> arr_len (ds_heap s) = 573 -> arr_len (ds_depth s) = 573 -> arr_len (ds_bl_count s) = 16 ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> dlay_okAG haG L wsG hsG lbG -> lo + ZA_BT_STACK <= bv_unsigned sp
    -> ZA_BT_COST <= rt_credit RT Σ -> bt_safe s t ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_BUILD_TREE m)))
    (fun c => exists Σ' : rts RT,
       ASTA RT Σ' PMc (fun ms => exists (v : word) (m' : mem), ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms
           /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
           /\ (forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) -> outside (WBT L T N dsc lo (bv_unsigned sp)) (bv_unsigned a) -> m' a = m a)
           /\ LIB_A m' /\ bt_body_post L s t T N dsc m') c
       /\ za_same RT Σ Σ' ZA_BT_COST).
Proof using AF SM1 MSET.
  intros until g4. intros T N dsc FDO MST ETP EA0 EA1 ARR HPA DPA GC GD Gdsc BLC LFC LDL LHP LDP LBC ENV LAY LOR CRED SAFE.
  intros TT c Hc Hk.
  destruct ENV as [HA MI STK LOW TOP AL SP0 LV FRM ZS FRS LIBm].
  set (usp := bv_unsigned sp) in *.
  pose proof (dlayAG_ranges haG L _ _ _ LAY) as (Rs & Rw & Rp & Rhh & Rbb & RS).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (toff_tsize t) as Rtt. pose proof (bt_desc_facts t) as (Rdsc & Rd8). pose proof (RefBuildTree1.elems_range t) as RE. pose proof (RefBuildTree1.tsize_elems t) as EN2.
  pose proof (SDA_A_range t) as RSDA. pose proof (sd_ml_range t) as RML.
  assert (EUS : wz usp = sp) by (subst usp; apply Z_to_bv_bv_unsigned).
  pose proof (bv_unsigned_in_range 64 sp) as USPR. unfold bv_modulus in USPR. change (2 ^ Z.of_N 64) with (2^64) in USPR. fold usp in USPR.
  assert (CC : client_consts m) by (exact (af_client_consts RT AF Σ m HA)).

  assert (PRO : exists (spa : Z),
    (spa = usp - 288 \/ spa = usp - 304) /\ spa mod 32 = 0 /\
    evt asegs (fun ms => exists (m1 : mem) (a1' a2' : word) (jj : list byte),
        ms = entry_st (wz BT_RETSM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz 96) a1' a2' a3 a4 a5 a6 a7 a1 a0 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6 F fc (e_stack_malloc 1) m1
        /\ munch [(usp - 304, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo spa
        /\ rw_cells asegs m1 spa [CB 184 jj] /\ (spa + 184 = usp - 104 \/ exists jg, rw_cells asegs m1 (spa + 184) [CB 16 jg] /\ spa + 200 = usp - 104)
        /\ rw_cells asegs m1 (usp + -104) (btA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_BUILD_TREE m)).
  { assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - AL; Z.div_mod_to_equations; lia).
    destruct A32 as [A0|A16].
    - exists (usp - 288). split; [left; reflexivity|]. split; [clear - A0; Z.div_mod_to_equations; lia|].
      eapply evt_mono; [eapply (bt_proA0 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m STK); [ul| ul| ul| exact A0| exact CC| exact MI]|].
      intros ms (m1 & a1' & a2' & jj & -> & MU & WM & MI1 & ST1 & FRc & FRb). exists m1, a1', a2', jj.
      replace (usp + -288) with (usp - 288) in * by lia.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FRc|].
      split; [left; lia| exact FRb].
    - exists (usp - 304). split; [right; reflexivity|]. split; [clear - A16; Z.div_mod_to_equations; lia|].
      eapply evt_mono; [eapply (bt_proA16 usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m STK); [ul| ul| ul| exact A16| exact CC| exact MI]|].
      intros ms (m1 & a1' & a2' & jj & jg & -> & MU & WM & MI1 & ST1 & FRc & FRg & FRb). exists m1, a1', a2', jj.
      replace (usp + -304) with (usp - 304) in * by lia. replace (usp + -120) with (usp - 304 + 184) in FRg by lia.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FRc|].
      split; [right; exists jg; split; [exact FRg| lia]| exact FRb]. }
  destruct PRO as (spa & SPAE0 & SPA32 & W).
  assert (SPAE : usp - 304 <= spa <= usp - 288) by (clear - SPAE0; lia). clear SPAE0.

  rewrite <- EUS in Hc. to_cps RT AF W c Hc Σ MST. intros c1 Hc1.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m1 & a1' & a2' & jj & -> & MU1 & WM1 & MI1 & ST1 & P184 & GAP & SAV) & Hc1'). clear Hc1.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 _ lo HA LOW MU1 WM1). apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
  assert (EUA : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).

  eapply (cps_realizes asegs _ _ TT c1).
  { apply (SM1 Σ PMc (wz BT_RETSM) (wz spa) gp tp t0 t1 t2 (wz usp) (wz spa) (wz 96) a1' a2' a3 a4 a5 a6 a7 a1 a0 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6 F fc m1 lo FDO MST);
      [right; right; reflexivity| rewrite ETP; reflexivity| unfold ZA_FRAMES, FRAMES_MAX in *; lia| unfold ZA_BT_COST in CRED; lia| exact ART1| exact MI1|].
    unfold call_ok. rewrite EUA. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPA32. Z.div_mod_to_equations. lia. }
  { exact Hc1'. }
  clear Hc1'. intros c2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0' & F64 & FTOP & TR1).
  destruct (ASTA_unpack RT Σ1 _ _ c2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PRES2 & WRF & WRS) & Hc2'). clear Hc2.
  rewrite EUA in ST2, PRES2.
  destruct RS2 as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F2 & ->).
  change (fs_size 1) with 128 in WRF, WRS, FTOP. replace (128 - 8) with 120 in WRF by lia. change (128 / 8) with 16 in WRS.

  assert (FIN : In (Fr, 1%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  destruct (af_frames_align RT AF Σ1 m2 Fr 1%nat ART2 FIN) as [_ FSEG].
  destruct (af_frames_range RT AF Σ1 m2 Fr 1%nat ART2 FIN) as (_ & FLO & _ & FLIVE). change (fs_size 1) with 128 in FLO, FLIVE.
  destruct (af_fshadow_apart RT AF Σ1 m2 Fr 1%nat ART2 FIN) as [FSL FSF]. change (fs_size 1) with 128 in FSL, FSF.
  pose proof (af_frames_hi RT AF Σ1 m2 Fr 1%nat ART2 FIN) as FHI. change (fs_size 1) with 128 in FHI.
  rewrite LV1 in FSL, FLIVE. rewrite SP1 in FLO.
  assert (ESH : Z.shiftr Fr 3 + SHB = shad Fr) by (unfold shad; rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (ESH16 : shad (Fr + 128) = shad Fr + 16) by (rewrite (shad_add Fr 128) by (clear - F64; Z.div_mod_to_equations; lia); reflexivity).
  rewrite ESH16 in FSL, FSF.
  assert (SEPfA : Fr + 128 <= dl_As L \/ dl_As L + 5968 <= Fr) by (exact (FLIVE _ _ INs)).
  assert (SEPsA : dl_As L + 5968 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= dl_As L) by (rewrite ESH; pose proof (FSL _ _ INs); lia).
  assert (SEPfs : Fr + 128 <= Z.shiftr Fr 3 + SHB \/ Z.shiftr Fr 3 + SHB + 16 <= Fr) by (rewrite ESH; pose proof (FSF _ _ FIN) as X; change (fs_size 1) with 128 in X; lia).
  assert (SEPf9 : Fr + 128 <= spa) by ul.
  assert (SEPs9 : Z.shiftr Fr 3 + SHB + 16 <= spa) by (rewrite ESH; unfold shad, SHB; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, ZA_BT_STACK, RT_STACK in *; clear - FHI FLO LOW LOR SPW SPAE; Z.div_mod_to_equations; lia).
  assert (SH0 : (symaddr (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x1a80)%Z) <= Z.shiftr Fr 3 + SHB) by (rewrite ESH; unfold shad, SHB; Z.div_mod_to_equations; lia).
  assert (FH : Fr + 128 < 2^47) by ul. assert (F0 : 0x5fc000 <= Fr) by (unfold SEGTOP_A in FSEG; exact FSEG).
  assert (SP9 : dl_As L + 5968 <= spa) by ul. assert (SPH : spa + 184 <= 2^47) by ul. assert (SP8 : spa mod 8 = 0) by (clear - SPA32; Z.div_mod_to_equations; lia).

  pose proof (avct_zlength (tree_fc s t) (tree_dl s t) N ltac:(lia)) as LCT. pose proof (av32_zlength (ds_heap s) 573 ltac:(lia)) as L32.
  pose proof (av8_zlength (ds_depth s) 573 ltac:(lia)) as L8. pose proof (av16_zlength (ds_bl_count s) 16 ltac:(lia)) as L16.
  unfold bD_cells in GD.
  lazymatch type of MU1 with munch ?W1 _ _ =>
    apply (u8arr_transport asegs W1 m m1) in ARR; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (u32arr_transport asegs W1 m m1) in HPA; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (u8arr_transport asegs W1 m m1) in DPA; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (u8arr_transport asegs W1 m m1) in BLC; [| exact MU1| exact WM1| cbn [disjoint_from]; ul];
    apply (rw_cells_transport asegs W1 m m1) in GC; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; ul];
    apply (rw_cells_transport asegs W1 m m1) in GD; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; ul];
    apply (rw_cells_transport asegs W1 m m1) in Gdsc; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; ul] end.
  assert (LIB1 : LIB_A m1).
  { apply (LIB_A_of_munch m m1 _ LIBm MU1). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *. split; [ul| exact I]. }
  assert (AG2 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa x) -> 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m1 m2).
  { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) spa x) m1 m2); [intros a Ha; exact (PRES2 a Ha)| exact Hl| exact Hh| exact H]. }
  Local Ltac agl2 AG2 INs := apply AG2; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia| lia| lia].
  apply (u8arr_agree asegs m1 m2) in ARR; [| rewrite (avct_zlength (tree_fc s t) (tree_dl s t) N) by lia; agl2 AG2 INs].
  apply (u32arr_agree asegs m1 m2) in HPA; [| rewrite av32_length; agl2 AG2 INs].
  apply (u8arr_agree asegs m1 m2) in DPA; [| rewrite (av8_zlength (ds_depth s) 573) by lia; agl2 AG2 INs].
  apply (u8arr_agree asegs m1 m2) in BLC; [| rewrite (av16_zlength (ds_bl_count s) 16) by lia; agl2 AG2 INs].
  apply (rw_cells_agree_nw asegs m1 m2) in GC; [| intros a Ha; apply PRES2; right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia].
  apply (rw_cells_agree_nw asegs m1 m2) in GD; [| intros a Ha; apply PRES2; right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia].
  apply (rw_cells_agree_nw asegs m1 m2) in Gdsc; [| intros a Ha; apply PRES2; right; right; left; apply (in_live_of _ _ _ _ INs); cbn [cells_size csize Nat.add] in Ha; lia].
  apply (rw_cells_agree_nw asegs m1 m2) in P184; [| intros a Ha; apply PRES2; left; cbn [cells_size csize Nat.add] in Ha; ul].
  apply (rw_cells_agree_nw asegs m1 m2) in SAV; [| intros a Ha; apply PRES2; left; unfold btA_saved in Ha; cbn [cells_size csize Nat.add] in Ha; ul].
  assert (GAP2 : spa + 184 = usp - 104 \/ (exists jg, rw_cells asegs m2 (spa + 184) [CB 16 jg] /\ spa + 200 = usp - 104)).
  { destruct GAP as [E|(jg & FRg & E)]; [left; exact E| right; exists jg; split; [| exact E]].
    apply (rw_cells_agree_nw asegs m1 m2) in FRg; [exact FRg| intros a Ha; apply PRES2; left; cbn [cells_size csize Nat.add] in Ha; ul]. }
  clear GAP.
  assert (LIB2 : LIB_A m2).
  { apply (LIB_A_loc m1 m2 LIB1). intros a Ha. apply PRES2. right; left. exact (proj1 (LIB_img _ Ha)). }
  clear LIB1 AG2.

  destruct (wr_at_rw_CB m2 Fr 120 WRF ltac:(lia)) as [jF FRF]. change (Z.to_nat 120) with 120%nat in FRF.
  apply (rw_cells_split_CB asegs _ _ [] 120 _ [] [24; 8; 32; 56]%nat) in FRF; [| reflexivity]. cbn [mk_CB_cells app] in FRF.
  lazymatch type of FRF with rw_cells _ _ _ [CB _ ?b0; CB _ ?b1; CB _ ?b2; CB _ ?b3] =>
    pose proof (proj1 (rw_cells_app m2 Fr [CB 24 b0] _) FRF) as [HDR FRF1];
    pose proof (proj1 (rw_cells_app m2 _ [CB 8 b1] _) FRF1) as [F24 FRF2];
    pose proof (proj1 (rw_cells_app m2 _ [CB 32 b2] _) FRF2) as [NCJ F64c]; clear FRF FRF1 FRF2 end.
  cbn [cells_size csize Nat.add] in F24, NCJ, F64c.
  replace (Fr + Z.of_nat 24) with (Fr + 24) in F24 by lia. replace (Fr + Z.of_nat 24 + Z.of_nat 8) with (Fr + 32) in NCJ by lia.
  replace (Fr + Z.of_nat 24 + Z.of_nat 8 + Z.of_nat 32) with (Fr + 64) in F64c by lia.
  destruct (wr_at_rw_CB m2 (shad Fr) 16 WRS ltac:(lia)) as [jS SHF]. change (Z.to_nat 16) with 16%nat in SHF.
  apply (rw_cells_split_CB asegs _ _ [] 16 _ [] [12; 4]%nat) in SHF; [| reflexivity]. cbn [mk_CB_cells app] in SHF. rewrite <- ESH in SHF.
  rewrite <- EUA in P184.

  assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
  assert (INs1 : In (dl_As L, 5968) (rt_live RT Σ1)) by (rewrite LV1; exact INs).
  assert (AM0 : forall m', munch (WFA L T N dsc (wz spa) Fr) m2 m' -> wmono asegs m2 m' -> ART RT Σ1 m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ1 m2 m' _ lo ART2 LOW1 MU WM). rewrite EUA.
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]|].
    apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 1%nat; split; [exact FIN| rewrite ESH16, <- ESH; lia]|].
    apply wclient_cons; [intros x Hx; left; ul|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia| apply wclient_nil]. }

  replace (ret_pc (wz BT_RETSM)) with (wz BT_RETSM) in Hc2' by (symmetry; apply ret_pc_even; [unfold BT_RETSM; lia| reflexivity]).
  lazymatch type of SHF with rw_cells _ _ _ [CB 12 ?js; CB 4 ?js4] =>
  lazymatch type of HDR with rw_cells _ _ _ [CB 24 ?jh] =>
    pose proof (bt_restA (ALLOC := ALLOC) RT AF Σ1 L LAY INs1 s t T N dsc Fr hh g0 g1 g2 g3 g4 jh js js4 jj u0 u1 u2 (wz
      usp) (wz spa) v1 v2 v3 v4 v5 v6 v7 s4 s5 s6 s7 s8 s9 s11 u3 u4 u5 u6 gp tp F2 fc m2
                  ARR HPA DPA GC ltac:(unfold bD_cells; exact GD) Gdsc (sdesc_lib t m2 LIB2) HDR SHF P184 MI2 AM0 SAFE eq_refl eq_refl eq_refl LFC LDL LHP LDP
                  ltac:(unfold SEGTOP_A in Ks; exact Ks) F0 F64 FH SEPfs SEPsA SEPfA SH0 ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SEPf9) ltac:(rewrite EUA; exact SEPs9)
                  ltac:(rewrite EUA; exact SPH) ltac:(rewrite EUA; exact SP8)) as W2 end end.
  rewrite <- EA1, <- EA0 in W2.
  to_cps RT AF W2 c2 Hc2' Σ1 MST. intros c3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 Hc3) as (ms3 & POST3 & Hc3'). clear Hc3. unfold btA_mid_post in POST3.
  destruct POST3 as (y1 & y5 & y10 & y14 & y16 & y17 & y19 & y21 & y22 & y23 & y25 & y31 & w16 & w24 & w32 & FC4 & DL4 & HP4 & DP4 & HM & mc & OL & SL & node & k0 & k1 & k2 & k3 & k4 & js4' & j160 & m3
                    & -> & MU3 & WM3 & MI3 & SL3 & HDR3 & SHF3 & ARR3 & HPA3 & DPA3 & GC3 & GD3 & Gdsc3 & LFC4 & LDL4 & LHP4 & LDP4 & RHM & Rh1 & Rmc & RHP7 & RDL4 & RFC4 & RDP4 & ROL & RSL
                    & OK1 & OK23 & LEN15 & EBT).

  assert (WRSTK : wr_at asegs m2 spa (usp - spa)).
  { rewrite EUA in P184. pose proof (rw_cells_wr_at asegs m2 _ _ 184 P184 ltac:(cbn; lia)) as W1.
    pose proof (rw_cells_wr_at asegs m2 _ _ 104 SAV ltac:(cbn; lia)) as W3.
    destruct GAP2 as [E|(jg & FRg & E)].
    - replace (usp - spa) with (184 + 104) by lia. apply (proj2 (Zh_kit.wr_at_app m2 spa 184 104 ltac:(lia) ltac:(lia))). split; [exact W1|]. replace (spa + 184) with (usp + -104) by lia. exact W3.
    - pose proof (rw_cells_wr_at asegs m2 _ _ 16 FRg ltac:(cbn; lia)) as W2.
      replace (usp - spa) with (184 + (16 + 104)) by lia. apply (proj2 (Zh_kit.wr_at_app m2 spa 184 (16 + 104) ltac:(lia) ltac:(lia))). split; [exact W1|].
      apply (proj2 (Zh_kit.wr_at_app m2 (spa + 184) 16 104 ltac:(lia) ltac:(lia))). split; [exact W2|]. replace (spa + 184 + 16) with (usp + -104) by lia. exact W3. }
  clear GAP2.
  assert (SHLO : shad Fr + 16 <= lo) by (unfold shad, SHB; unfold SEGTOP_A, STACK_WIN, USTACK_TOP, ZA_BT_STACK, RT_STACK in *; clear - FHI FLO LOW LOR SPW SPAE; Z.div_mod_to_equations; lia).

  assert (NOTF : forall a, aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> ~ (Fr <= a < Fr + 128) /\ ~ (shad Fr <= a < shad Fr + 16)).
  { intros a [Hs|[Hcs|[(p & n & Hin & Ha)|[(f' & k' & Hin & Ha)|(f' & k' & Hin & Ha)]]]].
    - split; ul.
    - pose proof (client_static_range a Hcs). unfold shad, SHB, SEGTOP_A in *. split; [lia| Z.div_mod_to_equations; lia].
    - pose proof (FLIVE p n Hin) as X1. pose proof (FSL p n Hin) as X2. clear - Ha X1 X2. lia.
    - assert (Hin1 : In (f', k') (rt_frames RT Σ1)) by (rewrite FRS1; right; exact Hin).
      pose proof (af_frames_disj RT AF Σ1 m2 Fr 1%nat f' k' [] (rt_frames RT Σ) ART2 ltac:(rewrite FRS1; reflexivity) Hin) as D1. change (fs_size 1) with 128 in D1.
      pose proof (FSF f' k' Hin1) as D2. pose proof (fs_size_pos k') as X3. clear - Ha D1 D2 X3. lia.
    - assert (Hin1 : In (f', k') (rt_frames RT Σ1)) by (rewrite FRS1; right; exact Hin).
      pose proof (af_frames_disj RT AF Σ1 m2 Fr 1%nat f' k' [] (rt_frames RT Σ) ART2 ltac:(rewrite FRS1; reflexivity) Hin) as D1. change (fs_size 1) with 128 in D1.
      destruct (af_fshadow_apart RT AF Σ1 m2 f' k' ART2 Hin1) as [_ D2]. pose proof (D2 Fr 1%nat FIN) as D3. change (fs_size 1) with 128 in D3.
      pose proof (fs_size_pos k') as X3. clear - Ha D1 D3 X3 F64. unfold shad, SHB in *. split; [lia|]. Z.div_mod_to_equations. lia. }

  pose proof (AM0 m3 MU3 WM3) as ART3. rewrite EUA in MU3.
  lazymatch type of MU3 with munch ?W3 _ _ =>
    apply (u8arr_transport asegs W3 m2 m3) in BLC; [| exact MU3| exact WM3| cbn [disjoint_from]; clear - L16 SEPfA SEPsA SP9 Rtt Rdsc Rs; lia];
    apply (rw_cells_transport asegs W3 m2 m3) in SAV; [| exact MU3| exact WM3| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPf9 SEPs9 SP9 SPAE Rtt Rdsc Rs; lia];
    apply (rw_cells_transport asegs W3 m2 m3) in NCJ; [| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfs SEPf9 SEPfA Rtt Rdsc Rs; lia];
    apply (wr_at_transport asegs m2 m3) in WRSTK; [| exact WM3];
    apply (stk_transport_disjoint asegs W3 m2 m3 lo spa) in ST2; [| exact MU3| exact WM3| cbn [disjoint_from]; clear - FLO LOW SHLO ESH Bs LOR Rtt Rdsc Rs SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia] end.
  clear F24 F64c.
  assert (LIB3 : LIB_A m3).
  { apply (LIB_A_of_munch m2 m3 _ LIB2 MU3). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold shad, SHB, SEGTOP_A in *.
    clear - H F0 ESH SEPf9 Ks Rtt Rdsc Rs SPAE LOR LOW SPW. unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *. Z.div_mod_to_equations. lia. }

  assert (AMp1 : forall m', munch [(dl_As L + 3008, dl_As L + 5308); (bv_unsigned (wz spa) + 16, bv_unsigned (wz spa) + 184)] m3 m' -> wmono asegs m3 m' -> ART RT Σ1 m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ1 m3 m' _ lo ART3 LOW1 MU WM). rewrite EUA.
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; left; ul| apply wclient_nil]. }
  pose proof (gbA_pre1 (ALLOC := ALLOC) RT AF Σ1 L LAY INs1 t T N HM dsc mc Fr node HP4 DP4 hh w16 w24 w32 j160 y1 y5
    (wz usp) (wz spa) y10 y14 y16 y17 y19 y21 y22 y23 y25 y31 gp tp F2 fc m3
                HPA3 DPA3 GC3 Gdsc3 (sdesc_lib t m3 LIB3) SL3 MI3 AMp1 LHP4 LDP4 RHM Rh1 ltac:(lia) ltac:(lia) eq_refl ltac:(lia) ltac:(lia)
                ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SPH) F0 ltac:(rewrite EUA; exact SEPf9) ltac:(clear - Ks RSDA; unfold SEGTOP_A in Ks; lia)) as W3.
  unfold al4R in W3. to_cps RT AF W3 c3 Hc3' Σ1 MST. intros c4 Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ c4 Hc4) as (ms4 & (z5 & z6 & z7 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & -> & MU4 & WM4 & MI4 & HPA4 & GC4 & SL4) & Hc4'). clear Hc4.
  rewrite EUA in MU4, SL4. pose proof (AMp1 m4 ltac:(rewrite EUA; exact MU4) WM4) as ART4.
  lazymatch type of MU4 with munch ?W4 _ _ =>
    apply (u8arr_transport asegs W4 m3 m4) in ARR3; [| exact MU4| exact WM4| cbn [disjoint_from]; rewrite (avct_zlength FC4 DL4 N) by lia; clear - SP9 Rtt Rs; lia];
    apply (u8arr_transport asegs W4 m3 m4) in DPA3; [| exact MU4| exact WM4| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - SP9 Rs; lia];
    apply (u8arr_transport asegs W4 m3 m4) in BLC; [| exact MU4| exact WM4| cbn [disjoint_from]; clear - L16 SP9 Rs; lia];
    apply (rw_cells_transport asegs W4 m3 m4) in GD3; [| exact MU4| exact WM4| cbn [bD_cells disjoint_from cells_size csize Nat.add]; clear - SP9 Rs; lia];
    apply (rw_cells_transport asegs W4 m3 m4) in Gdsc3; [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 Rdsc Rs; lia];
    apply (rw_cells_transport asegs W4 m3 m4) in HDR3; [| exact MU4| exact WM4| unfold btF_hdr; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPf9 Rs; lia];
    apply (rw_cells_transport asegs W4 m3 m4) in SHF3; [| exact MU4| exact WM4| unfold btF_sh0; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPsA SEPs9 Rs; lia];
    apply (rw_cells_transport asegs W4 m3 m4) in NCJ; [| exact MU4| exact WM4| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPf9 Rs; lia];
    apply (rw_cells_transport asegs W4 m3 m4) in SAV; [| exact MU4| exact WM4| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 SPAE Rs; lia];
    apply (wr_at_transport asegs m3 m4) in WRSTK; [| exact WM4];
    apply (stk_transport_disjoint asegs W4 m3 m4 lo spa) in ST2; [| exact MU4| exact WM4| cbn [disjoint_from]; clear - Bs LOW LOR SPAE Rs; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia] end.
  assert (LIB4 : LIB_A m4).
  { apply (LIB_A_of_munch m3 m4 _ LIB3 MU4). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold SEGTOP_A in *.
    clear - H Ks SP9 Rs SPAE LOR LOW SPW. unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *. lia. }
  clear AMp1 MI3 ART3.
  clear HDR SHF.

  eapply (cps_realizes asegs _ _ TT c4).
  { apply (MSET Σ1 PMc (wz GB_MSRET) (wz spa) gp tp z5 z6 z7 (wz usp) (wz spa) (wz (dl_As L + 2976)) (wz 0) (wz 32) (wz (dsc + 8)) (wz (XP_A t)) z15 z16 z17
             (wz T) (wz (sd_extra_base t)) (wz (dl_As L + 5912)) (wz (STP_A t)) (wz (sd_max_length t)) (wz T) (wz (dl_As L + 5304)) (wz mc) (wz SHB) (wz (dl_As L + 3008)) z28 z29 z30 z31
             F2 fc m4 (dl_As L + 2976) 32 z8 lo FDO MST eq_refl eq_refl eq_refl); [ul| ul| | exact ART4| exact MI4|].
    - split; [intros _; split| split].
      + apply (acc_sub asegs m4 (dl_As L) 5968); [exact (proj2 (af_acc_live RT AF Σ1 m4 _ _ ART4 INs1))| lia| lia].
      + left. exists (dl_As L), 5968. split; [exact INs1| lia].
      + intros i Hi. right; right; left. apply (in_live_of _ _ _ _ INs1). lia.
      + unfold u8arr in BLC. pose proof (proj2 BLC) as WRB. rewrite (av16_zlength (ds_bl_count s) 16) in WRB by lia. exact WRB.
    - unfold call_ok. rewrite EUA. split; [exact ST2|]. split; [exact LOW1|]. split; [ul|]. split; [ul|]. clear - SPA32. Z.div_mod_to_equations. lia. }
  { exact Hc4'. }
  clear Hc4'. intros c5 Hc5. unfold icpt_post in Hc5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 Hc5) as (ms5 & (m5 & RS5 & (ART5 & MI5 & WM5 & ST5) & PRES5 & ZB5) & Hc5'). clear Hc5.
  rewrite EUA in ST5, PRES5.
  destruct RS5 as (q0 & q1 & q2 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & q3 & q4 & q5 & q6 & F5 & ->).
  replace (ret_pc (wz GB_MSRET)) with (wz GB_MSRET) in Hc5' by (symmetry; apply ret_pc_even; [unfold GB_MSRET; lia| reflexivity]).

  assert (AG5 : forall lo' hi', (forall x, lo' <= x < hi' -> aclient (rt_live RT Σ1) (rt_frames RT Σ1) spa x /\ ~ (dl_As L + 2976 <= x < dl_As L + 2976 + 32)) ->
                 0 <= lo' -> hi' <= 2^64 -> agree_iv lo' hi' m4 m5).
  { intros lo' hi' H Hl Hh. apply (agree_iv_of_pw (fun x => aclient (rt_live RT Σ1) (rt_frames RT Σ1) spa x /\ ~ (dl_As L + 2976 <= x < dl_As L + 2976 + 32)) m4 m5);
      [intros a [H1 H2]; exact (PRES5 a H1 H2)| exact Hl| exact Hh| exact H]. }
  Local Ltac ag5_live AG5 INs1 := apply AG5; [intros x Hx; split; [right; right; left; apply (in_live_of _ _ _ _ INs1); lia| lia]| lia| lia].
  Local Ltac pr5_live PRES5 INs1 := intros a Ha; apply PRES5; [right; right; left; apply (in_live_of _ _ _ _ INs1); lia| lia].
  apply (u8arr_agree asegs m4 m5) in ARR3; [| rewrite (avct_zlength FC4 DL4 N) by lia; ag5_live AG5 INs1].
  apply (u8arr_agree asegs m4 m5) in DPA3; [| rewrite (av8_zlength DP4 573) by lia; ag5_live AG5 INs1].
  apply (u32arr_agree asegs m4 m5) in HPA4; [| rewrite av32_length; ag5_live AG5 INs1].
  apply (rw_cells_agree_nw asegs m4 m5) in GC4; [| cbn [cells_size csize Nat.add]; pr5_live PRES5 INs1].
  apply (rw_cells_agree_nw asegs m4 m5) in GD3; [| unfold bD_cells; cbn [cells_size csize Nat.add]; pr5_live PRES5 INs1].
  apply (rw_cells_agree_nw asegs m4 m5) in Gdsc3; [| cbn [cells_size csize Nat.add]; pr5_live PRES5 INs1].
  apply (rw_cells_agree_nw asegs m4 m5) in SL4; [| unfold btB_slots; cbn [cells_size csize Nat.add]; intros a Ha; apply PRES5; [left; ul| ul]].
  apply (rw_cells_agree_nw asegs m4 m5) in SAV; [| unfold btA_saved; cbn [cells_size csize Nat.add]; intros a Ha; apply PRES5; [left; ul| ul]].
  apply (rw_cells_agree_nw asegs m4 m5) in HDR3; [| unfold btF_hdr; cbn [cells_size csize Nat.add]; intros a Ha; apply PRES5;
        [right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]| clear - Ha SEPfA; lia]].
  apply (rw_cells_agree_nw asegs m4 m5) in NCJ; [| cbn [cells_size csize Nat.add]; intros a Ha; apply PRES5;
        [right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]| clear - Ha SEPfA; lia]].
  apply (rw_cells_agree_nw asegs m4 m5) in SHF3; [| unfold btF_sh0; cbn [cells_size csize Nat.add]; intros a Ha; apply PRES5;
        [right; right; right; right; exists Fr, 1%nat; split; [exact FIN| rewrite ESH16, <- ESH; lia]| clear - Ha SEPsA; lia]].
  apply (wr_at_wmono' m4 m5) in WRSTK; [| exact WM5].
  assert (LIB5 : LIB_A m5).
  { apply (LIB_A_pres_ex _ _ _ _ _ m4 m5 LIB4 PRES5). intros x Hx. pose proof (LIB_FP_range x Hx). unfold SEGTOP_A in *. clear - H Ks. lia. }
  assert (BLC5 : u8arr asegs m5 (dl_As L + 2976) (u16s (av16 (arr_fill (ds_bl_count s) 0 16 0) 16))).
  { rewrite (blc_zero (ds_bl_count s) LBC). split; [exact ZB5|]. rewrite repeat_length. change (Z.of_nat (Z.to_nat 32)) with 32.
    unfold u8arr in BLC. pose proof (proj2 BLC) as WRB. rewrite (av16_zlength (ds_bl_count s) 16) in WRB by lia. exact (wr_at_wmono' m4 m5 _ _ WRB WM5). }
  clear BLC AG5 ART4 MI4.

  assert (AMB : forall m', munch [(T, T + 4 * N); (dl_As L + 2976, dl_As L + 3008); (dl_As L + 5881, dl_As L + 5968);
                                  (Z.shiftr Fr 3 + SHB + 4, Z.shiftr Fr 3 + SHB + 8); (Fr + 32, Fr + 64)] m5 m' -> wmono asegs m5 m' -> ART RT Σ1 m').
  { intros m' MU WM. apply (ART_of_munch RT AF Σ1 m5 m' _ lo ART5 LOW1 MU WM).
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs1); lia|].
    apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 1%nat; split; [exact FIN| rewrite ESH16, <- ESH; lia]|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]| apply wclient_nil]. }
  lazymatch type of NCJ with rw_cells _ _ _ [CB 32 ?jn] =>
    pose proof (bt_partB2A (ALLOC := ALLOC) RT AF Σ1 L LAY INs1 s t T N HM dsc mc Fr OL SL FC4 DL4 HP4 DP4 (ds_bl_count
      s) k0 k1 k2 k3 k4 js4' jn w16 w24 w32 j160 (build_tree s t)
                  (wz GB_MSRET) q0 q1 q2 (wz usp) (wz spa) p1 p2 p3 p4 p5 p6 p7 q3 q4 q5 q6 gp tp F5 fc m5
                  ARR3 HPA4 BLC5 GC4 GD3 ltac:(rewrite EUA; exact SL4) NCJ SHF3 MI5 AMB ltac:(lia) ltac:(lia) eq_refl LFC4 LDL4 LHP4 LBC RHM Rh1 Rmc RHP7 RDL4 RFC4 ROL RSL
                  F0 F64 FH SH0 SEPfs SEPsA SEPfA ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SPH) ltac:(rewrite EUA; exact SEPf9) ltac:(rewrite EUA; exact SEPs9)
                  OK1 OK23 LEN15 EBT) as W5 end.
  to_cps RT AF W5 c5 Hc5' Σ1 MST. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ1 _ _ c6 Hc6) as (ms6 & POST6 & Hc6'). clear Hc6. unfold bt_partB2A_post in POST6.
  destruct POST6 as (r1 & r5 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r19 & r20 & r21 & r22 & r23 & r25 & r28 & r29 & r30 & r31 & FC6 & DL6 & BC6 & OL6 & SL6 & e0 & e1 & e2 & e3 & e4 & jn6 & m6
                    & -> & MU6 & WM6 & MI6 & ARR6 & HPA6 & BLC6 & GC6 & GD6 & SL6' & NCJ6 & SHF6 & ER6 & LFC6 & LDL6 & LBC6).
  rewrite EUA in SL6'.

  lazymatch type of MU6 with munch ?W6 _ _ =>
    apply (rw_cells_transport asegs W6 m5 m6) in HDR3; [| exact MU6| exact WM6| unfold btF_hdr; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPfs Rtt Rs; lia];
    apply (rw_cells_transport asegs W6 m5 m6) in SAV; [| exact MU6| exact WM6| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SP9 SEPf9 SEPs9 SPAE Rtt Rs; lia];
    apply (rw_cells_transport asegs W6 m5 m6) in Gdsc3; [| exact MU6| exact WM6| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rtt Rdsc Rs; lia];
    apply (u8arr_transport asegs W6 m5 m6) in DPA3; [| exact MU6| exact WM6| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - SEPfA SEPsA Rtt Rs; lia];
    apply (wr_at_transport asegs m5 m6) in WRSTK; [| exact WM6];
    apply (stk_transport_disjoint asegs W6 m5 m6 lo spa) in ST5; [| exact MU6| exact WM6| cbn [disjoint_from]; clear - FLO LOW SHLO ESH Bs LOR Rtt Rs SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia] end.
  assert (LIB6 : LIB_A m6).
  { apply (LIB_A_of_munch m5 m6 _ LIB5 MU6). intros x Hx. pose proof (LIB_FP_range x Hx). cbn [outside]. unfold shad, SHB, SEGTOP_A in *.
    clear - H F0 ESH Ks Rtt Rs. Z.div_mod_to_equations. lia. }

  pose proof (btA_rel1 L T Fr dsc mc (XP_A t) js4' (wz (symaddr (RtSymsA.sec_rodata + 0xa269))) (wz (symaddr Symbols.Asan.s_build_tree)) w16 w24 w32 j160 r1 r5 (wz usp) (wz spa) r10 r11 r12 r13 r14 r15 r16 r17 r19 r20 r21 r22 r23 r25 r28 r29 r30 r31 gp tp F5 fc m6
                SHF6 ltac:(unfold btF_hdr in HDR3; exact HDR3) ltac:(rewrite EUA; exact SL6') MI6 F0 F64 FH SH0 SEPfs
                ltac:(rewrite EUA; exact SP9) ltac:(rewrite EUA; exact SPH) ltac:(rewrite EUA; exact SEPf9) ltac:(rewrite EUA; exact SEPs9) Ps) as W6.
  to_cps RT AF W6 c6 Hc6' Σ1 MST. intros c7 Hc7.
  destruct (ASTA_unpack RT Σ1 _ _ c7 Hc7) as (ms7 & (r10' & m7 & -> & MU7 & WM7 & MI7 & SL7) & Hc7'). clear Hc7.
  assert (ART7 : ART RT Σ1 m7).
  { apply (ART_of_munch RT AF Σ1 m6 m7 _ lo (AMB m6 MU6 WM6) LOW1 MU7 WM7).
    apply wclient_cons; [intros x Hx; right; right; right; right; exists Fr, 1%nat; split; [exact FIN| rewrite ESH16, <- ESH; lia]|].
    apply wclient_cons; [intros x Hx; right; right; right; left; exists Fr, 1%nat; split; [exact FIN| change (fs_size 1) with 128; lia]| apply wclient_nil]. }
  lazymatch type of MU7 with munch ?W7 _ _ =>
    apply (rw_cells_transport asegs W7 m6 m7) in SAV; [| exact MU7| exact WM7| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - SEPf9 SEPs9 SPAE; lia];
    apply (wr_at_transport asegs m6 m7) in WRSTK; [| exact WM7];
    apply (stk_transport_disjoint asegs W7 m6 m7 lo spa) in ST5; [| exact MU7| exact WM7| cbn [disjoint_from]; clear - FLO LOW SHLO ESH LOR SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia] end.

  destruct (af_frame_release RT AF Σ1 m7 Fr 1%nat (rt_frames RT Σ) ART7 FRS1) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 1) with 128 in FLP. replace (Fr + 128 - 8) with (Fr + 120) in FLP by lia. rewrite SP1 in FLB.
  pose proof (btA_rel2 L fl (Z_to_bv 8 1) T Fr r1 r5 (wz usp) (wz spa) r10' r12 r13 r14 r15 r16 r17 r19 r20 r21 r22 r23 r25 r28 r29 r30 r31 gp tp F5 fc m7
                FLP FLC MI7 ltac:(ul) F0 FH) as W7.
  to_cps RT AF W7 c7 Hc7' Σ1 MST. intros c8 Hc8.
  destruct (ASTA_unpack RT Σ1 _ _ c8 Hc8) as (ms8 & (m8 & -> & MU8 & WM8 & MI8 & FLC8) & Hc8'). clear Hc8.
  destruct (REL m8 MU8 WM8 FLC8) as (ART8 & FRS8 & LV8 & SP8' & VS8 & CR8 & AL8 & ARTM8).
  lazymatch type of MU8 with munch ?W8 _ _ =>
    apply (rw_cells_transport asegs W8 m7 m8) in SAV; [| exact MU8| exact WM8| unfold btA_saved; cbn [disjoint_from cells_size csize Nat.add]; clear - FLB LOW LOR SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia];
    apply (wr_at_transport asegs m7 m8) in WRSTK; [| exact WM8];
    apply (stk_transport_disjoint asegs W8 m7 m8 lo spa) in ST5; [| exact MU8| exact WM8| cbn [disjoint_from]; clear - FLB LOW LOR SPAE; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia] end.

  pose proof (btA_epi usp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r1 (wz spa) r5 (wz (Z.shiftr Fr 3 + SHB)) (wz (Fr + 32)) (wz spa) (wz fl) (wz Fr) r12 r13 r14 r15 r16 r17
                (wz T) r19 r20 r21 r22 r23 (wz (dl_As L + 2976)) r25 (wz SHB) (wz Fr) r28 r29 r30 r31 gp tp F5 fc m8 SAV MI8 ltac:(ul) ltac:(ul)) as W8.
  to_cps RT AF W8 c8 Hc8' Σ1 MST. intros c9 Hc9.

  apply Hk. exists Σ2. split.
  2:{ unfold za_same. rewrite LV8, LV1, FRS8, SP8', SP1, VS8, VS1, CR8, CR1. unfold ZA_BT_COST. repeat split; first [reflexivity | intros mo H; exact (ARTM8 mo (TR1 mo H)) | lia]. }
  eapply ASTA_conseq; [exact (ASTA_switch RT Σ1 Σ2 _ _ c9 Hc9 AL8 ARTM8)|]. intros ms RSm. exists (wz fl), m8.
  split; [rewrite <- EUS; exact RSm|].
  split.
  { split; [exact ART8|]. split; [exact MI8|]. split.
    - apply (wmono_trans asegs m m2 m8); [exact (wmono_trans asegs m m1 m2 WM1 WM2)|].
      apply (wmono_trans asegs m2 m4 m8); [exact (wmono_trans asegs m2 m3 m4 WM3 WM4)|].
      apply (wmono_trans asegs m4 m6 m8); [exact (wmono_trans asegs m4 m5 m6 WM5 WM6)| exact (wmono_trans asegs m6 m7 m8 WM7 WM8)].
    - apply (stk_join m8 lo spa usp ST5); [| ul]. pose proof (wr_at_stk m8 spa (usp - spa) WRSTK) as STu. replace (spa + (usp - spa)) with usp in STu by lia. exact STu. }
  split.
  { intros a Ha Ho. cbn [outside] in Ho. destruct Ho as (O1 & O2 & O3 & O4 & _).
    destruct (NOTF _ Ha) as [NF1 NF2]. rewrite <- ESH in NF2.
    assert (Ha1 : aclient (rt_live RT Σ1) (rt_frames RT Σ1) spa (bv_unsigned a)).
    { apply (aclient_mono _ _ usp _ _ spa _ Ha); [rewrite LV1; auto| rewrite FRS1; intros e He; right; exact He| ul]. }
    rewrite (MU8 a). 2:{ cbn [outside]. split; [| exact I]. intros Hfl. destruct Ha as [Hs|Hns]; [clear - Hs Hfl FLB LOW LOR; unfold STACK_WIN, ZA_BT_STACK, RT_STACK in *; lia|].
         apply FLN. replace fl with (bv_unsigned a) by lia.
         destruct Hns as [H|[H|[H|H]]];
           [ right; left; exact H
           | right; right; left; rewrite LV1; exact H
           | right; right; right; left; destruct H as (f' & k' & Hin & Hx); exists f', k'; split; [rewrite FRS1; right; exact Hin| exact Hx]
           | right; right; right; right; destruct H as (f' & k' & Hin & Hx); exists f', k'; split; [rewrite FRS1; right; exact Hin| exact Hx] ]. }
    rewrite (MU7 a) by (cbn [outside]; clear - NF1 NF2; lia).
    rewrite (MU6 a) by (cbn [outside]; clear - NF1 NF2 O2 O4; lia).
    rewrite (PRES5 a Ha1) by (clear - O4; lia).
    rewrite (MU4 a) by (cbn [outside]; clear - O1 O4 SPAE LOR; unfold ZA_BT_STACK, RT_STACK in *; lia).
    rewrite (MU3 a) by (cbn [outside]; clear - NF1 NF2 O1 O2 O3 O4 SPAE LOR; unfold ZA_BT_STACK, RT_STACK in *; lia).
    rewrite (PRES2 a ltac:(apply (aclient_mono _ _ usp _ _ spa _ Ha); [auto| auto| ul])). apply (MU1 a). cbn [outside]. clear - O1 SPAE LOR; unfold ZA_BT_STACK, RT_STACK in *. lia. }
  split; [apply (LIB_A_of_munch m6 m8 [(Z.shiftr Fr 3 + SHB, Z.shiftr Fr 3 + SHB + 16); (Fr, Fr + 8); (fl, fl + 1)] LIB6);
          [intros a Ha; cbn [outside] in Ha |- *; rewrite (MU8 a ltac:(cbn [outside]; lia)); apply MU7; cbn [outside]; lia
          | intros x Hx; pose proof (LIB_FP_range x Hx) as LR; pose proof (proj1 (LIB_img _ Hx)) as CS; cbn [outside];
            split; [rewrite ESH; unfold shad, SHB; unfold SEGTOP_A in LR; clear - LR F0; Z.div_mod_to_equations; lia|]; split; [unfold SEGTOP_A in *; clear - LR F0; lia|]; split; [| exact I];
            intros Hfl; apply FLN; replace fl with x by lia; right; left; exact CS]|].

  assert (FLs : dl_As L + 5968 <= fl \/ fl + 1 <= dl_As L).
  { destruct (Z_lt_le_dec fl (dl_As L)); [right; lia|]. destruct (Z_lt_le_dec fl (dl_As L + 5968)); [| left; lia].
    exfalso. apply FLN. right; right; left. apply (in_live_of _ _ _ _ INs1). lia. }
  pose proof (avct_zlength FC6 DL6 N ltac:(lia)) as LCT6. pose proof (av16_zlength BC6 16 ltac:(lia)) as L16'.
  lazymatch type of MU7 with munch ?W7 _ _ =>
    apply (u8arr_transport asegs W7 m6 m7) in ARR6; [| exact MU7| exact WM7| cbn [disjoint_from]; clear - LCT6 SEPfA SEPsA Rtt Rs; lia];
    apply (u32arr_transport asegs W7 m6 m7) in HPA6; [| exact MU7| exact WM7| cbn [disjoint_from]; rewrite av32_length; clear - SEPfA SEPsA Rs; lia];
    apply (u8arr_transport asegs W7 m6 m7) in DPA3; [| exact MU7| exact WM7| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - SEPfA SEPsA Rs; lia];
    apply (u8arr_transport asegs W7 m6 m7) in BLC6; [| exact MU7| exact WM7| cbn [disjoint_from]; clear - L16' SEPfA SEPsA Rs; lia];
    apply (rw_cells_transport asegs W7 m6 m7) in GC6; [| exact MU7| exact WM7| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rs; lia];
    apply (rw_cells_transport asegs W7 m6 m7) in GD6; [| exact MU7| exact WM7| cbn [bD_cells disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rs; lia];
    apply (rw_cells_transport asegs W7 m6 m7) in Gdsc3; [| exact MU7| exact WM7| cbn [disjoint_from cells_size csize Nat.add]; clear - SEPfA SEPsA Rdsc Rs; lia] end.
  lazymatch type of MU8 with munch ?W8 _ _ =>
    apply (u8arr_transport asegs W8 m7 m8) in ARR6; [| exact MU8| exact WM8| cbn [disjoint_from]; clear - LCT6 FLs Rtt Rs; lia];
    apply (u32arr_transport asegs W8 m7 m8) in HPA6; [| exact MU8| exact WM8| cbn [disjoint_from]; rewrite av32_length; clear - FLs Rs; lia];
    apply (u8arr_transport asegs W8 m7 m8) in DPA3; [| exact MU8| exact WM8| cbn [disjoint_from]; rewrite (av8_zlength DP4 573) by lia; clear - FLs Rs; lia];
    apply (u8arr_transport asegs W8 m7 m8) in BLC6; [| exact MU8| exact WM8| cbn [disjoint_from]; clear - L16' FLs Rs; lia];
    apply (rw_cells_transport asegs W8 m7 m8) in GC6; [| exact MU8| exact WM8| cbn [disjoint_from cells_size csize Nat.add]; clear - FLs Rs; lia];
    apply (rw_cells_transport asegs W8 m7 m8) in GD6; [| exact MU8| exact WM8| cbn [bD_cells disjoint_from cells_size csize Nat.add]; clear - FLs Rs; lia];
    apply (rw_cells_transport asegs W8 m7 m8) in Gdsc3; [| exact MU8| exact WM8| cbn [disjoint_from cells_size csize Nat.add]; clear - FLs Rdsc Rs; lia] end.
  unfold bt_body_post. exists FC6, DL6, (arr_set HP4 (HM - 1) (arr_get HP4 1)), DP4, BC6, 1, (HM - 1), OL6, SL6, mc, hh, e0, e1, e2, e3, e4.
  split; [exact ARR6|]. split; [exact HPA6|]. split; [exact DPA3|]. split; [exact GC6|]. split; [exact GD6|]. split; [exact Gdsc3|]. split; [exact BLC6|].
  split; [exact ER6|]. rewrite arr_len_set. repeat split; assumption.
Qed.
End BT.
