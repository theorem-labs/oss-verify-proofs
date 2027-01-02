(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BC/G/DAA_Stmt4FB (mmap-port           ,                         , proposal (W)): generated from the B carry of
   DAA_Stmt4F (12ff8975) with B's path predicate and B's G4 top *)
(** * W5BC.G.DAA_Stmt4FB: deflate() with NO credit spent, over B's path predicate (the B-shaped DAA_Stmt4F).
    - [deflate_in_cpsG4FB]: B's [Zg_defl4B.deflate_in_cpsG4B] word for word but for DAA_Stmt4F's two edits: no
      credit premise, and the post spend 0.
    - [deflate_in_freeB]: B's statement at the ghost-credit signature RTG RT c0 (W5B/A/RT_ghost), for every c0,
      gives the new one at RT (DAA_Stmt4F's deflate_in_free, line for line).
    - [deflate_in_closedG4FB]: so the V-swapped [Zg_defl_closed4BR.deflate_in_closedG4BR], run at RTG through
      [RT_ghost.rt_contractsV_G], proves deflate at zero over any RT whose fake frame is free. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model
  Core.P.Z_defl_path Core.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.SendModel
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFast6 ubsan_halts.Z.RefDeflSlow6 ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.WA_GzHdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.WA_GzTrl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_path4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_HfModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_RlModelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_closed4BR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ghost.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Local Notation bosegs := RtImageB.rtb_psegs.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Stmt4FB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

(** Zg_defl4B.deflate_in_cpsG4B with no credit premise and the spend 0 *)
Definition deflate_in_cpsG4FB : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem) (L : dlay) (wsG hsG lbG : Z) (d : deflate_state) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z),
  vmgrow_stable PMc -> mat_stable PMc -> a0 = wz (dl_S L) -> a1 = wz flush -> tp = wz TP_A ->
  DREPAGs haG bosegs m L d wsG hsG lbG -> din bosegs m L inp -> dout bosegs m L rest0 (ds_strm d) ->
  denvAG RT Σ m L wsG hsG lbG (bv_unsigned sp) lo -> lo + ZA_DEFL_STACK <= bv_unsigned sp ->
  dlay_belowAG L wsG hsG lbG lo (bv_unsigned sp) -> dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0))
    lo (bv_unsigned sp) ->
  (inp = [] \/ in_chunk (rt_live RT Σ) (dl_NI L) (zlength inp) \/ in_stk RT Σ (bv_unsigned sp) (dl_NI L) (zlength inp)) -> (rest0 = [] \/ in_chunk (rt_live RT Σ) (dl_NO L) (Z.of_nat (length rest0))) ->
  0 <= flush <= Z_BLOCK -> ds_sym_end d = (lbG - 1) * 3 -> 0 <= ds_lookahead d ->
  0 <= ds_sym_next d -> 0 <= ds_match_available d ->
  defl_pathgB4 inp flush wsG hsG lbG (deflate_core d flush) d ->
  (* gzio (io_in): input pending means an input to read (next_in may be NULL only with avail_in = 0) *)
  (cs_avail_in (ds_strm d) <> 0 -> 0 < zlength inp) ->
  (length (cs_out_rev (ds_strm (fst (deflate_core d flush)))) <= length rest0)%nat ->
  cps bosegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc ZA_DEFLATE m)))
    (dpostA RT Σ PMc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (slow_W L wsG hsG lbG rest0 lo (bv_unsigned sp))
            0 m
            (fun v m' => v = wz (snd (deflate_core d flush) mod 2^64)
                         /\ DREPAGs haG bosegs m' L (fst (deflate_core d flush)) wsG hsG lbG /\ dout bosegs m' L rest0
                           (ds_strm (fst (deflate_core d flush))))).
End Stmt4FB.

Section Free.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Lemma denvAG_GB : forall (c0 g : Z) (S : rts RT) (m : mem) (L : dlay) (WS HS LB sp lo : Z),
  rt_credit RT S = c0 -> denvAG RT S m L WS HS LB sp lo -> denvAG (RTG RT c0) (S, g) m L WS HS LB sp lo.
Proof.
  intros c0 g S m L WS HS LB sp lo HC EN. destruct EN. constructor; try assumption. split; assumption.
Qed.

Lemma in_stk_GB : forall (c0 g : Z) (S : rts RT) (sp a n : Z), in_stk RT S sp a n -> in_stk (RTG RT c0) (S, g) sp a n.
Proof.
  intros c0 g S sp a n (H1 & H2 & H3). split; [exact H1|]. split; [exact H2|].
  intros [S' g'] m [HA _] E1 E2. exact (H3 S' m HA E1 E2).
Qed.

Theorem deflate_in_freeB : (forall c0, deflate_in_cpsG4B (RTG RT c0)) -> deflate_in_cpsG4FB RT.
Proof.
  intros DG Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L
    wsG hsG lbG d flush inp rest0 lo VS MS E0 E1 E2 DR DI DO EN STK BL SEP IN OUT FL SE LA SN MA PATH AV LEN.
  assert (IN' : inp = [] \/ in_chunk (rt_live (RTG RT (rt_credit RT Σ)) (Σ, ZA_DEFL_COSTG d flush)) (dl_NI L) (zlength inp)
                \/ in_stk (RTG RT (rt_credit RT Σ)) (Σ, ZA_DEFL_COSTG d flush) (bv_unsigned sp) (dl_NI L) (zlength inp)).
  { destruct IN as [IN | [IN | IN]]; [left; exact IN | right; left; exact IN |].
    right; right. exact (in_stk_GB _ _ Σ _ _ _ IN). }
  pose proof (DG (rt_credit RT Σ) (Σ, ZA_DEFL_COSTG d flush) PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3
    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L wsG hsG lbG d flush inp rest0 lo VS MS E0 E1 E2 DR DI DO
    (denvAG_GB _ _ Σ m L wsG hsG lbG (bv_unsigned sp) lo eq_refl EN) STK (Z.le_refl _) BL SEP IN' OUT FL SE LA SN MA
    PATH AV LEN) as H.
  eapply cps_conseq; [exact H | intros c Hc; exact Hc |].
  intros c ([S' g'] & HAST & ZS).
  assert (CR : rt_credit RT S' = rt_credit RT Σ).
  { pose proof HAST as HA2. unfold ASTA, AST in HA2. destruct HA2 as (_ & HP & _ & _). cbv beta in HP.
    destruct HP as (v & m' & _ & ((_ & C') & _) & _). exact C'. }
  exists S'. split.
  - unfold ASTA in *. eapply AST_conseq; [exact HAST | | intros mo Hmo; exact Hmo].
    intros ms (v & m' & RS & ((A' & _) & MI' & WM & ST) & PR & K). exists v, m'.
    split; [exact RS|]. split; [exact (conj A' (conj MI' (conj WM ST)))|]. split; [exact PR | exact K].
  - destruct ZS as (Z1 & Z2 & Z3 & Z4 & _ & Z6). split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|].
    split; [exact Z4|]. split; [rewrite CR; lia| exact Z6].
Qed.


(* the DAA_Closed4 role at B: the V-swapped G4 top under the runtime contracts *)
Theorem deflate_in_closedG4FB : memcpy_icontractV RT e_asan_memcpy -> memset_icontractV RT e_asan_memset ->
  stack_malloc_contractVF RT 1 -> art_facts RT -> deflate_in_cpsG4FB RT.
Proof.
  intros MC MS SM AF. apply deflate_in_freeB. intros c0.
  exact (deflate_in_closedG4BR (RTG RT c0) (rt_contractsV_G RT c0 MC MS SM AF)).
Qed.

End Free.
