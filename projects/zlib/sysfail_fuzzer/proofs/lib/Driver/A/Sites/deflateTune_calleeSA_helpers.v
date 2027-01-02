(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require AdlerModel TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Zd Require ZdLiftKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill FillWinMem SymEx2Tac SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Segs6a DS6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZRepA ShadowWrA GzDeflCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ShadowKitA A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdRepLawsA ZdDeflRepA A_ckitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require Import ZdDeqU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdTwinU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateTune_calleeSA_contract.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation mem := (word -> option byte).


Lemma arrays_agreeA : forall F (m m' : mem) S A,
  DS6a.ds6a_arrays m S A -> MemRel.agree_out F m m' -> MemRel.disj_franges F (S + 212) 5669 ->
  0 <= S -> S + 5881 <= 2 ^ 64 -> DS6a.ds6a_arrays m' S A.
Proof.
  intros F m m' S A H AG D H0 H1.
  assert (SUB : forall P n, S + 212 <= P -> P + n <= S + 5881 -> MemRel.disj_franges F P n).
  { intros P n Ha Hb x Hx. apply D. lia. }
  unfold DS6a.ds6a_arrays, dsl_arrays in *.
  destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  repeat split; (eapply MemRel.cells_agree_out; [exact AG | apply SUB; lia | cbn; lia | lia | lia | eassumption]).
Qed.

Lemma wsr_shadowA : forall RNG P n, CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P mod 8 = 0 -> 0 < n -> n mod 8 = 0 ->
  rng RNG (shadow_of P) (n / 8).
Proof.
  intros RNG P n H P0 P8 N0 N8. unfold CalleeF6a.win_shad_rng in H.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in H.
  unfold shadow_of, SHB.
  eapply rng_sub; [exact H| |]; rewrite !Z.shiftr_div_pow2 by (try lia; Z.div_mod_to_equations; lia);
    change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

Lemma zsrep_munchA : forall mok za zf W (m m' : mem) pv S z,
  ZRepA.zsrepA mok za zf m pv S z -> munch W m m' -> wmono psegsAS m m' -> disjoint_from W pv 112 ->
  ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf W m m' pv S z ZS MU WM D. unfold ZRepA.zsrepA in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegsAS m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegsAS m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    apply (ZdLiftKitA.disj_subA W pv 112); first [exact D | lia]. }
  split; [apply T; [exact C1| lia| cbn; lia]|].
  split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|].
  split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|].
  split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|].
  split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T;
          first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

Lemma dsk_shA_munchA : forall (m m' : mem) W ds ds' S p,
  ZdRepA.dsk_shA m ds S p -> munch W m m' -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  ZdRepA.dsk_invA ds S p -> ZdRepA.dsizesA ds ->
  arr_len (ds_window ds') = arr_len (ds_window ds) -> arr_len (ds_prev ds') = arr_len (ds_prev ds) ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ZdRepA.dsk_shA m' ds' S p.
Proof.
  intros m m' W ds ds' S p (H1 & H2 & H3 & H4 & H5 & H6) MU HW IV DZ LW LP LH LB.
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S47 & SAM & _ & _ & W47 & WAM & _ & _ & P47 & PAM
                  & _ & _ & H47 & HAM & _ & _ & B47 & BAM & _ & STA & _ & _).
  destruct DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELB & _ & DLW & DLP & DLH & DLB & _).
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB0 : 0 < ds_lit_bufsize ds) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
  unfold ZdRepA.dsk_shA, ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in *. rewrite LW, LP, LH, LB.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM, WAM, PAM, HAM, BAM, STA.
  split; [apply (A_u32.shz0_munch psegsAS W m m'); [lia | lia | lia | exact HW | exact H1 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegsAS W m m'); [lia | lia | lia | exact HW | exact H2 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegsAS W m m'); [lia | lia | lia | exact HW | exact H3 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegsAS W m m'); [lia | lia | lia | exact HW | exact H4 | exact MU]|].
  split; [apply (A_u32.shz0_munch psegsAS W m m'); [lia | lia | lia | exact HW | exact H5 | exact MU]|].
  apply (A_u32.shz0_munch psegsAS W m m'); [lia | lia | lia | exact HW | exact H6 | exact MU].
Qed.

Lemma zd_retA_mono : forall F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W STK (m : mem) rcv (P P' : mem -> Prop) ms,
  deflateTune_calleeSA_contract.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W STK m rcv P ms -> (forall m', P m' -> P' m') ->
  deflateTune_calleeSA_contract.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W STK m rcv P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & E & FR & RR & MU & WM & MI
          & RT & ST & SZ & HP) H.
  exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
  split; [exact E|]. split; [exact FR|]. split; [exact RR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact RT|]. split; [exact ST|]. split; [exact SZ | exact (H _ HP)].
Qed.

Lemma def_blksA_deq : forall s1 s2, DEQs s1 s2 -> LibRepA.def_blksA s2 = LibRepA.def_blksA s1.
Proof.
  intros s1 s2 DQ. unfold LibRepA.def_blksA.
  assert (E1 : ds_self_blk s2 = ds_self_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_window_blk s2 = ds_window_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E3 : ds_prev_blk s2 = ds_prev_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E4 : ds_head_blk s2 = ds_head_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E5 : ds_pending_buf_blk s2 = ds_pending_buf_blk s1) by ZdTwinU.deq_eq DQ.
  rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

Lemma slice_subA : forall RNG (m : mem) A k A' k', GzDeflCallSA.gzd_slice_okA RNG m A k -> A <= A' -> A' + k' <= A + k ->
  GzDeflCallSA.gzd_slice_okA RNG m A' k'.
Proof. intros RNG m A k A' k' H H1 H2 P n HP Hn Hn0. apply H; lia. Qed.

Lemma slice_atA : forall RNG (m : mem) P n, GzDeflCallSA.gzd_slice_okA RNG m P n -> 0 < n ->
  shz psegsAS m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n.
Proof. intros RNG m P n H Hn. apply H; lia. Qed.

Lemma grant_sliceA : forall RNG (m : mem) hdr L ids b ptr n, 0 <= hdr -> ZRepA.grant_atA hdr L b ptr n -> In b ids ->
  (forall b blk, In b ids -> L b = Some blk -> GzDeflCallSA.gzd_slice_okA RNG m (snd (fst blk)) (snd blk)) ->
  GzDeflCallSA.gzd_slice_okA RNG m ptr n.
Proof.
  intros RNG m hdr L ids b ptr n Hh (blk & Eb & Ep & En) Hb H.
  apply (slice_subA RNG m (snd (fst blk)) (snd blk)); [exact (H b blk Hb Eb) | lia | lia].
Qed.

Lemma grant_stkA : forall hdr L pv ds lo sp b ptr n, 0 <= hdr ->
  Forall (fun iv => fst iv >= sp \/ snd iv <= lo) (deflateTune_calleeSA_contract.strm_ivlsA L pv ds) ->
  In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA hdr L b ptr n -> ptr >= sp \/ ptr + n <= lo.
Proof.
  intros hdr L pv ds lo sp b ptr n Hh SAP Hb G.
  destruct (ZdDeflRepA.grant_in_blkA hdr L _ b ptr n Hh Hb G) as (lo' & hi' & HI & L1 & L2 & _).
  unfold deflateTune_calleeSA_contract.strm_ivlsA in SAP. apply Forall_cons_iff in SAP as [_ SAP].
  rewrite Forall_forall in SAP. specialize (SAP _ HI). cbn [fst snd] in SAP. lia.
Qed.
