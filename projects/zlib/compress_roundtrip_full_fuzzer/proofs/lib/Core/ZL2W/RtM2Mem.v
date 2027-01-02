(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2Mem — the whole-file stream (plain 1.3.1 image): from run_init's call in LLVMFuzzerTestOneInput's
      whole-file mode, RtMProg's [mstream_mem] then [ret 0] under implM, to the harness's return ([m2_mem]):
      run_init, the deflate steps over the data ([mem_loop]), the closing step when no step sent Z_FINISH,
      stream_done, the check that every byte was compared, run_end, and the frame's release.  Over the four harness
      functions' contracts of RtM2MemDefs, the run's core relation [rcore] they are stated over, and gzio's frame
      laws. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.U_rt_entry_plan Core.ZL2W.U_rt_plan_chain Core.ZL2W.RtM2Defs Core.ZL2W.RtM2Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2W.RtM2Whole Core.ZL2W.RtM2MemDefs
  Core.ZL2W.RtPlanDFlush.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** a byte run's piece: [k] bytes from [off] *)
Lemma piece_bytes : forall m P (rest : list byte) (off k : nat),
  ro_cells psegs m P (map C1 rest) -> (off <= length rest)%nat ->
  bytes_at psegs m (P + Z.of_nat off) (zbytes (map (fun b => bv_unsigned b) (firstn k (skipn off rest)))).
Proof.
  intros m P rest off k H Hl.
  destruct (roc_split m P rest off H) as [_ H1].
  rewrite length_firstn, Nat.min_l in H1 by exact Hl.
  destruct (roc_split m _ (skipn off rest) k H1) as [H2 _].
  rewrite zbytes_map.
  apply bytes_of_roc. exact H2.
Qed.

Lemma rlen_piece : forall (l : list Z) (o k : Z), 0 <= o -> 0 <= k -> o + k <= rlen l ->
  rlen (firstn (Z.to_nat k) (skipn (Z.to_nat o) l)) = k.
Proof.
  intros l o k Ho Hk H. unfold rlen in *. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma s6_b2z : forall (fl : Z) (fin : bool), U_rt_entry_mem.lm_s6 fl (Z.b2z fin) = Z.b2z (fin || (fl =? 4)).
Proof. intros fl fin. unfold U_rt_entry_mem.lm_s6. destruct (fl =? 4), fin; reflexivity. Qed.

Lemma flast_b2z : forall b : bool, negb (Z.b2z b =? 0) = b.
Proof. intros []; reflexivity. Qed.

Lemma not_outside1 : forall a x y, ~ outside [(x, y)] a -> x <= a < y.
Proof.
  intros a x y H. cbn [outside] in H.
  destruct (Z_le_gt_dec x a); [destruct (Z_lt_ge_dec a y)|]; [lia| |];
    exfalso; apply H; (split; [lia| exact I]).
Qed.

(** the run struct at fp + 592 is 8-aligned when sp0 is 16-aligned (r5: the streams' frame facts) *)
Lemma r8_of_sp : forall x, x mod 16 = 0 -> (x - 992 + 592) mod 8 = 0.
Proof. intros x H. Z.div_mod_to_equations. lia. Qed.

Section Mem2.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
(* r8 (         ): no output-total budget; deflate's totals are mod 2^64 (RtM2ZDefs r8) *)
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis RCX : rcore_xport z addr rcore rown.
Hypothesis RCE : rcore_es z rcore.
Hypothesis ROE : rown_es z rown.
(** A region of the caller's own stack, between a callee's stack pointer and the caller's, is the callee's client
    memory (the run lives in the harness's frame). *)
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis RUNINIT : rt_run_init_spec e z addr env frame client hstk rcore rown.
Hypothesis DEFSTEP : rt_deflate_step_spec e z addr env frame client hstk rcore rown.
Hypothesis SDONE : rt_stream_done_spec e z addr env frame hstk rcore rown.
Hypothesis RUNEND : rt_run_end_spec e z env frame client hstk rcore rown.

(** The harness between its calls in whole-file mode: M2-whole's [hb] with the run owning [rown r], the run's core
    at fp + 592 (its plan at fp + 8), its comparison source against the data at [P], and its 320 bytes written. *)
Definition hm (c : Cl) (s00 : St) (m00 : mem) (sp0 tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (r : mrun z) (s : St) (m : mem) : Prop :=
  hb env frame client c s00 m00 sp0 tp lo pl P N rest sv (rown r) s m
  /\ rcore r s m (bv_unsigned sp0 - 992 + 592) (bv_unsigned sp0 - 992 + 8)
  /\ es_rel addr (m_es z r) P m (bv_unsigned sp0 - 992 + 592)
  /\ es_whole (m_es z r) (map (fun b => bv_unsigned b) rest)
  /\ (exists j : list byte, rw_cells psegs m (bv_unsigned sp0 - 992 + 592) [CB 320 j])
  /\ m_iin z r = [].

(** a call that writes the run (and the blocks it owns) keeps [hb] *)
Lemma hb_run_call : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O O' s s' m m',
  hb env frame client c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  env c s00 m00 [] sp0 tp lo ->
  frame c s s' m m' (wz (bv_unsigned sp0 - 992)) [(bv_unsigned sp0 - 992 + 592, bv_unsigned sp0 - 992 + 592 + RT_RUN)] ->
  env c s' m' O' (wz (bv_unsigned sp0 - 992)) tp lo ->
  0 <= lo -> lo + 32 <= bv_unsigned sp0 - 992 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  (exists j : list byte, rw_cells psegs m' (bv_unsigned sp0 - 992 + 592) [CB 320 j]) ->
  hb env frame client c s00 m00 sp0 tp lo pl P N rest sv O' s' m'.
Proof.
  intros c s00 m00 sp0 tp lo pl P N rest sv O O' s s' m m' HB E0 FR E' L0 L1 HPN HP HN LEN [j J].
  eapply (hb_call addr env frame client LAWS L_fdrop L_fclient); [exact HB| exact E0| exact FR| exact E'| lia| lia| lia| lia| lia| exact LEN| |].
  - constructor; [cbn [fst snd]; unfold RT_RUN; lia| constructor].
  - intros a Ha Hn. apply not_outside1 in Hn. apply (rwc_rw m' _ [CB 320 j] J). cbn [cells_size csize]. unfold RT_RUN in Hn. lia.
Qed.

(** a call that only reads keeps [hb] *)
Lemma hb_read_call : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O O' s s' m m',
  hb env frame client c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  env c s00 m00 [] sp0 tp lo ->
  frame c s s' m m' (wz (bv_unsigned sp0 - 992)) [] ->
  env c s' m' O' (wz (bv_unsigned sp0 - 992)) tp lo ->
  0 <= lo -> lo + 32 <= bv_unsigned sp0 - 992 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hb env frame client c s00 m00 sp0 tp lo pl P N rest sv O' s' m'.
Proof.
  intros c s00 m00 sp0 tp lo pl P N rest sv O O' s s' m m' HB E0 FR E' L0 L1 HPN HP HN LEN.
  eapply (hb_call addr env frame client LAWS L_fdrop L_fclient); [exact HB| exact E0| exact FR| exact E'| lia| lia| lia| lia| lia| exact LEN| constructor|].
  intros a Ha Hn. exfalso. apply Hn. exact I.
Qed.

(** a deflate step's slot in the plan, at the model's index *)
Lemma dstep_slot : forall m F pl (k : nat), plan_cells m (F + 8) pl -> plan_ok pl ->
  let st := nth (Nat.modulo k (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH) in
  ro_cells psegs m (F + 56 + 24 * (Z.of_nat k mod Z.of_nat (p_nd pl)))
    [C8 (wz (st_in st)); C8 (wz (st_out st)); C4 (wz (st_flush st))]
  /\ step_ok st /\ st_flush st <= 5 /\ (1 <= p_nd pl <= 8)%nat.
Proof.
  intros m F pl k (_ & _ & _ & PD & _) (ND & _ & DOK & _ & DF5 & _) st.
  assert (KM : (Nat.modulo k (p_nd pl) < 8)%nat) by (pose proof (Nat.mod_upper_bound k (p_nd pl) ltac:(lia)); lia).
  pose proof (PD _ (conj (Nat.le_0_l _) KM)) as H.
  unfold step_cells, dflt_step in H. rewrite Nat2Z.inj_mod in H.
  split; [eapply roc_eq; [exact (proj1 H)| lia]|]. split; [apply DOK; exact KM|]. split; [apply DF5; exact KM| exact ND].
Qed.

(** ** The deflate steps' loop, from deflate_step's return: the step just made ([K], its flush [FL]), the offset
    reached ([OFF]), whether an earlier step sent Z_FINISH ([fin]) *)
Lemma mem_loop : forall (fuel : nat) (Q' : mrun z * nat * bool -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (s9 s10 s11 : word) (r : mrun z) (K : nat) (fin : bool) (FL OFF : Z)
    (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 -> bv_unsigned sp0 < 2 ^ 62 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) ->
  plan_ok pl -> dflush_ok pl -> iflush_ok pl -> P + N + 8 <= lo -> 0 <= P -> length rest = Z.to_nat N -> N < 2 ^ 64 ->
  hm c s00 m00 sp0 tp lo pl P N rest sv r s m -> frm0 fc ->
  0 < OFF <= N -> Z.of_nat K < OFF -> 0 <= FL < 2 ^ 31 ->
  zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= OFF ->
  (forall (r' : mrun z) (K' : nat) (fin' : bool) (FL' : Z) (s' : St) (m' : mem)
          (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (Fr' : bvmap 5 word) (fc' : bv 32),
     hm c s00 m00 sp0 tp lo pl P N rest sv r' s' m' -> frm0 fc' -> Z.of_nat K' < N -> 0 <= FL' < 2 ^ 31 ->
     zc_itout z (m_is z r') = es_off (m_es z r') -> 0 <= zc_dtin z (m_ds z r') <= N ->
     Q' (r', S K', fin' || (FL' =? 4)) s'
       (MS (mkR (wz U_rt_entry_mem.lm_ret_ds) fp gp tp t0' t1' t2' (wz N) (wz P) a0' a1' a2' a3' a4' a5' a6' a7'
                (wz FL') (wz (bv_unsigned fp + 8)) (wz (bv_unsigned fp + 56)) (wz (Z.of_nat K')) (wz (Z.b2z fin')) (wz N) (wz 4) s9 s10 s11
                t3' t4' t5' t6') Fr' (wz U_rt_entry_mem.lm_ret_ds) fc' None m' (seg_rom psegs))) ->
  implM psegs (mmem_loop e z pl fuel r (map (fun b => bv_unsigned b) rest) OFF (S K) (fin || (FL =? 4))) s Q'
    (MS (mkR (wz U_rt_entry_mem.lm_ret_ds) fp gp tp t0 t1 t2 (wz N) (wz P) a0 a1 a2 a3 a4 a5 a6 a7
             (wz FL) (wz (bv_unsigned fp + 8)) (wz (bv_unsigned fp + 56)) (wz (Z.of_nat K)) (wz (Z.b2z fin)) (wz OFF) (wz 4) s9 s10 s11
             t3 t4 t5 t6) Fr (wz U_rt_entry_mem.lm_ret_ds) fc None m (seg_rom psegs)).
Proof.
  induction fuel as [|f IH];
    intros Q' c s00 m00 sp0 gp tp lo pl P N rest sv s9 s10 s11 r K fin FL OFF
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 SPB HS POK DFL IFL HPN HP LEN HN32 HM FRM
      HOFF HK HFL HIO HDT KH.
  { cbn [mmem_loop]. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. }
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 992) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  cbn [mmem_loop]. rewrite LD.
  destruct (Z.ltb_spec OFF N) as [LT|GE].
  2:{ (* the data is used up: the loop returns *)
    apply (implM_eret e MON). apply evt_done.
    assert (OFFN : OFF = N) by lia. subst OFF.
    eapply KH; [exact HM| exact FRM| lia| exact HFL| exact HIO| lia]. }
  (* a step: piece := min (N - OFF) d.in, flush := Z_FINISH on the last piece when finish_last *)
  destruct HM as (HB & RC & ES & EW & J & II).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  destruct (dstep_slot m (bv_unsigned sp0 - 992) pl (S K) PC POK) as (SLOT & (SIN & SOUT & SFL) & SF5 & NDR).
  set (st := nth (Nat.modulo (S K) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)) in *.
  assert (EST : dstep pl (S K) = st) by reflexivity. rewrite EST.
  set (piece := Z.min (N - OFF) (st_in st)).
  assert (PCR : 1 <= piece <= N - OFF) by (unfold piece; lia).
  pose proof PC as (PSET & PFM & PNI & PD & PI).
  change [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz (Z.b2z (p_file pl)))] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [_ PFM1].
  (* W10l: on to deflate_step(&r, data + OFF, piece, flush, d.out) *)
  pose proof U_rt_entry_mem.lm_w10l_proof as W10. unfold U_rt_entry_mem.lm_w10l_stmt in W10.
  eapply implM_evt.
  { apply (W10 (wz U_rt_entry_mem.lm_ret_ds) fp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9 s10 s11 t3 t4 t5 t6 Fr fc m
             N P (Z.of_nat K) (Z.b2z fin) FL OFF (Z.of_nat (p_nd pl)) (Z.b2z (p_finlast pl))
             (bv_unsigned fp + 56 + 24 * ((Z.of_nat K + 1) mod Z.of_nat (p_nd pl)))
             (st_in st) (st_out st) (st_flush st)).
    all: first [lia| reflexivity| (destruct fin; cbn; lia)| (destruct (p_finlast pl); cbn; lia)| idtac].
    - eapply roc_eq; [exact (proj1 PFM1)| cbn [cells_size csize]; lia].
    - eapply roc_eq; [exact SLOT| rewrite Nat2Z.inj_succ, <- Z.add_1_r; lia]. }
  intros ms1 (a5b & ->).
  (* the model's flush and piece, as the walk computes them *)
  assert (EFL : U_rt_entry_mem.lm_flush (Z.b2z (p_finlast pl)) N OFF (st_in st) (st_flush st)
                = (if p_finlast pl && (OFF + piece =? N) then RZ_FINISH else st_flush st)).
  { unfold U_rt_entry_mem.lm_flush, U_rt_entry_mem.lm_piece. rewrite flast_b2z. fold piece.
    rewrite (Z.add_comm piece OFF). reflexivity. }
  assert (EPC : U_rt_entry_mem.lm_piece N OFF (st_in st) = piece) by reflexivity.
  rewrite EFL, EPC.
  set (fl := if p_finlast pl && (OFF + piece =? N) then RZ_FINISH else st_flush st) in *.
  assert (FLR : 0 <= fl <= 5) by (unfold fl; destruct (p_finlast pl && (OFF + piece =? N)); unfold RZ_FINISH; lia).
  assert (LP : rlen (firstn (Z.to_nat piece) (skipn (Z.to_nat OFF) (map (fun b => bv_unsigned b) rest))) = piece).
  { apply rlen_piece; [lia| lia| rewrite LD; lia]. }
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (DEFSTEP [] pl f r (bv_unsigned sp0 - 992 + 592) (bv_unsigned sp0 - 992 + 8) P (P + OFF)
             (map (fun b => bv_unsigned b) rest)
             (firstn (Z.to_nat piece) (skipn (Z.to_nat OFF) (map (fun b => bv_unsigned b) rest))) fl (st_out st)).
    - eapply call_env; [exact LAWS| exact E| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite LP; reflexivity|].
      split; [reflexivity|]. split; [reflexivity|].
      split; [exact RC|]. split; [exact ES|]. split; [exact EW|]. split; [exact PC|]. split; [exact POK|].
      split; [rewrite zbytes_map; apply bytes_of_roc; exact DA|].
      split; [apply bytes_rng|].
      split; [rewrite LD; eapply L_cmono; [exact CL| lia]|].
      split; [rewrite skipn_map, firstn_map; replace (P + OFF) with (P + Z.of_nat (Z.to_nat OFF)) by lia;
              apply piece_bytes; [exact DA| lia]|].
      split; [rewrite skipn_map, firstn_map; apply bytes_rng|].
      split; [lia|]. split; [rewrite LP, LD; lia|].
      split; [lia|]. split; [lia|]. split; [pose proof (HS HDeflateStep); rewrite LD; lia|].
      split; [unfold RT_RUN; lia|]. split; [lia|]. split; [right; lia|].
      split; [lia|]. split; [rewrite LP; lia|]. split; [exact FLR|].
      split; [unfold RT_PIECE_MAX in *; lia|]. split; [rewrite LP; unfold piece, RT_PIECE_MAX in *; lia|].
      split; [exact HIO|]. split; [lia|]. split; [exact II|].
      split; [exact J| split; [eapply L_cown; [exact ENV0| lia| unfold RT_RUN; lia]|
              split; [lia| split; [apply r8_of_sp; exact AL| exact IFL]]]].
    - pose proof (HS HDeflateStep). lia.
    - exact FAL.
    - exact FRM. }
  intros [go r'] s1 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5c & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC1 & ES1 & EW1 & IO1 & DT1 & II1 & J1)).
  cbn [snd app] in RC1, ES1, EW1, IO1, DT1, ENV1.
  assert (HB1 : hb env frame client c s00 m00 sp0 tp lo pl P N rest sv (rown r') s1 m1).
  { eapply hb_run_call; [exact HB| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN| exact J1]. }
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_ds; first [lia| reflexivity]).
  cbv beta iota.
  replace (Z.of_nat K + 1) with (Z.of_nat (S K)) by lia.
  rewrite s6_b2z.
  replace (piece + OFF) with (OFF + piece) by lia.
  change ((fin || (FL =? 4)) || (fl =? RZ_FINISH)) with ((fin || (FL =? 4)) || (fl =? 4)).
  eapply IH; [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact SPB| exact HS| exact POK| exact DFL| exact IFL|
              exact HPN|
              exact HP| exact LEN| exact HN32| | exact FRM1| lia| lia| lia| exact IO1| lia| exact KH].
  split; [exact HB1|]. split; [exact RC1|]. split; [exact ES1|]. split; [exact EW1|]. split; [exact J1| exact II1].
Qed.

(** The whole-file stream's end: the harness has returned, its saved registers back, its environment at its entry
    stack pointer owning nothing, and the frame it leaves its caller. *)
Definition mm_post (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z)
    (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 : word) (s : St) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    ms = MS (mkR rax sp0 gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x s6x s7x s8x s9 s10 s11
                 t3 t4 t5 t6) F (ret_pc rax) fc None m (seg_rom psegs)
    /\ frm0 fc /\ env c s m [] sp0 tp lo /\ frame c s00 s m00 m sp0 [].

(** ** From stream_done's call: stream_done, the check that every byte was compared, run_end, the release *)
Lemma mem_sd : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 : word) (r : mrun z)
    (t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32)
    (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  hm c s00 m00 sp0 tp lo pl P N rest (lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x) r s m -> frm0 fc ->
  implM psegs (e_bind e (mstream_done e z r N) (fun _ =>
                e_bind e (match m_es z r with
                          | MWhole _ off => if off =? N then e_ret e tt else e_abort e
                          | MFile _ _ _ => e_ret e tt
                          end)
                  (fun _ => mrun_end e z r true)))
    s (fun _ s' ms' => evt psegs (mm_post c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 s') ms')
    (MS (mkR (wz U_rt_entry_mem.lm_ret_sd) fp gp tp t0 t1 t2 (wz N) s1 (wz (bv_unsigned fp + 592)) (wz N)
             a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz stream_done_entry) fc None m (seg_rom psegs)).
Proof.
  intros c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 r
    t0 t1 t2 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 HS HPN HP HN LEN HM FRM.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 992) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & _).
  destruct HM as (HB & RC & ES & EW & J & II).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  (* stream_done: reads the core *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (SDONE [] r (bv_unsigned sp0 - 992 + 592) (bv_unsigned sp0 - 992 + 8) N).
    - eapply call_env; [exact LAWS| exact E| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|]. split; [exact RC|]. unfold RT_RUN. repeat split; lia.
    - pose proof (HS HStreamDone). lia.
    - exact FAL.
    - exact FRM. }
  intros [] s1' ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & RC1).
  cbn [app] in ENV1.
  assert (HB1 : hb env frame client c s00 m00 sp0 tp lo pl P N rest (lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x)
                  (rown r) s1' m1).
  { eapply hb_read_call; [exact HB| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN]. }
  destruct J as [j J0].
  assert (J1 : rw_cells psegs m1 (bv_unsigned sp0 - 992 + 592) [CB 320 j])
    by (eapply (carry addr env frame client LAWS); [exact FRAME1| exact J0| lia| exact I]).
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_sd; first [lia| reflexivity]).
  cbv beta.
  (* the comparison                    mode against the data *)
  destruct (m_es z r) as [exp off| fd eb buf] eqn:EES; cbn [es_whole] in EW; [| contradiction].
  subst exp. cbn [es_rel] in ES. destruct ES as (C1 & C2 & OFFR & PE0 & PEN).
  destruct (Z.eqb_spec off N) as [OK|NO].
  2:{ apply (implM_ebind e MON). apply (implM_eabort e MON). }
  subst off.
  assert (C1' : rw_cells psegs m1 (bv_unsigned sp0 - 992 + 592 + 264)
                  [C8 (wz P); C8 (wz (rlen (map (fun b => bv_unsigned b) rest))); C8 (wz N); C4 (wz (-1))])
    by (eapply (carry addr env frame client LAWS); [exact FRAME1| exact C1| lia| exact I]).
  change [C8 (wz P); C8 (wz (rlen (map (fun b => bv_unsigned b) rest))); C8 (wz N); C4 (wz (-1))]
    with ([C8 (wz P); C8 (wz (rlen (map (fun b => bv_unsigned b) rest)))] ++ [C8 (wz N)] ++ [C4 (wz (-1))]) in C1'.
  apply rwc_app in C1'. destruct C1' as [_ C1']. apply rwc_app in C1'. destruct C1' as [OFFC _].
  (* W12: on to run_end(&r, 1) *)
  pose proof U_rt_entry_mem.lm_w12_proof as W12. unfold U_rt_entry_mem.lm_w12_stmt in W12.
  eapply implM_evt.
  { apply (W12 (wz U_rt_entry_mem.lm_ret_sd) fp gp tp t0b t1b t2b s1 a0b a1b a2b a3b a4b a5b a6b a7b
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1 N); [lia| lia| | lia].
    eapply roc_eq; [exact (proj1 OFFC)| cbn [cells_size csize]; lia]. }
  intros ms2 ->.
  apply (implM_ebind e MON). apply (implM_eret e MON). apply evt_done.
  (* run_end: ends both streams, frees the buffers; the run owns nothing after it *)
  eapply implM_mono.
  { apply (RUNEND [] r (bv_unsigned sp0 - 992 + 592) (bv_unsigned sp0 - 992 + 8) true).
    - eapply call_env; [exact LAWS| exact (proj1 HB1)| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|]. split; [exact RC1|]. unfold RT_RUN.
      split; [lia|]. split; [lia|]. split; [exists j; exact J1|].
      split; [eapply L_cown; [exact ENV0| lia| unfold RT_ES; lia]| apply r8_of_sp; exact AL].
    - pose proof (HS HRunEnd). lia.
    - exact FAL.
    - exact FRM1. }
  intros [] s2' ms3 POST.
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & J2).
  assert (HB2 : hb env frame client c s00 m00 sp0 tp lo pl P N rest (lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x)
                  [] s2' m2).
  { eapply hb_run_call; [exact HB1| exact ENV0| | exact ENV2| lia| lia| lia| lia| lia| exact LEN| exact J2].
    (* run_end's footprint is the run's first 264 bytes (RT_ES); hb wants the 320 *)
    pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
    eapply L_fmono; [exact FRAME2| try unfold fp; first [apply Z.le_refl| rewrite ?HFP; lia]|].
    intros x Hx. cbn [outside] in Hx |- *. unfold RT_RUN, RT_ES in *. destruct Hx as [Hx _]. split; [lia| exact I]. }
  destruct HB2 as (E2 & FR2 & PC2 & CU2 & DA2 & CL2 & SV2 & ST2).
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_re; first [lia| reflexivity]).
  (* W13: the frame released, the harness returns 0 *)
  pose proof (L_stk _ _ _ _ _ _ _ E2) as STK.
  destruct (stk_split psegs m2 lo (bv_unsigned sp0 - 992) (bv_unsigned sp0) STK ltac:(lia)) as [STLO _].
  destruct (stk_split psegs m2 (bv_unsigned sp0 - 992) (bv_unsigned sp0 - 992 + 912) (bv_unsigned sp0) ST2 ltac:(lia))
    as [ST784 _].
  destruct (stk_carve psegs m2 (bv_unsigned sp0 - 992) (bv_unsigned sp0 - 992 + 912) 912 ST784 ltac:(lia)) as [_ [jk JK]].
  pose proof U_rt_entry_mem.lm_w13_proof as W13. unfold U_rt_entry_mem.lm_w13_stmt in W13.
  eapply evt_cut.
  { apply (W13 (wz U_rt_entry_mem.lm_ret_re) fp gp tp t0c t1c t2c (wz N) s1 a0c a1c a2c a3c a4c a5c a6c a7c
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c rax s0x s1x s2x s3x s4x s5x s6x s7x s8x jk Fc fcc m2 lo).
    - rewrite HFP. exact STLO.
    - lia.
    - rewrite HFP. eapply rwc_join; [replace (bv_unsigned sp0 - 992) with (bv_unsigned sp0 - 992 + 912 - Z.of_nat 912) by lia;
                                     exact JK| exact SV2| cbn [cells_size csize]; lia].
    - exact (L_mi _ _ _ _ _ _ _ E2). }
  intros ms4 (-> & _).
  apply evt_done. exists t0c, t1c, t2c, a1c, a2c, a3c, a4c, a5c, a6c, a7c, t3c, t4c, t5c, t6c, Fc, fcc, m2.
  split; [| split; [exact FRM2| split; [exact E2| exact FR2]]].
  rewrite L2, Z_to_bv_bv_unsigned. reflexivity.
Qed.

(** the run's 320 bytes, from the frame's stack *)
Lemma run_cb : forall m (sp0 : word), stk psegs m (bv_unsigned sp0 - 992) (bv_unsigned sp0) ->
  exists j : list byte, rw_cells psegs m (bv_unsigned sp0 - 992 + 592) [CB 320 j].
Proof.
  intros m sp0 ST. pose proof ST as (S0 & S1 & _).
  destruct (stk_split psegs m _ (bv_unsigned sp0 - 992 + 912) _ ST ltac:(lia)) as [SA _].
  destruct (stk_split psegs m _ (bv_unsigned sp0 - 992 + 592) _ SA ltac:(lia)) as [_ SB].
  destruct (stk_carve psegs m _ _ 320 SB ltac:(lia)) as [_ [j J]].
  exists j. replace (bv_unsigned sp0 - 992 + 592) with (bv_unsigned sp0 - 992 + 912 - Z.of_nat 320) by lia. exact J.
Qed.

(** ** The closing step (Z_FINISH with no input), from deflate_step's call, then the end *)
Lemma mem_close : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 : word) (r : mrun z) (QE room : Z)
    (t0 t1 t2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (s : St) (m : mem),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N -> N < 2 ^ 64 -> 1 <= room <= RT_PIECE_MAX ->
  QE = P + N ->
  plan_ok pl -> iflush_ok pl -> zc_itout z (m_is z r) = es_off (m_es z r) -> 0 <= zc_dtin z (m_ds z r) <= N ->
  hm c s00 m00 sp0 tp lo pl P N rest (lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x) r s m -> frm0 fc ->
  implM psegs (e_bind e (e_bind e (mdeflate_step e z pl fuel r [] RZ_FINISH room)
                                    (fun x => match x with (_, r0) => e_ret e r0 end))
                 (fun r2 => e_bind e (mstream_done e z r2 N) (fun _ =>
                              e_bind e (match m_es z r2 with
                                        | MWhole _ off => if off =? N then e_ret e tt else e_abort e
                                        | MFile _ _ _ => e_ret e tt
                                        end)
                                (fun _ => mrun_end e z r2 true))))
    s (fun _ s' ms' => evt psegs (mm_post c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 s') ms')
    (MS (mkR (wz U_rt_entry_mem.lm_ret_dsf) fp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned fp + 592)) (wz QE)
             (wz 0) (wz 4) (wz room) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz deflate_step_entry) fc None m (seg_rom psegs)).
Proof.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 r QE room
    t0 t1 t2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 t3 t4 t5 t6 Fr fc s m fp ENV0 AL L0 L1 L2 HS HPN HP HN LEN HN32 HRM HQE POK IFL HIO
    HDT HM FRM.
  subst QE.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 992) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  destruct HM as (HB & RC & ES & EW & J & II).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  apply (implM_ebind e MON). apply (implM_ebind e MON). eapply implM_mono.
  { apply (DEFSTEP [] pl fuel r (bv_unsigned sp0 - 992 + 592) (bv_unsigned sp0 - 992 + 8) P (P + N)
             (map (fun b => bv_unsigned b) rest) [] RZ_FINISH room).
    - eapply call_env; [exact LAWS| exact E| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|].
      split; [exact RC|]. split; [exact ES|]. split; [exact EW|]. split; [exact PC|]. split; [exact POK|].
      split; [rewrite zbytes_map; apply bytes_of_roc; exact DA|].
      split; [apply bytes_rng|].
      split; [rewrite LD; eapply L_cmono; [exact CL| lia]|].
      split; [unfold bytes_at; cbn [zbytes map length]; split; [lia| split; [lia| intros i Hi; lia]]|].
      split; [constructor|].
      split; [lia|]. split; [rewrite LD; change (rlen (@nil Z)) with 0; lia|].
      split; [lia|]. split; [lia|]. split; [pose proof (HS HDeflateStep); rewrite LD; lia|].
      split; [unfold RT_RUN; lia|]. split; [lia|]. split; [right; lia|].
      split; [lia|]. split; [change (rlen (@nil Z)) with 0; lia|].
      split; [unfold RZ_FINISH; lia|]. split; [lia|].
      split; [change (rlen (@nil Z)) with 0; unfold RT_PIECE_MAX; lia|].
      split; [exact HIO|]. split; [lia|]. split; [exact II|].
      split; [exact J| split; [eapply L_cown; [exact ENV0| lia| unfold RT_RUN; lia]|
              split; [lia| split; [apply r8_of_sp; exact AL| exact IFL]]]].
    - pose proof (HS HDeflateStep). lia.
    - exact FAL.
    - exact FRM. }
  intros [go r'] s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC1 & ES1 & EW1 & _ & _ & II1 & J1)).
  cbn [snd app] in RC1, ES1, EW1, ENV1.
  assert (HB1 : hb env frame client c s00 m00 sp0 tp lo pl P N rest (lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x)
                  (rown r') s1 m1).
  { eapply hb_run_call; [exact HB| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN| exact J1]. }
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_dsf; first [lia| reflexivity]).
  cbv beta iota.
  (* W11: on to stream_done(&r, len) *)
  pose proof U_rt_entry_mem.lm_w11_proof as W11. unfold U_rt_entry_mem.lm_w11_stmt in W11.
  eapply implM_evt.
  { apply (W11 (wz U_rt_entry_mem.lm_ret_dsf) fp gp tp t0b t1b t2b (wz P) a0b a1b a2b a3b a4b a5b a6b a7b
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb m1 N); lia. }
  intros ms2 ->.
  apply (implM_eret e MON). apply evt_done.
  eapply mem_sd; [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact HS| exact HPN| exact HP| exact HN| exact LEN| | exact FRM1].
  split; [exact HB1|]. split; [exact RC1|]. split; [exact ES1|]. split; [exact EW1|]. split; [exact J1| exact II1].
Qed.

(** the plan's flag cells at fp + 40 / fp + 36 *)
Lemma plan_flags : forall m F pl, plan_cells m (F + 8) pl ->
  ro_cells psegs m (F + 40) [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
  /\ ro_cells psegs m (F + 44) [C4 (wz (Z.of_nat (p_nd pl)))].
Proof.
  intros m F pl (_ & PFM & _).
  change [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz (Z.b2z (p_file pl)))] ++ [C4 (wz (Z.b2z (p_finlast pl)))] ++ [C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  pose proof PFM as PF2. apply rwc_app in PFM. destruct PFM as [_ PFM1].
  split; [eapply roc_eq; [exact (proj1 PFM1)| cbn [cells_size csize]; lia]|].
  apply rwc_app in PF2. destruct PF2 as [_ PF2]. apply rwc_app in PF2. destruct PF2 as [_ PF3].
  eapply roc_eq; [exact (proj1 PF3)| cbn [cells_size csize]; lia].
Qed.

(** a step slot's out cell *)
Lemma slot_out : forall m A (a b : word) (c : word), ro_cells psegs m A [C8 a; C8 b; C4 c] -> ro_cells psegs m (A + 8) [C8 b].
Proof.
  intros m A a b c H. change [C8 a; C8 b; C4 c] with ([C8 a] ++ [C8 b] ++ [C4 c]) in H.
  apply roc_app in H. destruct H as [_ H]. apply roc_app in H. destruct H as [H _].
  eapply roc_eq; [exact H| cbn [cells_size csize]; lia].
Qed.

Lemma dj1 : forall x y A n, A + n <= x \/ y <= A -> disjoint_from [(x, y)] A n.
Proof.
  intros x y A n H. apply (dj_of_forall [(x, y)] A n x y); [constructor; [cbn; lia| constructor]| exact H].
Qed.

(** owned blocks lie outside the harness's stack *)
Lemma outside_owned : forall (O : list (ptr * Z)) lo (sp0 : word) a,
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp0 <= fst iv) (fp_of addr O) -> lo <= a < bv_unsigned sp0 ->
  outside (fp_of addr O) a.
Proof.
  intros O lo sp0 a H Ha. induction (fp_of addr O) as [|[l h] W IH]; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn in H1. split; [lia| exact (IH H2)].
Qed.

(** ** M2-mem: from run_init's call (M2-whole's [ri_pre]), the model's whole-file stream to the harness's return *)
Theorem m2_mem : forall (fuel : nat) (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan)
    (P N : Z) (rest : list byte) (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s6 s7 s8 s9 s10 s11 : word)
    (s : St) (ms : machine_state),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 -> bv_unsigned sp0 < 2 ^ 62 ->
  (forall h, 0 <= hstk h /\ lo + hstk h <= bv_unsigned fp) -> plan_ok pl -> dflush_ok pl -> iflush_ok pl -> N < 2 ^ 64 ->
  ri_pre env frame client c s00 m00 sp0 gp tp lo pl P N rest (lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x)
    s6 s7 s8 s9 s10 s11 s ms ->
  implM psegs (mstream_mem e z pl fuel (map (fun b => bv_unsigned b) rest)) s
    (fun _ s' ms' => evt psegs (mm_post c s00 m00 sp0 gp tp lo rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9 s10 s11 s') ms')
    ms.
Proof using St ptr Cl e z addr env frame client hstk rcore rown LAWS MON L_fdrop L_fclient L_cmono RCX RCE ROE L_cown RUNINIT DEFSTEP SDONE RUNEND.
  intros fuel c s00 m00 sp0 gp tp lo pl P N rest rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s6 s7 s8 s9 s10 s11 s ms fp
    ENV0 AL L0 L1 L2 SPB HS POK DFL IFL HN32 RI.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 992) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & L_ssep & _).
  unfold ri_pre in RI. cbv zeta in RI. fold fp in RI.
  destruct RI as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s5 & t3 & t4 & t5 & t6 & Fr & fc & m & -> & FRM & E & FR
                  & PC & CUR & CL & JK & SV & ST).
  destruct CUR as (CU & DA & LEN & HP & HN & HPN).
  rewrite HFP in PC, CU, JK, SV, ST.
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  set (sv := lf_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x) in *.
  assert (HB0 : hb env frame client c s00 m00 sp0 tp lo pl P N rest sv [] s m).
  { split; [exact E|]. split; [exact FR|]. split; [exact PC|]. split; [exact CU|]. split; [exact DA|].
    split; [exact CL|]. split; [exact SV| exact ST]. }
  unfold mstream_mem.
  (* run_init *)
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (RUNINIT [] pl (bv_unsigned sp0 - 992 + 592) (bv_unsigned sp0 - 992 + 8)).
    - eapply call_env; [exact LAWS| exact E| lia].
    - rewrite HFP. split; [reflexivity|]. split; [reflexivity|].
      split; [destruct JK as [jk JK]; exists (firstn 320 (skipn 136 jk));
              replace (bv_unsigned sp0 - 992 + 592) with (bv_unsigned sp0 - 992 + 456 + Z.of_nat 136) by lia;
              apply (rwc_cut m _ 456 jk 136 320 JK); lia|].
      split; [exact PC|]. split; [exact POK|]. unfold RT_RUN. split; [lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [eapply L_cown; [exact ENV0| lia| lia]| apply r8_of_sp; exact AL].
    - pose proof (HS HRunInit). lia.
    - exact FAL.
    - exact FRM. }
  intros r0 s1 ms1 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV1 & FRAME1 & KEEP1 & (RC0 & ES0 & EES0 & IO0 & DT0 & II0 & J0)).
  cbn [app] in ENV1.
  assert (HB1 : hb env frame client c s00 m00 sp0 tp lo pl P N rest sv (rown r0) s1 m1).
  { eapply hb_run_call; [exact HB0| exact ENV0| exact FRAME1| exact ENV1| lia| lia| lia| lia| lia| exact LEN| exact J0]. }
  pose proof HB1 as (E1 & FR1 & PC1 & CU1 & DA1 & CL1 & SV1 & ST1).
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_ri; first [lia| reflexivity]).
  cbv beta. rewrite LD.
  (* the run's comparison source as run_init leaves it: exp = NULL, exp_n = 0, exp_off = 0, efd = -1 *)
  rewrite EES0 in ES0. cbn [es_rel] in ES0. destruct ES0 as (C1 & C2 & _ & _ & _).
  change [C8 (wz 0); C8 (wz (rlen (@nil Z))); C8 (wz 0); C4 (wz (-1))]
    with ([C8 (wz 0); C8 (wz (rlen (@nil Z)))] ++ [C8 (wz 0); C4 (wz (-1))]) in C1.
  apply rwc_app in C1. destruct C1 as [C1a C1b]. cbn [cells_size csize] in C1b.
  destruct (plan_flags m1 (bv_unsigned sp0 - 992) pl PC1) as [FL32 FL36].
  pose proof (L_ssep _ _ _ _ _ _ _ E1) as SSEP.
  (* the harness's write of exp / exp_n keeps the core and gives the comparison source over the data *)
  assert (AFTER9 : forall m2 r, r = mset_es z r0 (MWhole (map (fun b => bv_unsigned b) rest) 0) ->
             munch [(bv_unsigned fp + 856, bv_unsigned fp + 872)] m1 m2 -> wmono psegs m1 m2 -> mem_inv psegs m2 ->
             rw_cells psegs m2 (bv_unsigned fp + 856) [C8 (wz P); C8 (wz N)] ->
             hm c s00 m00 sp0 tp lo pl P N rest sv r s1 m2).
  { intros m2 r -> MU WM MI CW.
    assert (HB2 : hb env frame client c s00 m00 sp0 tp lo pl P N rest sv (rown r0) s1 m2).
    { eapply (hb_write addr env frame client LAWS); [exact HB1| exact MU| exact WM| exact MI| lia| lia| lia| lia| lia| exact LEN|].
      constructor; [cbn [fst snd]; lia| constructor]. }
    split; [rewrite ROE; exact HB2|].
    split.
    { apply RCE. eapply RCX; [exact RC0| exact MU| exact WM| exact MI|].
      unfold apart_iv. constructor; [| constructor].
      constructor; [cbn [fst snd]; unfold RT_ES; lia|].
      eapply Forall_impl; [| exact SSEP]. intros [l h]; cbn [fst snd]; lia. }
    split.
    { cbn [m_es mset_es es_rel]. rewrite LD. split; [|split; [|split; [|split]]].
      - change [C8 (wz P); C8 (wz N); C8 (wz 0); C4 (wz (-1))] with ([C8 (wz P); C8 (wz N)] ++ [C8 (wz 0); C4 (wz (-1))]).
        eapply rwc_join;
          [ eapply rwc_eq; [exact CW| lia]
          | eapply rw_cells_transport; [exact C1b| exact MU| exact WM| cbn [cells_size csize]; apply dj1; lia]
          | cbn [cells_size csize]; lia].
      - eapply rw_cells_transport; [exact C2| exact MU| exact WM| cbn [cells_size csize]; apply dj1; lia].
      - lia.
      - exact HP.
      - lia. }
    split; [cbn [m_es mset_es es_whole]; reflexivity|].
    split; [apply run_cb; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HB2)))))))|].
    cbn [m_iin mset_es]. exact II0. }
  destruct fuel as [|f].
  { apply (implM_ebind e MON). cbn [mmem_loop]. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. }
  destruct (Z.eq_dec N 0) as [N0|NP].
  - (* no data: no loop step; the closing step *)
    revert LD. subst N. intros LD.
    destruct (dstep_slot m1 (bv_unsigned sp0 - 992) pl 0 PC1 POK) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & _ & NDR).
    pose proof U_rt_entry_mem.lm_w9z_proof as W9Z. unfold U_rt_entry_mem.lm_w9z_stmt in W9Z.
    eapply implM_evt.
    { apply (W9Z (wz U_rt_entry_mem.lm_ret_ri) fp gp tp t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b s2 s5 s6 s7 s8
               s9 s10 s11 t3b t4b t5b t6b (wz 0) (wz (rlen (@nil Z))) Fb fcb m1 P (Z.of_nat (p_nd pl))
               (st_out (nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
      - lia.
      - lia.
      - eapply rwc_eq; [exact C1a| lia].
      - rewrite HFP. exact FL36.
      - rewrite HFP. replace (bv_unsigned sp0 - 992 + 64) with (bv_unsigned sp0 - 992 + 56 + 24 * (Z.of_nat 0 mod Z.of_nat (p_nd pl)) + 8)
          by (change (Z.of_nat 0) with 0; rewrite Z.mod_0_l by lia; lia).
        eapply slot_out. exact SLOT0.
      - lia.
      - lia.
      - lia.
      - exact (L_mi _ _ _ _ _ _ _ E1). }
    intros ms2 (a5c & m2 & -> & CW & MU & WM & MI).
    pose proof (AFTER9 m2 _ eq_refl MU WM MI ltac:(exact CW)) as HM2.
    apply (implM_ebind e MON). cbn [mmem_loop]. rewrite LD. rewrite (Z.ltb_irrefl 0). cbv beta iota.
    apply (implM_eret e MON). apply evt_done. cbv beta iota.
    eapply mem_close; [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact HS| lia| exact HP| lia| exact LEN| exact HN32|
                       exact SOUT0| lia| exact POK| exact IFL| cbn [m_is m_es mset_es es_off]; exact IO0|
                       cbn [m_ds mset_es]; lia| exact HM2| exact FRM1].
  - (* data: the first step, then the loop *)
    destruct (dstep_slot m1 (bv_unsigned sp0 - 992) pl 0 PC1 POK) as (SLOT0 & (SIN0 & SOUT0 & SFL0) & SF50 & NDR).
    set (st0 := nth (Nat.modulo 0 (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)) in *.
    pose proof U_rt_entry_mem.lm_w9l_proof as W9L. unfold U_rt_entry_mem.lm_w9l_stmt in W9L.
    eapply implM_evt.
    { apply (W9L (wz U_rt_entry_mem.lm_ret_ri) fp gp tp t0b t1b t2b a0b a1b a2b a3b a4b a5b a6b a7b s2 s5 s6 s7 s8
               s9 s10 s11 t3b t4b t5b t6b (wz 0) (wz (rlen (@nil Z))) Fb fcb m1 N P (Z.of_nat (p_nd pl))
               (Z.b2z (p_finlast pl)) (st_in st0) (st_out st0) (st_flush st0)).
      all: first [lia| (destruct (p_finlast pl); cbn; lia)| idtac].
      - eapply rwc_eq; [exact C1a| lia].
      - rewrite HFP. exact FL32.
      - rewrite HFP. replace (bv_unsigned sp0 - 992 + 56) with (bv_unsigned sp0 - 992 + 56 + 24 * (Z.of_nat 0 mod Z.of_nat (p_nd pl)))
          by (change (Z.of_nat 0) with 0; rewrite Z.mod_0_l by lia; lia). exact SLOT0.
      - exact (L_mi _ _ _ _ _ _ _ E1). }
    intros ms2 (a5c & m2 & -> & CW & MU & WM & MI).
    pose proof (AFTER9 m2 _ eq_refl MU WM MI ltac:(exact CW)) as HM2.
    apply (implM_ebind e MON). cbn [mmem_loop]. rewrite LD.
    destruct (Z.ltb_spec 0 N) as [_|NN]; [| lia].
    assert (EST : dstep pl 0 = st0) by reflexivity. rewrite EST.
    set (piece := Z.min (N - 0) (st_in st0)).
    assert (PCR : 1 <= piece <= N) by (unfold piece; lia).
    assert (EFL : U_rt_entry_mem.lm_flush (Z.b2z (p_finlast pl)) N 0 (st_in st0) (st_flush st0)
                  = (if p_finlast pl && (0 + piece =? N) then RZ_FINISH else st_flush st0)).
    { unfold U_rt_entry_mem.lm_flush, U_rt_entry_mem.lm_piece. rewrite flast_b2z. fold piece.
      rewrite (Z.add_comm piece 0). reflexivity. }
    assert (EPC : U_rt_entry_mem.lm_piece N 0 (st_in st0) = piece) by reflexivity.
    rewrite EFL, EPC.
    set (fl := if p_finlast pl && (0 + piece =? N) then RZ_FINISH else st_flush st0) in *.
    assert (FLR : 0 <= fl <= 5) by (unfold fl; destruct (p_finlast pl && (0 + piece =? N)); unfold RZ_FINISH; lia).
    assert (LP : rlen (firstn (Z.to_nat piece) (skipn (Z.to_nat 0) (map (fun b => bv_unsigned b) rest))) = piece).
    { apply rlen_piece; [lia| lia| rewrite LD; lia]. }
    destruct HM2 as (HB2 & RC2 & ES2 & EW2 & J2 & II2).
    pose proof HB2 as (E2 & FR2 & PC2 & CU2 & DA2 & CL2 & SV2 & ST2).
    apply (implM_ebind e MON). eapply implM_mono.
    { apply (DEFSTEP [] pl f (mset_es z r0 (MWhole (map (fun b => bv_unsigned b) rest) 0))
               (bv_unsigned sp0 - 992 + 592) (bv_unsigned sp0 - 992 + 8) P (P + 0) (map (fun b => bv_unsigned b) rest)
               (firstn (Z.to_nat piece) (skipn (Z.to_nat 0) (map (fun b => bv_unsigned b) rest))) fl (st_out st0)).
      - eapply call_env; [exact LAWS| exact E2| lia].
      - rewrite HFP. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite LP; reflexivity|].
        split; [reflexivity|]. split; [reflexivity|].
        split; [exact RC2|]. split; [exact ES2|]. split; [exact EW2|]. split; [exact PC2|]. split; [exact POK|].
        split; [rewrite zbytes_map; apply bytes_of_roc; exact DA2|].
        split; [apply bytes_rng|].
        split; [rewrite LD; eapply L_cmono; [exact CL2| lia]|].
        split; [rewrite skipn_map, firstn_map; replace (P + 0) with (P + Z.of_nat (Z.to_nat 0)) by lia;
                apply piece_bytes; [exact DA2| lia]|].
        split; [rewrite skipn_map, firstn_map; apply bytes_rng|].
        split; [lia|]. split; [rewrite LP, LD; lia|].
        split; [lia|]. split; [lia|]. split; [pose proof (HS HDeflateStep); rewrite LD; lia|].
        split; [unfold RT_RUN; lia|]. split; [lia|]. split; [right; lia|].
        split; [lia|]. split; [rewrite LP; lia|]. split; [exact FLR|].
        split; [unfold RT_PIECE_MAX in *; lia|]. split; [rewrite LP; unfold piece, RT_PIECE_MAX in *; lia|].
        split; [cbn [m_is m_es mset_es es_off]; exact IO0|]. split; [cbn [m_ds mset_es]; lia|].
        split; [exact II2|].
        split; [exact J2| split; [eapply L_cown; [exact ENV0| lia| unfold RT_RUN; lia]|
                split; [lia| split; [apply r8_of_sp; exact AL| exact IFL]]]].
      - pose proof (HS HDeflateStep). lia.
      - exact FAL.
      - exact FRM1. }
    intros [go r'] s3 ms3 POST.
    destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5d & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                      & m3 & -> & FRM3 & ENV3 & FRAME3 & KEEP3 & (RC3 & ES3 & EW3 & IO3 & DT3 & II3 & J3)).
    cbn [snd app] in RC3, ES3, EW3, IO3, DT3, ENV3.
    assert (HB3 : hb env frame client c s00 m00 sp0 tp lo pl P N rest sv (rown r') s3 m3).
    { eapply hb_run_call; [exact HB2| exact ENV0| exact FRAME3| exact ENV3| lia| lia| lia| lia| lia| exact LEN| exact J3]. }
    rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_ds; first [lia| reflexivity]).
    cbv beta iota.
    rewrite Z.add_0_l, Z.add_0_r.
    change (false || (fl =? RZ_FINISH)) with (false || (fl =? 4)).
    eapply (mem_loop f _ c s00 m00 sp0 gp tp lo pl P N rest sv s9 s10 s11 r' 0%nat false fl piece);
      [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact SPB| exact HS| exact POK| exact DFL| exact IFL| exact HPN|
       exact HP|
       exact LEN| exact HN32|
       | exact FRM3| lia| cbn; lia| lia| exact IO3| lia|].
    { split; [exact HB3|]. split; [exact RC3|]. split; [exact ES3|]. split; [exact EW3|]. split; [exact J3| exact II3]. }
    (* the loop's exit: OFF = N *)
    intros r4 K4 fin4 FL4 s4' m4 t0d t1d t2d a0d a1d a2d a3d a4d a5e a6d a7d t3d t4d t5d t6d Fd fcd HM4 FRM4 HK4 HFL4
      HIO4 HDT4.
    cbv beta iota.
    destruct (fin4 || (FL4 =? 4)) eqn:EF.
    + (* Z_FINISH sent: W10s, on to stream_done *)
      pose proof U_rt_entry_mem.lm_w10s_proof as W10S. unfold U_rt_entry_mem.lm_w10s_stmt in W10S.
      eapply implM_evt.
      { apply (W10S (wz U_rt_entry_mem.lm_ret_ds) fp gp tp t0d t1d t2d a0d a1d a2d a3d a4d a5e a6d a7d s9 s10 s11
                 t3d t4d t5d t6d Fd fcd m4 N P (Z.of_nat K4) (Z.b2z fin4) FL4);
          first [lia| (destruct fin4; cbn; lia)| (rewrite s6_b2z, EF; reflexivity)]. }
      intros ms5 ->.
      cbv beta iota. apply (implM_ebind e MON). apply (implM_eret e MON). apply evt_done. cbv beta.
      eapply mem_sd; [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact HS| exact HPN| exact HP| lia| exact LEN|
                      exact HM4| exact FRM4].
    + (* no Z_FINISH yet: W10f, the closing step *)
      apply orb_false_iff in EF. destruct EF as [EF1 EF2]. subst fin4. apply Z.eqb_neq in EF2.
      destruct HM4 as (HB4 & RC4 & ES4 & EW4 & J4).
      pose proof HB4 as (E4 & FR4 & PC4 & CU4 & DA4 & CL4 & SV4 & ST4).
      destruct (dstep_slot m4 (bv_unsigned sp0 - 992) pl (S K4) PC4 POK) as (SLOT4 & (SIN4 & SOUT4 & SFL4) & _ & NDR4).
      destruct (plan_flags m4 (bv_unsigned sp0 - 992) pl PC4) as [_ FL36'].
      pose proof U_rt_entry_mem.lm_w10f_proof as W10F. unfold U_rt_entry_mem.lm_w10f_stmt in W10F.
      eapply implM_evt.
      { apply (W10F (wz U_rt_entry_mem.lm_ret_ds) fp gp tp t0d t1d t2d a0d a1d a2d a3d a4d a5e a6d a7d s9 s10 s11
                 t3d t4d t5d t6d Fd fcd m4 N P (Z.of_nat K4) FL4 (Z.of_nat (p_nd pl))
                 (st_out (nth (Nat.modulo (S K4) (p_nd pl)) (p_d pl) (mkStep 1 1 RZ_NO_FLUSH)))).
        all: first [lia| idtac].
        - rewrite HFP. exact FL36'.
        - rewrite HFP. replace (bv_unsigned sp0 - 992 + 8 + 24 * ((Z.of_nat K4 + 1) mod Z.of_nat (p_nd pl)) + 56)
            with (bv_unsigned sp0 - 992 + 56 + 24 * (Z.of_nat (S K4) mod Z.of_nat (p_nd pl)) + 8)
            by (rewrite Nat2Z.inj_succ, <- Z.add_1_r; lia).
          eapply slot_out. exact SLOT4. }
      intros ms5 (a5f & ->).
      cbv beta iota.
      eapply mem_close; [exact ENV0| exact AL| exact L0| exact L1| exact L2| exact HS| exact HPN| exact HP| lia| exact LEN|
                         exact HN32|
                         exact SOUT4| reflexivity| exact POK| exact IFL| exact HIO4| exact HDT4| | exact FRM4].
      split; [exact HB4|]. split; [exact RC4|]. split; [exact ES4|]. split; [exact EW4| exact J4].
Qed.

End Mem2.
