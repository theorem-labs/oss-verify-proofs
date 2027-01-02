(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessCase1F — case 1's cell fill on gzio_fuzzer's PATCHED ASan+UBSan harness (the both image):
    __asan_memset, __asan_memcpy and the NUL store into the VLA, between the poison and gzputs

    [c1_fill], in continuation form: from __asan_memset's entry (the cell [A, A + S) addressable after the poison, the
    VLA's base in its cell) the memset ([MSET]: zeros), the memcpy ([MCPY]: the input's first [len] bytes) and the NUL
    (GzBH/HarnessCase1W's [c1_nul_call], its UBSan pointer check walked there) run to gzputs' entry; the continuation
    gets the cell's bytes (the copy, zeros, the NUL), the cell writable, the runtime at the same state [Σ1] with its
    stack facts, and every byte of client memory at V kept outside the cell.  The both image's registers: s2 the
    fake frame's shadow, s5 the VLA's base (then S - 1), s6 its data, s9 the saved sp, s10 the size; the handle [hd]
    is the frame's cell at sp1 + 72.  Split from GzBH/HarnessCase1 for the build time. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessDefsP HarnessWalkS HarnessVlaK HarnessCase1W.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The cell's bytes after the fill: patch 03's zeros ([m3a]), the copy over its first [len] bytes ([m3b]: the rest
    of the cell is client memory at V and kept), the NUL at its last byte ([m3c]). *)
Lemma fill_bytesA : forall (m3a m3b m3c : mem) (A S len : Z) (cpyb : list byte) (L : list (Z * Z))
    (Fr : list (Z * nat)) (V : Z),
  0 <= len <= S - 1 -> Z.of_nat (length cpyb) = len ->
  bytes_at bsegs m3a A (repeat (Z_to_bv 8 0) (Z.to_nat S)) ->
  rt_pres_ex L Fr V A len m3a m3b -> (forall x, A <= x < A + S -> aclient L Fr V x) ->
  bytes_at bsegs m3b A cpyb ->
  munch [(A + S - 1, A + S)] m3b m3c -> bytes_at bsegs m3c (A + S - 1) [Z_to_bv 8 0] ->
  bytes_at bsegs m3c A (cpyb ++ repeat (Z_to_bv 8 0) (Z.to_nat (S - 1 - len)) ++ [Z_to_bv 8 0]).
Proof.
  intros m3a m3b m3c A S len cpyb L Fr V HL LC Za RPX CL Zb MU Zc.
  pose proof (bytes_at_bound bsegs m3a A _ Za) as (B0 & B1). rewrite repeat_length in B1.
  apply bytes_at_app. split.
  - apply (bytes_at_agree bsegs m3b m3c A _ Zb). intros x Hx. apply MU. cbn [outside]. split; [lia | exact I].
  - apply bytes_at_app. rewrite repeat_length. split.
    + replace (Z.to_nat S) with (Z.to_nat len + Z.to_nat (S - 1 - len) + 1)%nat in Za by lia.
      rewrite !repeat_app in Za. apply bytes_at_app in Za as [Za1 _]. apply bytes_at_app in Za1 as [_ Zm].
      rewrite repeat_length in Zm.
      replace (A + Z.of_nat (Z.to_nat len)) with (A + Z.of_nat (length cpyb)) in Zm by lia.
      apply (bytes_at_agree bsegs m3a m3c _ _ Zm). intros x Hx. rewrite repeat_length in Hx.
      rewrite (MU x) by (cbn [outside]; split; [lia | exact I]).
      apply RPX; [apply CL; lia | lia].
    + replace (A + Z.of_nat (length cpyb) + Z.of_nat (Z.to_nat (S - 1 - len))) with (A + S - 1) by lia. exact Zc.
Qed.

Section Fill1.
Context {St : Type}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.

Lemma c1_fill : forall {B : Type} (act : @M St B) (s : St) (Q : B -> St -> config -> Prop)
    (Σ1 : rts RT) (PMc : Model -> Prop) (mo : Model) (c3 : config)
    (sp1 usp f lo S dq rlen len k p n : Z) (cpy : list Z) (hd w8 : word) (j0 j16 j1 jv : list byte) (m3 : mem)
    (gp tp t0 t1 t2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  fdfs_only PMc -> mat_stable PMc ->
  1 <= S <= 16 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= lo -> lo + 0x30000 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  rt_sp0 RT Σ1 - STACK_WIN <= lo -> vla_R S = 32 ->
  (* the copy: the first [len] bytes of the input left at [dq], in a live chunk *)
  len = (if S <=? rlen then S - 1 else rlen) -> 0 <= rlen < 2 ^ 31 -> 0 <= len <= S - 1 ->
  Z.of_nat (length cpy) = len -> 0 < dq -> dq + len <= lo ->
  In (p, n) (rt_live RT Σ1) -> p <= dq -> dq + len <= p + n -> bytes_at bsegs m3 dq (gz_bytes cpy) ->
  (* the memory at the memset's entry *)
  ART RT Σ1 m3 -> mem_inv bsegs m3 -> stk bsegs m3 lo (sp1 - 160 - vla_R S) ->
  rw_cells bsegs m3 (sp1 - 160 - vla_R S) [CB (Z.to_nat (vla_R S + 64)) jv] ->
  hframe m3 sp1 f hd w8 j0 j16 j1 ->
  (forall mm, ART RT Σ1 mm -> acc bsegs mm (sp1 - 128 - vla_R S) S) ->
  ASTA RT Σ1 (pin PMc mo)
    (eq (entry_st (wz C1_RA2) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 - 128 - vla_R S))
           (wz 0) (wz S) a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (sp1 - 160 - vla_R S))
           (wz (sp1 - 128 - vla_R S)) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v t3 t4 t5 t6 F fc e_asan_memset m3))
    c3 ->
  (forall (m3c : mem) (c7 : config) (x2 w0 w1 w2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word) (F6 : bvmap 5 word),
     (forall x : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) (sp1 - 160 - vla_R S) (bv_unsigned x) ->
        ~ (sp1 - 128 - vla_R S <= bv_unsigned x < sp1 - 128 - vla_R S + S) -> m3c x = m3 x) ->
     wmono bsegs m3 m3c -> mem_inv bsegs m3c -> ART RT Σ1 m3c -> stk bsegs m3c lo (sp1 - 160 - vla_R S) ->
     stk bsegs m3c (sp1 - 160 - vla_R S) (sp1 - 96) ->
     bytes_at bsegs m3c (sp1 - 128 - vla_R S) (gz_bytes (cpy ++ repeat 0 (Z.to_nat (S - 1 - len)) ++ [0])) ->
     wr_at bsegs m3c (sp1 - 128 - vla_R S) S ->
     ASTA RT Σ1 (pin PMc mo)
       (eq (entry_st (wz C1_RA4) (wz (sp1 - 160 - vla_R S)) gp tp w0 w1 w2 (wz usp) (wz sp1) hd
              (wz (sp1 - 128 - vla_R S)) x2 e3 e4 e5 e6 e7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (S - 1))
              (wz (sp1 - 128 - vla_R S)) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v w3 w4 w5 w6 F6 fc
              HW_GZPUTS m3c)) c7 ->
     implMA bsegs node nstep obsF act s Q c7) ->
  implMA bsegs node nstep obsF act s Q c3.
Proof.
  intros until fc. intros FDO MST HS S32 LOS LOV SPH LOW RBS EL RR LR LC DQ0 DQL INL P1 P2 DCPY AR3 MI3 STK3 VL3 HF ACC3
    HA3 K.
  set (V := sp1 - 160 - vla_R S) in *. set (A := sp1 - 128 - vla_R S) in *.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (CLc : forall x, A <= x < A + S -> aclient (rt_live RT Σ1) (rt_frames RT Σ1) V x)
    by (intros x Hx; left; unfold USTACK_TOP; lia).
  (* the VLA's three parts at the memset's entry: below the cell, the cell, above it *)
  pose proof (rw_cells_split_CB bsegs m3 V [] (Z.to_nat (vla_R S + 64)) jv [] [32%nat; Z.to_nat S; Z.to_nat (64 - S)] VL3
                ltac:(cbn [sum_nat]; lia)) as VS3.
  cbn [app mk_CB_cells] in VS3.
  lazymatch type of VS3 with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
    pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS3) as [Vlo Vbc];
    pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [Vd Vhi] end.
  cbn [cells_size csize Nat.add] in Vd, Vhi. replace (V + Z.of_nat 32) with A in Vd, Vhi by lia.
  replace (A + Z.of_nat (Z.to_nat S + 0)) with (A + S) in Vhi by lia.
  assert (WR3 : wr_at bsegs m3 A S) by (apply (rw_cells_wr_at bsegs m3 A _ S Vd); cbn [cells_size csize]; lia).
  assert (COKK : forall mm, stk bsegs mm lo V -> call_ok RT Σ1 mm (wz V) lo).
  { intros mm Smm. unfold call_ok. rewrite EVu. unfold RT_STACK, USTACK_TOP, STACK_WIN in *.
    split; [exact Smm |]. split; [exact LOW |]. split; [lia |]. split; [lia |]. Z.div_mod_to_equations. lia. }
  assert (RNG : forall x m', 0 <= m' -> A <= x -> x + m' <= A + S -> rng_class RT Σ1 x m').
  { intros x m' H0 H1 H2. right; right; left. unfold STACK_WIN, USTACK_TOP in *. lia. }
  (* the memset, by its contract *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo c3 HA3).
  2: { destruct (asta_unpin RT Σ1 PMc mo _ c3 HA3) as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { refine (MSET Σ1 (pin PMc mo) (wz C1_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6
              a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz V) (wz A) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S)
              s11v t3 t4 t5 t6 F fc m3 A S (Z_to_bv 8 0) lo (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST)
              eq_refl eq_refl eq_refl ltac:(lia) ltac:(lia) _ AR3 MI3 (COKK m3 STK3)).
    split; [intros _; split; [exact (ACC3 m3 AR3) | apply RNG; lia] |].
    split; [intros i Hi; rewrite EVu; apply CLc; lia | exact WR3]. }
  { intros c0 E. exact E. }
  intros c4 HA4.
  eexists Σ1, _. split; [exact HA4 |].
  (* __asan_memcpy's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo _
            (fun ms => exists m3a : mem,
                 rt_after RT Σ1 (bv_unsigned (wz V)) lo m3 m3a
                 /\ rt_pres_ex (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz V)) A S m3 m3a
                 /\ bytes_at bsegs m3a A (repeat (Z_to_bv 8 0) (Z.to_nat S))
                 /\ (exists (u0 u1 u2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F5 : bvmap 5 word),
                       ms = entry_st (wz C1_RA3) (wz V) gp tp u0 u1 u2 (wz usp) (wz sp1) (wz A) (wz dq) (wz len)
                              b3 b4 b5 b6 b7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (S - 1)) (wz A)
                              (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v u3 u4 u5 u6 F5 fc e_asan_memcpy m3a)));
    [exact MST | exact HA4 | |].
  { intros ms (m3a & RET & RAF3a & RPX3a & Z3a).
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F5 & ->).
    rewrite (ret_pc_even C1_RA2) by (unfold C1_RA2; lia).
    eapply evt_mono; [eapply (c1_memcpy sp1 usp V A S rlen dq); lia |].
    intros ms' <-. exists m3a. split; [exact RAF3a |]. split; [exact RPX3a |]. split; [exact Z3a |].
    exists u0, u1, u2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F5. rewrite EL. reflexivity. }
  intros c5 HA5.
  destruct (ASTA_unpack RT Σ1 _ _ c5 HA5) as (ms5 & (m3a & RAF3a & RPX3a & Z3a & (u0 & u1 & u2 & b3 & b4 & b5 & b6 & b7
              & u3 & u4 & u5 & u6 & F5 & ->)) & HA5'). clear HA5.
  pose proof RAF3a as (AR3a & MI3a & WM3a & ST3a). rewrite EVu in ST3a.
  (* the copy's source: the input, client memory at V in a live chunk, kept by the memset *)
  assert (LGB : Z.of_nat (length (gz_bytes cpy)) = len) by (unfold gz_bytes; rewrite length_map; exact LC).
  assert (DCPYa : bytes_at bsegs m3a dq (gz_bytes cpy)).
  { apply (bytes_at_agree bsegs m3 m3a dq _ DCPY). intros x Hx. rewrite LGB in Hx.
    apply RPX3a; [rewrite EVu; right; right; left; exists p, n; split; [exact INL | lia] | lia]. }
  assert (CS : checked_src RT Σ1 m3a (wz V) lo dq (Z.of_nat (length (gz_bytes cpy)))).
  { rewrite LGB. split; [| left; lia]. intros Lp.
    destruct (af_acc_live RT AF Σ1 m3a p n AR3a INL) as [_ AC].
    split; [apply (acc_sub bsegs m3a p n dq len AC); lia | left; exists p, n; split; [exact INL | lia]]. }
  assert (CD : checked_dst RT Σ1 m3a (wz V) A (Z.of_nat (length (gz_bytes cpy)))).
  { rewrite LGB.
    split; [intros _; split; [apply (acc_sub bsegs m3a A S A len (ACC3 m3a AR3a)); lia | apply RNG; lia] |].
    split; [intros i Hi; rewrite EVu; apply CLc; lia |].
    destruct WR3 as (H0 & H1 & H). split; [lia |]. split; [lia |]. intros i Hi. apply WM3a, H. lia. }
  assert (LEQ : wz len = Z_to_bv 64 (Z.of_nat (length (gz_bytes cpy)))) by (rewrite LGB; reflexivity).
  (* the memcpy, by its contract *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo c5 HA5').
  2: { destruct (asta_unpin RT Σ1 PMc mo _ c5 HA5') as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (MCPY Σ1 (pin PMc mo) (wz C1_RA3) (wz V) gp tp u0 u1 u2 (wz usp) (wz sp1) (wz A) (wz dq) (wz len)
             b3 b4 b5 b6 b7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (S - 1)) (wz A) (wz JT_P) (wz dq)
             (wz (sp1 - 96)) (wz S) s11v u3 u4 u5 u6 F5 fc m3a A dq (gz_bytes cpy) lo
             (pin_fdfs_only PMc _ FDO) (pin_mat_stable PMc _ MST) eq_refl eq_refl LEQ ltac:(lia) ltac:(lia)
             ltac:(rewrite LGB; lia) DCPYa CS CD ltac:(rewrite LGB; lia) AR3a MI3a (COKK m3a ST3a)). }
  { intros c0 E. exact E. }
  intros c6 HA6.
  eexists Σ1, _. split; [exact HA6 |].
  (* the NUL, then gzputs' entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo _
            (fun ms => exists m3b m3c : mem,
                 rt_after RT Σ1 (bv_unsigned (wz V)) lo m3a m3b
                 /\ rt_pres_ex (rt_live RT Σ1) (rt_frames RT Σ1) (bv_unsigned (wz V)) A
                      (Z.of_nat (length (gz_bytes cpy))) m3a m3b
                 /\ bytes_at bsegs m3b A (gz_bytes cpy)
                 /\ (exists (x2 w0 w1 w2 e3 e4 e5 e6 e7 w3 w4 w5 w6 : word) (F6 : bvmap 5 word),
                       ms = entry_st (wz C1_RA4) (wz V) gp tp w0 w1 w2 (wz usp) (wz sp1) hd (wz A) x2
                              e3 e4 e5 e6 e7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (S - 1)) (wz A)
                              (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz S) s11v w3 w4 w5 w6 F6 fc HW_GZPUTS m3c)
                 /\ munch [(A + S - 1, A + S)] m3b m3c /\ wmono bsegs m3b m3c /\ mem_inv bsegs m3c
                 /\ rw_cells bsegs m3c (A + S - 1) [C1 (Z_to_bv 8 0)])); [exact MST | exact HA6 | |].
  { intros ms (m3b & RET & RAF3b & RPX3b & Z3b).
    destruct RET as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F6 & ->).
    rewrite (ret_pc_even C1_RA3) by (unfold C1_RA3; lia).
    pose proof RAF3b as (AR3b & MI3b & WM3b & ST3b).
    assert (HFb : hframe m3b sp1 f hd w8 j0 j16 j1).
    { unfold hframe in HF |- *. apply (rw_cells_agree_nw bsegs m3 m3b sp1 _ HF). intros x Hx.
      cbn [cells_size csize Nat.add] in Hx.
      rewrite (RPX3b x) by (rewrite ?EVu, ?LGB; first [left; unfold USTACK_TOP; lia | lia]).
      apply RPX3a; [rewrite EVu; left; unfold USTACK_TOP; lia | lia]. }
    destruct (ACC3 m3b AR3b (S - 1) ltac:(lia)) as (bsh & SHB0 & SHOK).
    replace (A + (S - 1)) with (A + S - 1) in SHB0, SHOK by lia.
    assert (BYZ : bytes_at bsegs m3b (A + S - 1) [Z_to_bv 8 0]).
    { pose proof Z3a as Z3a'.
      replace (Z.to_nat S) with (Z.to_nat (S - 1) + 1)%nat in Z3a' by lia. rewrite repeat_app in Z3a'.
      apply bytes_at_app in Z3a'. destruct Z3a' as [_ Z3l]. rewrite repeat_length in Z3l. cbn [repeat] in Z3l.
      replace (A + Z.of_nat (Z.to_nat (S - 1))) with (A + S - 1) in Z3l by lia.
      apply (bytes_at_agree bsegs m3a m3b (A + S - 1) _ Z3l). intros x Hx. cbn [length] in Hx.
      apply RPX3b; [rewrite EVu; apply CLc; lia | rewrite LGB; lia]. }
    assert (BZ : rw_cells bsegs m3b (A + S - 1) [C1 (Z_to_bv 8 0)]).
    { split; [unfold cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split | exact BYZ] |].
      cbn [cells_size csize Nat.add]. destruct WR3 as (H0 & H1 & H). split; [lia |]. split; [lia |].
      intros i Hi. apply WM3b, WM3a. replace (A + S - 1 + i) with (A + (S - 1 + i)) by lia. apply H. lia. }
    eapply evt_mono; [eapply (c1_nul_call sp1 usp f V A S hd w8 j0 j16 j1 bsh (Z_to_bv 8 0)); [exact HFb | exact MI3b
      | lia | lia | lia | lia | lia | exact SHB0 | exact SHOK | exact BZ] |].
    intros ms' (m3c & x2 & -> & MUc & WMc & MIc & BZc & _). exists m3b, m3c.
    split; [exact RAF3b |]. split; [exact RPX3b |]. split; [exact Z3b |].
    split; [exists x2, w0, w1, w2, e3, e4, e5, e6, e7, w3, w4, w5, w6, F6; reflexivity |].
    split; [exact MUc |]. split; [exact WMc |]. split; [exact MIc | exact BZc]. }
  intros c7 HA7.
  destruct (ASTA_unpack RT Σ1 _ _ c7 HA7) as (ms7 & (m3b & m3c & RAF3b & RPX3b & Z3b & (x2 & w0 & w1 & w2 & e3 & e4
              & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F6 & ->) & MUc & WMc & MIc & BZc) & HA7'). clear HA7.
  pose proof RAF3b as (AR3b & MI3b & WM3b & ST3b). rewrite EVu in ST3b.
  (* the facts at gzputs' entry *)
  assert (FL : forall x : word, aclient (rt_live RT Σ1) (rt_frames RT Σ1) V (bv_unsigned x) ->
                 ~ (A <= bv_unsigned x < A + S) -> m3c x = m3 x).
  { intros x Hc Hx. rewrite (MUc x) by (cbn [outside]; split; [lia | exact I]).
    rewrite (RPX3b x) by (rewrite ?EVu, ?LGB; first [exact Hc | lia]).
    apply RPX3a; [rewrite EVu; exact Hc | lia]. }
  assert (WMf : wmono bsegs m3 m3c) by exact (wmono_trans bsegs _ _ _ (wmono_trans bsegs _ _ _ WM3a WM3b) WMc).
  assert (ARc : ART RT Σ1 m3c).
  { apply (ART_of_munch RT AF Σ1 m3b m3c [(A + S - 1, A + S)] lo AR3b); [exact LOW | exact MUc | exact WMc |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (STc : stk bsegs m3c lo V).
  { apply (stk_transport_disjoint bsegs _ m3b m3c lo V ST3b MUc WMc). cbn [disjoint_from]. split; [lia | exact I]. }
  assert (BYC : bytes_at bsegs m3c A (gz_bytes (cpy ++ repeat 0 (Z.to_nat (S - 1 - len)) ++ [0]))).
  { unfold gz_bytes. rewrite !map_app, map_repeat. cbn [map]. fold (gz_bytes cpy).
    apply (fill_bytesA m3a m3b m3c A S len (gz_bytes cpy) (rt_live RT Σ1) (rt_frames RT Σ1) V); try assumption.
    - rewrite EVu in RPX3b. rewrite LGB in RPX3b. exact RPX3b.
    - exact (rw_cells_bytes_at bsegs m3c _ _ BZc). }
  assert (WRc : wr_at bsegs m3c A S).
  { destruct WR3 as (H0 & H1 & H). split; [lia |]. split; [lia |]. intros i Hi. apply WMf, H. exact Hi. }
  assert (SVc : stk bsegs m3c V (sp1 - 96)).
  { pose proof (rw_cells_agree_nw bsegs m3 m3c V _ Vlo ltac:(intros x Hx; apply FL; cbn [cells_size csize Nat.add] in Hx;
                  [rewrite ?EVu; left; unfold USTACK_TOP; lia | lia])) as Vlo'.
    pose proof (rw_cells_agree_nw bsegs m3 m3c (A + S) _ Vhi ltac:(intros x Hx; apply FL;
                  cbn [cells_size csize Nat.add] in Hx; [left; unfold USTACK_TOP; lia | lia])) as Vhi'.
    assert (UC : u8arr bsegs m3c A (gz_bytes (cpy ++ repeat 0 (Z.to_nat (S - 1 - len)) ++ [0]))).
    { split; [exact BYC |]. unfold gz_bytes. rewrite length_map, !length_app, repeat_length. cbn [length].
      replace (Z.of_nat (length cpy + (Z.to_nat (S - 1 - len) + 1))) with S by lia. exact WRc. }
    pose proof (stk_of_rw_cells bsegs m3c _ _ (rw_cells_of_u8arr bsegs m3c A _ UC)) as KD.
    pose proof (stk_of_rw_cells bsegs m3c _ _ Vlo') as KL. pose proof (stk_of_rw_cells bsegs m3c _ _ Vhi') as KH.
    cbn [cells_size csize Nat.add] in KL, KH, KD. unfold gz_bytes in KD. rewrite length_map, !length_app, repeat_length in KD.
    rewrite Nat.add_0_r in KD. rewrite Nat.add_0_r in KH.
    cbn [length] in KD.
    apply (stk_merge bsegs m3c _ A _); [replace A with (V + Z.of_nat 32) by lia; exact KL | | lia].
    apply (stk_merge bsegs m3c _ (A + S) _); [| | lia].
    - replace (A + S) with (A + Z.of_nat (length cpy + (Z.to_nat (S - 1 - len) + 1))) by lia. exact KD.
    - replace (sp1 - 96) with (A + S + Z.of_nat (Z.to_nat (64 - S))) by lia. exact KH. }
  exact (K m3c c7 x2 w0 w1 w2 e3 e4 e5 e6 e7 w3 w4 w5 w6 F6 FL WMf MIc ARc STc SVc BYC WRc HA7').
Qed.

End Fill1.
