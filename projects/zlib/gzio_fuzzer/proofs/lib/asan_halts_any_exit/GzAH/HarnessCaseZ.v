(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCaseZ — the switch's cases 22-25 on gzio_fuzzer's PATCHED ASan harness: zlibVersion, zlibCompileFlags, get_crc_table, zError

    [HarnessDefsP.case_stmtA] for the four cases that call none of the gz layer ([calls_of] is []): the model's
    operation is [ret (file, false)], and the machine runs one leaf call and jumps to the join.
    - [hw_skipA]: the world at the join, from the world at the case, with the operation's bytes consumed and one
      more operation done.
    - Cases 22 zlibVersion (0x98b24), 23 zlibCompileFlags (0x98b30) and 24 get_crc_table (0x9958c): leaf functions
      without a frame, so the memory and the runtime state do not change ([leaf_joinA]).
    - Case 25 (zError, whose frame write needs the env laws) is GzAH/HarnessCaseZE.
    - One section hypothesis beside the instance's: [L_csub] (plain projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro's law). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzA Require Import KitA ImplMA GzContractsA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzAH Require Import HarnessA HarnessProP HarnessDefsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

Section CaseZ.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable cr_of : gz_fn -> Z.
Variable hpot : option G -> Z.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** The client's own memory, any part of it (plain [L_csub] of projects/zlib/gzio_fuzzer/proofs/lib/plain_halts_any_exit/GzH/HarnessPro.v). *)
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

(** The world with the operation's bytes [pre] consumed, at any later count of operations done. *)
Lemma hw_skipA : forall (i j : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z),
  (i <= j)%nat ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) ->
  hworldA j fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file (dp + zlen pre) rest.
Proof.
  intros until rest. intros Hij HW.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & B1 & B2 & B3 & B4 & INC & NFA).
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA.
  apply Forall_app in DRNG. destruct DRNG as [_ DRNG].
  rewrite ZA in ACC, CL, DLO, DLEN, INC.
  refine (conj E0 (conj A0 (conj FR (conj EN (conj GZF (conj MOK (conj API (conj HC (conj _ (conj DRNG
    (conj _ (conj _ (conj _ (conj _ (conj _ (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj F1 (conj F2 (conj F3
    (conj F4 (conj AR (conj MI (conj STK (conj FRS (conj SP0 (conj _ (conj CR (conj _
    (conj B1 (conj B2 (conj B3 (conj B4 (conj _ NFA))))))))))))))))))))))))))))))))))))).
  - unfold gz_bytes, zlen. exact DATA.
  - intros Z1. apply (acc_sub asegs m dp (zlen pre + zlen rest)); [apply ACC; lia | lia | lia].
  - apply (L_csub _ s (wz (sp1 - 96)) dp (zlen pre + zlen rest)); [exact CL | lia | lia | lia].
  - lia.
  - lia.
  - lia.
  - lia.
  - unfold live_used in *. lia.
  - intros Z1. destruct (INC ltac:(lia)) as (p & n & IN & P1 & P2). exists p, n. split; [exact IN | lia].
Qed.

(** The room at the join, from the room at the case: an operation that calls no gz function moves no handle. *)
Lemma hroom_of_croomA : forall (k : nat) (r : option G), croomP k r -> hroomP k r.
Proof.
  intros k r (U & L & _). split.
  - intros g Hg. specialize (U g Hg). assert (0 <= 2 ^ 32) by lia. lia.
  - intros g Hg. specialize (L g Hg). lia.
Qed.

(** A case that calls no gz function: the machine from the case's target reaches the join with the input at
    [dp + zlen pre], the memory, the runtime state and the fp control unchanged, and only [ra] and [a0] new. *)
Lemma leaf_joinA : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s5v s8v s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (mo0 : Model) (c' : config),
  (k <= 1)%nat ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r ->
  ASTA RT Σ (pin PMc mo0)
    (fun ms => exists ra' a0' : word,
       ms = MS (mkR ra' (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1 a2 a3 a4 a5 a6 a7
                    (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v (wz JT_P) (wz (dp + zlen pre))
                    s8v s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
               F (wz loopP_join) fc None m (seg_rom asegs)) c' ->
  at_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest (r, false) s c'.
Proof.
  intros until c'. intros HK HW FRM ROOM HA.
  destruct (ASTA_unpack RT Σ _ _ c' HA) as (ms' & (ra' & a0' & ->) & HA').
  unfold HarnessDefsP.at_joinA.
  exists file, Σ, ra', t0, t1, t2, a0', a1, a2, a3, a4, a5, a6, a7, (wz (zlen rest)), (wz (f ≫ 3 + 2147450880)), (wz (Z.of_nat k)),
    s5v, (wz JT_P), (wz (dp + zlen pre)), s8v, s9v, t3, t4, t5, t6, F, fc, m.
  cbn [fst snd].
  split; [exact (hw_skipA (1 - k) (2 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest
                   ltac:(lia) HW)|].
  split; [exact FRM|]. split; [exact (hroom_of_croomA k r ROOM)|].
  exact (asta_true RT Σ _ _ c' HA').
Qed.

(** Case 22, zlibVersion(): jal 0x98b24 (auipc, addi, ret), then the join. *)
Lemma case22A : case_stmtA 22.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  cbn [dec_op_body fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
  change (wz (jtP 22)) with (wz 0x86a10) in HA.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b])
    by (change (b :: d') with ([b] ++ d'); unfold zlen; rewrite length_app; lia).
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  2: { intros c' Hc'. apply (leaf_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] d'
                              t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (zlen (b :: d'))) (wz dp) s9v t3 t4 t5 t6 F fc PMc
                              (cfg_model cf) c' HK HW FRM ROOM Hc'). }
  intros ms <-. unfold loopP_join.
  do 5 zstep. apply evt_done. cbv beta. do 2 eexists. change (zlen [b]) with 1. reflexivity.
Qed.

(** Case 23, zlibCompileFlags(): jal 0x98b30 (li, ret), then the join. *)
Lemma case23A : case_stmtA 23.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  cbn [dec_op_body fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
  change (wz (jtP 23)) with (wz 0x86a4c) in HA.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b])
    by (change (b :: d') with ([b] ++ d'); unfold zlen; rewrite length_app; lia).
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  2: { intros c' Hc'. apply (leaf_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] d'
                              t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (zlen (b :: d'))) (wz dp) s9v t3 t4 t5 t6 F fc PMc
                              (cfg_model cf) c' HK HW FRM ROOM Hc'). }
  intros ms <-. unfold loopP_join.
  do 4 zstep. apply evt_done. cbv beta. do 2 eexists. change (zlen [b]) with 1. reflexivity.
Qed.

(** Case 24, get_crc_table(): jal 0x9958c (auipc, addi, ret), then the join. *)
Lemma case24A : case_stmtA 24.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  cbn [dec_op_body fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
  change (wz (jtP 24)) with (wz 0x86890) in HA.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b])
    by (change (b :: d') with ([b] ++ d'); unfold zlen; rewrite length_app; lia).
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  2: { intros c' Hc'. apply (leaf_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] d'
                              t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 (wz (zlen (b :: d'))) (wz dp) s9v t3 t4 t5 t6 F fc PMc
                              (cfg_model cf) c' HK HW FRM ROOM Hc'). }
  intros ms <-. unfold loopP_join.
  do 5 zstep. apply evt_done. cbv beta. do 2 eexists. change (zlen [b]) with 1. reflexivity.
Qed.

End CaseZ.
