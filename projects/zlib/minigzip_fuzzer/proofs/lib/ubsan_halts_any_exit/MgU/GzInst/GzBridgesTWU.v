(** * GzInst.GzBridgesTW — the plain heap-free callee bridges at the W env (HNE-3     ;          , 2026-11-02)
(*         (TL 06:37Z item 3, 2026-11-04): ported to minigzip's UBSan image MU by                    usegs,
   gzio_callee_pc_u,        's MgU twins of the image-bound modules, GzU's UCallees / UGzLibP cspecs.  NEW. *)

    [call_contract_W]: a GzEnv callee contract with no client write ([X = []]), an action that runs the same from [s]
    and from [gclean s] ([MgU.GzInst.GzEnvWT.GRefB]), a precondition that holds at [gclean s] when it holds at [s] and a result
    relation that ignores the state, holds at GzEnvW ([genvW] / [gframeW]);        's [gref_clean] and [genvW_post]
    carry the run. Then memset, memcpy (GzBridgesMem), strlen (GzBridgesStr) and snprintf with one or three strings
    (GzC3/BrSnprintf) at GzEnvW, each an [mret]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_snprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzOpenP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require Import UGzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzZero GzWriteP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv GzEnvW GzEnvWT GzMem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzBridgesMemU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzBridgesStrU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzC3 Require Import BrSnprintfU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** A GzEnv contract without a client write, at GzEnvW. *)
Lemma call_contract_W : forall {A} (pc stk : Z) (O : list (gptr * Z)) (cg : M GSt A) (cp : M PState A)
    (K : list (Z * Z)) (O' : A -> list (gptr * Z))
    (pre : gcl -> GSt -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> GSt -> mem -> word -> Prop),
  GRefB usegs cg cp ->
  (forall c s m sp a0 a1 a2 a3 a4 a5 a6 a7, pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
     pre c (gclean s) m sp a0 a1 a2 a3 a4 a5 a6 a7) ->
  (forall a s s' m' a0, R a s m' a0 -> R a s' m' a0) ->
  call_contract usegs genv gframe pc stk O cg [] K O' pre R ->
  call_contract usegs genvW gframeW pc stk O cg [] K O' pre R.
Proof.
  intros A pc stk O cg cp K O' pre R GB Hpre HR CC.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    [E L] Hp Hlo Hsp Hfc.
  pose proof (CC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c
                (gclean s) lo E (Hpre _ _ _ _ _ _ _ _ _ _ _ _ Hp) Hlo Hsp Hfc) as B.
  apply (gref_clean usegs _ _ s _ _ _ GB B).
  intros r p ms' Hq. eapply genvW_post; [exact L| intros ? ? H; exact (HR _ _ _ _ _ H)| exact Hq].
Qed.

Variable cstk : gz_callee -> Z.

Lemma br_memsetW : UCallees.memset_cspec cstk gaddr genvW gframeW.
Proof.
  intros O1 O2 q n k cc bs Hk Hc Lbs.
  eapply call_contract_W; [apply GRefB_ret| intros; assumption| intros; assumption|].
  exact (br_memset cstk O1 O2 q n k cc bs Hk Hc Lbs).
Qed.

Lemma br_memcpyW : UCallees.memcpy_cspec cstk gaddr genvW gframeW.
Proof.
  intros O1 O2 q n off S bs old Hoff Hn Lold.
  eapply call_contract_W; [apply GRefB_ret| intros; assumption| intros; assumption|].
  exact (br_memcpy cstk O1 O2 q n off S bs old Hoff Hn Lold).
Qed.

Lemma br_strlenW : strlen_cspec cstk gaddr genvW gframeW.
Proof.
  intros O P bs.
  eapply call_contract_W; [apply GRefB_ret| intros; assumption| intros; assumption|].
  exact (br_strlen cstk O P bs).
Qed.

Hypothesis CSTK_SNP : MgU.P.F_snprintf_sn.SNP_DEPTH <= cstk CSnprintf.

Lemma br_snprintf1W : UCallees.snprintf1_cspec cstk gaddr genvW gframeW.
Proof.
  intros O1 O2 q n Fm P1 bs1 H1 H2 H3.
  eapply call_contract_W; [apply GRefB_ret| intros; assumption| intros; assumption|].
  exact (br_snprintf1 cstk CSTK_SNP O1 O2 q n Fm P1 bs1 H1 H2 H3).
Qed.

Lemma br_snprintf3W : snprintf3_cspec cstk gaddr genvW gframeW.
Proof.
  intros O1 O2 q n Fm P1 P2 P3 bs1 bs2 bs3 H1 H2 H3.
  eapply call_contract_W; [apply GRefB_ret| intros; assumption| intros; assumption|].
  exact (br_snprintf3 cstk CSTK_SNP O1 O2 q n Fm P1 P2 P3 bs1 bs2 bs3 H1 H2 H3).
Qed.


End WithCeiling.
