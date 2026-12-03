(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes RzCPS Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import B.RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzA.ImplMA GzB.GzContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBH.HarnessPreP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInst.GzEnvB GzBInst.GzObsB GzBInst.GzObsAW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzBInstP.HarnessCloseB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import GzADrv.NoOUG GzADrv.NoOUI GzBDrv.NoOUR.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Local Open Scope Z_scope.

(** An implMA whose tree has no open / unlinkat node holds at any relation that agrees off those nodes. *)
Lemma implMA_agree : forall segs (R1 R2 : node -> Model -> resp -> Model -> list event -> Prop)
    (obs : Model -> Model -> Prop), rel_agree R1 R2 ->
  forall {St A} (act : @Mg node St A) (s : St) (Q : A -> St -> config -> Prop) (c : config),
  noOUT (act s) -> implMA segs node R1 obs act s Q c -> implMA segs node R2 obs act s Q c.
Proof.
  intros segs R1 R2 obs HA St A act s Q c Hn H [Hu Hp].
  pose proof (rel_agree_sym R1 R2 HA) as HA'.
  eapply cps_conseq;
    [exact (H (conj (noOUT_unr_free_agree R2 R1 HA' (act s) Hn _ Hu) (noOUT_prog_free_agree R2 R1 HA' (act s) Hn _ Hp)))
    | intros c0 E; exact E |].
  intros c' (a & s' & mo1 & Hp1 & Ho & Hq). exists a, s', mo1.
  split; [exact (noOUT_tpath_agree R1 R2 HA (act s) Hn _ _ _ _ Hp1)| split; [exact Ho| exact Hq]].
Qed.

Section CloseW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Context {CE__ : Ceiling} {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
(** The zlib models' init / end issue no open / unlinkat (NoOUI's premises; dropped by Coq if close's proof does not
    use them). *)
Hypothesis N_DINIT : forall lv sg, noOUM (d_init2 lv sg).
Hypothesis N_DEND : forall d, noOUM (d_end d).
Hypothesis N_IINIT : noOUM i_init2.
Hypothesis N_IEND : forall i, noOUM (i_end i).

Local Notation GOPS := (@gzops CE__ DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                          i_reset i_end).

(** GzAH/HarnessPreP's [close_stmtA] at the ASan instance and [gnstepAW]. *)
Theorem gA_close_stmtAW : close_stmtA GOPS gaddr genvA gframeA clA_live clA_frames RT gnstepAW.
Proof.
  intros O fd Hfd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    c s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA.
  assert (Hn : noOUM (c_close GOPS fd)) by (eapply noOUI_c_close; eauto).
  eapply (implMA_agree _ gnstepA gnstepAW _ gnstepA_AW_agree); [exact (Hn s)|].
  exact (gA_close_stmtA RT AF strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
           i_end O fd Hfd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m c s lo Σ PMc cf HE HP HBS Hlo Hsp FRM FDO MST ART0 CALL CEIL FRB CRB LVB HA).
Qed.

End CloseW.
