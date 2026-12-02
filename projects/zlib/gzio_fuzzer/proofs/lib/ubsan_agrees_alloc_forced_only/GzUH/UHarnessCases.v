(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit UHarnessLoop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require UHarnessCase1 UHarnessCaseW UHarnessCase2 UHarnessCaseR1
  UHarnessCaseFr UHarnessCaseR2 UHarnessCaseR3 UHarnessCaseR4 UHarnessCase11.
Import ITree.Exc.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section Cases.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Hypothesis ZRDK : zrd_keep_law usegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law usegs addr zri iblocks.
(** musl's memset at U (U7). *)
Hypothesis MEMSET : memset_z_stmt.

(** The API statements the cases call, at U. *)
Hypothesis GZTELL : gztell_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZEOF : gzeof_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame.
Hypothesis GZOFFSET : gzoffset_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZCLEARERR : gzclearerr_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame.
Hypothesis GZREWIND : gzrewind_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZCLOSE : gzclose_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok rd_eof.
Hypothesis GZFLUSH : gzflush_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok.
Hypothesis GZPUTC : gzputc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZSETPARAMS : gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                           dblocks iblocks env frame wr_ok.
Hypothesis GZPUTS : gzputs_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZFWRITE : gzfwrite_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame wr_ok.
Hypothesis GZBUFFER : gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZSEEK : gzseek_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZERROR : gzerror_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame (UGzLeaf.aclient client).
Hypothesis GZGETC : gzgetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame rd_eof.
Hypothesis GZGETC_ : gzgetc__stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame rd_eof.
Hypothesis GZDIRECT : gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame rd_eof.
Hypothesis GZUNGETC : gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame rd_eof.
Hypothesis GZREAD : gzread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZGETS : gzgets_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZFREAD : gzfread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame client rd_eof.
(** Case 11, gzprintf: its statement, the five texts, and the static "%f" and "%c". *)
Hypothesis GZPRINTF : gzprintf_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout
                        dblocks iblocks env frame wr_ok.
Hypothesis PFS : UHarnessCase11.pf_some gops.
Hypothesis FMTF : fmt_at usegs 67572 FMT_F.
Hypothesis FMTC : fmt_at usegs 67576 FMT_C.

Theorem cases_but11 : forall cs, 0 <= cs < 26 -> cs <> 11 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H H11. pose proof (cases26 cs H) as Hc.
  repeat match goal with Hc : _ \/ _ |- _ => destruct Hc as [Hc|Hc] end; subst cs.
  - eapply UHarnessCaseW.case0 with (wr_ok := wr_ok); eassumption.
  - eapply UHarnessCase1.case1 with (wr_ok := wr_ok); eassumption.
  - eapply UHarnessCase2.case2 with (wr_ok := wr_ok); eassumption.
  - eapply UHarnessCaseR2.case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply UHarnessCaseR3.case3_rd with (rd_eof := rd_eof); eassumption].
  - eapply UHarnessCaseFr.case4; eassumption.
  - eapply UHarnessCaseW.case5; eassumption.
  - eapply UHarnessCaseR2.case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply UHarnessCaseR2.case6_rd with (rd_eof := rd_eof); eassumption].
  - eapply UHarnessCaseR2.case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply UHarnessCaseR2.case7_rd with (rd_eof := rd_eof); eassumption].
  - eapply UHarnessCaseR2.case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply UHarnessCaseR3.case8_rd with (rd_eof := rd_eof); eassumption].
  - eapply UHarnessCaseW.case9 with (wr_ok := wr_ok); eassumption.
  - eapply UHarnessCaseW.case10 with (wr_ok := wr_ok); eassumption.
  - exfalso. apply H11. reflexivity.
  - eapply UHarnessCaseW.case12; eassumption.
  - eapply UHarnessCaseW.case13; eassumption.
  - eapply UHarnessCaseW.case14; eassumption.
  - eapply UHarnessCaseR2.case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply UHarnessCaseR2.case15_rd with (rd_eof := rd_eof); eassumption].
  - eapply UHarnessCaseR1.case16; eassumption.
  - eapply UHarnessCaseFr.case17; eassumption.
  - eapply UHarnessCaseW.case18; eassumption.
  - eapply UHarnessCaseR2.case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply UHarnessCaseR4.case19_rd with (rd_eof := rd_eof); eassumption].
  - eapply UHarnessCaseR2.case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply UHarnessCaseR2.case20_rd with (rd_eof := rd_eof); eassumption].
  - eapply UHarnessCaseW.case21 with (wr_ok := wr_ok) (rd_eof := rd_eof); eassumption.
  - eapply UHarnessCaseW.case22; eassumption.
  - eapply UHarnessCaseW.case23; eassumption.
  - eapply UHarnessCaseW.case24; eassumption.
  - eapply UHarnessCaseR1.case25; eassumption.
Qed.

(** Case 11, gzprintf, as a hypothesis. *)
Hypothesis CASE11 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 11.

Theorem cases_all : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. destruct (Z.eq_dec cs 11) as [->|N]; [exact CASE11 | exact (cases_but11 cs H N)].
Qed.

(** Every case proved: case 11 from gzprintf's statement, the five texts and the static formats. *)
Theorem cases_all_pf : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. destruct (Z.eq_dec cs 11) as [->|N]; [| exact (cases_but11 cs H N)].
  eapply UHarnessCase11.case11 with (wr_ok := wr_ok); eassumption.
Qed.

End Cases.
