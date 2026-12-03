(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzC3 Require Import GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness HarnessPro HarnessDefs HarnessKit
  HarnessLoop HarnessCase HarnessCaseR HarnessCase11.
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
Hypothesis LAWS : env_laws psegs addr env frame client.
(** HarnessTop's extra laws, as the case files take them. *)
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
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
(** The temp file's fd facts, read off any env. *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
(** The stream relations survive writes that keep their blocks (the cell cases' calls). *)
Hypothesis ZRDK : zrd_keep_law psegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law psegs addr zri iblocks.

(** The API statements the cases call. *)
Hypothesis GZTELL : gztell_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZEOF : gzeof_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                     env frame.
Hypothesis GZOFFSET : gzoffset_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZCLEARERR : gzclearerr_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                          iblocks env frame.
Hypothesis GZREWIND : gzrewind_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZCLOSE : gzclose_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok rd_eof.
Hypothesis GZFLUSH : gzflush_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame wr_ok.
Hypothesis GZPUTC : gzputc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZSETPARAMS : gzsetparams_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout
                           dblocks iblocks env frame wr_ok.
Hypothesis GZPUTS : gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame wr_ok.
Hypothesis GZFWRITE : gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame wr_ok.
Hypothesis GZBUFFER : gzbuffer_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame.
Hypothesis GZSEEK : gzseek_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                      env frame.
Hypothesis GZERROR : gzerror_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame client.
Hypothesis GZGETC : gzgetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame rd_eof.
Hypothesis GZGETC_ : gzgetc__stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame rd_eof.
Hypothesis GZDIRECT : gzdirect_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame rd_eof.
Hypothesis GZUNGETC : gzungetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame rd_eof.
Hypothesis GZREAD : gzread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZGETS : gzgets_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                      iblocks env frame client rd_eof.
Hypothesis GZFREAD : gzfread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                       iblocks env frame client rd_eof.
(** Case 11, gzprintf: its statement (GzC3), and the five texts the harness's calls print (pfsome and
    pf80 at the instance). *)
Hypothesis GZPRINTF : gzprintf_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
                        iblocks env frame wr_ok.
Hypothesis PFS : pf_some gops.

(** Each case lemma at this section's variables: the fd predicates by name, the rest by unification; a read
    case through [case_of_rd].  Case 11 apart: [cases_all] takes it as the hypothesis [CASE11] (GzInst/GzTop's
    form, discharged at the instance by [HarnessCase11.case11]); [cases_all_pf] proves it. *)
Theorem cases_but11 : forall cs, 0 <= cs < 26 -> cs <> 11 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H H11. pose proof (cases26 cs H) as Hc.
  repeat match goal with Hc : _ \/ _ |- _ => destruct Hc as [Hc|Hc] end; subst cs.
  - eapply case0 with (wr_ok := wr_ok); eassumption.
  - eapply case1 with (wr_ok := wr_ok); eassumption.
  - eapply case2 with (wr_ok := wr_ok); eassumption.
  - eapply case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply case3_rd with (rd_eof := rd_eof); eassumption].
  - eapply case4; eassumption.
  - eapply case5; eassumption.
  - eapply case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply case6_rd with (rd_eof := rd_eof); eassumption].
  - eapply case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply case7_rd with (rd_eof := rd_eof); eassumption].
  - eapply case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply case8_rd with (rd_eof := rd_eof); eassumption].
  - eapply case9 with (wr_ok := wr_ok); eassumption.
  - eapply case10 with (wr_ok := wr_ok); eassumption.
  - exfalso. apply H11. reflexivity.
  - eapply case12; eassumption.
  - eapply case13; eassumption.
  - eapply case14; eassumption.
  - eapply case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply case15_rd with (rd_eof := rd_eof); eassumption].
  - eapply case16; eassumption.
  - eapply case17; eassumption.
  - eapply case18; eassumption.
  - eapply case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply case19_rd with (rd_eof := rd_eof); eassumption].
  - eapply case_of_rd with (rd_eof := rd_eof);
      first [eassumption | eapply case20_rd with (rd_eof := rd_eof); eassumption].
  - eapply case21 with (wr_ok := wr_ok) (rd_eof := rd_eof); eassumption.
  - eapply case22; eassumption.
  - eapply case23; eassumption.
  - eapply case24; eassumption.
  - eapply case25; eassumption.
Qed.

(** Case 11, gzprintf, as a hypothesis. *)
Hypothesis CASE11 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 11.

Theorem cases_all : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. destruct (Z.eq_dec cs 11) as [->|N]; [exact CASE11 | exact (cases_but11 cs H N)].
Qed.

(** Every case proved: case 11 from gzprintf's statement and the five texts ([pf_some]). *)
Theorem cases_all_pf : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. destruct (Z.eq_dec cs 11) as [->|N]; [| exact (cases_but11 cs H N)].
  eapply case11 with (wr_ok := wr_ok); eassumption.
Qed.

End Cases.
