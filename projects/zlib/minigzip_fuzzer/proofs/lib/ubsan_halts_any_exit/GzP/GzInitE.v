(** * GzP.GzInitE — [GzContractsE.gz_init_stmtE] from [GzContracts.gz_init_stmt] (HNE-3    ,         2026-11-03;
                     22:20Z (ii))

    The err line on -1 is a fact of the model alone ([GzModelE.gz_init_errM]), added to the contract's post by
    [GzModelE.implM_all]: no machine code is walked again. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzWrite GzRel GzContracts GzContractsE GzModelE.
Import ListNotations.
Open Scope Z_scope.

Section InitE.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : @M St A) (k : A -> @M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Theorem gz_init_stmtE_of :
  gz_init_stmt segs gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  gz_init_stmtE segs gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof.
  intros H. unfold gz_init_stmtE, gz_init_stmt, gz_contract, call_contract in *.
  intros g file Hs Hm Ha Hz Ho Hmsg ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  pose proof (H g file Hs Hm Ha Hz Ho Hmsg ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m c s lo Henv Hpre Hlo Hsp Hfc) as HI.
  eapply implM_mono; [exact (implM_all _ _ _ _ _ _ HI (gz_init_errM3 gops gret_mret gbind_mbind g))|].
  intros r s' ms' [Hp Herr]. unfold gz_post in *.
  destruct Hp as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m2 &
                  -> & Hfc2 & Henv2 & Hfr2 & Hk2 & HR2).
  exists v0, v1, v2, e0, e1, e2, e3, e4, e5, e6, e7, v3, v4, v5, v6, F2, fc2, m2.
  split; [reflexivity|]. split; [exact Hfc2|]. split; [exact Henv2|]. split; [exact Hfr2|].
  split; [exact Hk2|]. split; [exact HR2|].
  intros E. destruct (Herr E) as [He Hsz1].
  split; [unfold err_set; rewrite He; unfold Z_MEM_ERROR, Z_OK, Z_BUF_ERROR; split; discriminate
         | rewrite Hsz1; exact Hs].
Qed.

End InitE.
