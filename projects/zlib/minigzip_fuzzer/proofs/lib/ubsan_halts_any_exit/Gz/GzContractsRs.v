(** * Gz.GzContractsRs — GzContracts' call_contract with a residue (g-residue, Part G (ii), plain S3)

    [call_contract_rs]: [GzContracts.call_contract] with one more conjunct in the post, [Rs sp s0 ra m (ms_mem ms')]:
    what the callee leaves under its caller's sp, as a relation of the call's entry sp, the caller's s0 and ra at the
    call, and the memory at the call and at the return.  [call_contract_rs_weaken] gives back the original.  The
    plain twin's mkstemp and close (GzH/HarnessProPin) and the plain gzopen with gz_open's saves (GzP/GzOpenPRs) are
    stated in this form. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Splitting a run of cells (GzP/GzOpenP's go_wr_at_split / go_cells_app, for any image): what residue proofs
    read out of a callee's frame cells. *)
Lemma wr_at_split_rs : forall segs m a n1 n2, 0 <= n1 -> 0 <= n2 ->
  wr_at segs m a (n1 + n2) -> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
  intros segs m a n1 n2 H1 H2. unfold wr_at. intros (Ha & Hb & H). repeat split; try lia.
  - intros i Hi. apply H. lia.
  - intros i Hi. replace (a + n1 + i) with (a + (n1 + i)) by lia. apply H. lia.
Qed.

Lemma rw_cells_app_rs : forall segs m A l1 l2,
  rw_cells segs m A (l1 ++ l2) -> rw_cells segs m A l1 /\ rw_cells segs m (A + Z.of_nat (cells_size l1)) l2.
Proof.
  intros segs m A l1 l2. unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
  intros (([W1 W2] & BY) & WR).
  rewrite bytes_at_app in BY. destruct BY as [B1 B2]. rewrite (cells_bytes_length l1 W1) in B2.
  apply wr_at_split_rs in WR; [| lia| lia]. destruct WR as [R1 R2].
  split; (split; [split|]); assumption.
Qed.

Section ContractsRs.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Definition call_contract_rs {A : Type} (pc stk : Z) (O : list (ptr * Z)) (act : @M St A) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (R : A -> St -> mem -> word -> Prop) (Rs : word -> word -> word -> mem -> mem -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  env c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM segs act s
    (fun r s' ms' => gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R r s' ms'
                     /\ Rs sp s0 ra m (ms_mem ms'))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom segs)).

Lemma call_contract_rs_weaken : forall {A : Type} pc stk O (act : @M St A) X K O' pre R Rs,
  call_contract_rs pc stk O act X K O' pre R Rs -> call_contract segs env frame pc stk O act X K O' pre R.
Proof.
  intros A pc stk O act X K O' pre R Rs H. intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo H1 H2 H3 H4 H5.
  eapply implM_mono; [exact (H ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                                t5 t6 F fc m c s lo H1 H2 H3 H4 H5)|].
  intros r s' ms' [HP _]. exact HP.
Qed.

End ContractsRs.
