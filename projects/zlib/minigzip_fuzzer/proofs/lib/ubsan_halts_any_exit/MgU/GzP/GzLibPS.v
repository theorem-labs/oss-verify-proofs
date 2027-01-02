(*         H-ubsan U4: SHIM = GzP/GzLibP.v up to `Hypothesis Hlaws : env_laws psegs addr env frame client.`, at the UBSan image (                ). *)
(** * GzP.GzLibP — gz_error's contract on gzio_fuzzer's image (c1)
(* reloc_lits: moved to the unpatched link (inv3) *)

    gz_error (gzlib.c, at 0x17914): the old message freed (unless the old error was Z_MEM_ERROR), x.have
    cleared for a fatal error, the error stored, and for a message other than Z_MEM_ERROR's, "path: msg"
    allocated with malloc(strlen(path) + strlen(msg) + 3) and written by a tail call of
    snprintf(new, n, "%s%s%s", path, ": ", msg).

    The callees by their statements: [GzCallees.malloc_spec] / [free_spec], and two assumed here as
    section hypotheses, for the instance to discharge:
    - [strlen_cspec]: strlen of a C string that an owned allocation or read-only memory holds;
    - [snprintf3_cspec]: snprintf(buf, n, "%s%s%s", s1, s2, s3) into an owned block of [n] bytes.
    The caller's world by [GzEnvLaws.env_laws].
    [gz_error_ok2] proves [GzContracts.gz_error_stmt2]; [gz_error_ok] the weaker [gz_error_stmt] from it. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** "%s%s%s", as gz_error passes it to snprintf. *)
Definition fmt_sss : list Z := [37; 115; 37; 115; 37; 115].

(** A stack pointer lowered by [k] (the stepper's form). *)
Lemma ge_sp_minus : forall (sp : word) k, - bv_unsigned sp <= k <= 0 ->
  bv_unsigned (Z_to_bv 64 (bv_unsigned sp + k)) = bv_unsigned sp + k.
Proof.
  intros sp k Hk. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  rewrite unsigned_lit_wrap. rewrite Z.mod_small; lia.
Qed.

Lemma disj_all_cons2 : forall a b W K, disj_all [(a, b)] K -> disj_all W K -> disj_all ((a, b) :: W) K.
Proof.
  intros a b W K H1 H2. unfold disj_all in *. rewrite Forall_forall in *. intros iv Hiv.
  specialize (H1 iv Hiv). specialize (H2 iv Hiv). cbn [disjoint_from] in *. tauto.
Qed.

Section GzErr.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

(** Where a C string lives: inside an allocation the gz layer owns (its NUL too), in read-only memory,
    or in the caller's frame, above the callee's stack pointer [sp].  (strlen reads the aligned word
    holding the NUL; the instance shows that word readable.) *)
Definition str_home (sp : word) (O : list (ptr * Z)) (P : Z) (bs : list Z) : Prop :=
  (exists p n, In (p, n) O /\ addr p = P /\ zlen bs + 1 <= n) \/ ro_bytes usegs P (gz_bytes (bs ++ [0]))
  \/ bv_unsigned sp <= P.

(** The readable tail of the aligned 8-byte word holding the NUL, which musl's word-at-a-time strlen reads
    (MgU.GzH.MuslStr.strlen_spec; the same shape as HarnessTop's MKSTEMP slack; lps-gzio-model's D1). *)
Definition str_slack (m : mem) (P : Z) (bs : list Z) : Prop :=
  exists slack : list byte, bytes_at usegs m (P + zlen bs + 1) slack /\ (- (P + zlen bs + 1)) mod 8 <= Z.of_nat (length slack).

(** strlen(P): no effect, the length in a0. *)
Definition strlen_cspec : Prop :=
  forall (O : list (ptr * Z)) (P : Z) (bs : list Z),
  call_contract usegs env frame (gzio_callee_pc_u CStrlen) (cstack_of CStrlen) O (mret (zlen bs)) []
    (fp_of addr O) (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ => cstr usegs m P bs /\ str_home sp O P bs /\ str_slack m P bs /\ a0 = wz P)
    (fun r _ _ a0' => a0' = wz r).

(** snprintf(q, n, "%s%s%s", s1, s2, s3) into the owned block [q] of [n] bytes, with room for all of it:
    the count in a0, the text and its NUL at [q], the other owned blocks kept.  The text is at most 80 bytes
    (port-large's sink flushes once).  printf's %s reads each string's NUL word whole, as strlen does, so each
    string's [str_slack] is given too. *)
Definition snprintf3_cspec : Prop :=
  forall (O1 O2 : list (ptr * Z)) (q : ptr) (n Fm P1 P2 P3 : Z) (bs1 bs2 bs3 : list Z),
  zlen bs1 + zlen bs2 + zlen bs3 <= 80 -> zlen bs1 + zlen bs2 + zlen bs3 + 1 <= n -> n < 2 ^ 31 ->
  call_contract usegs env frame (gzio_callee_pc_u CSnprintf) (cstack_of CSnprintf) (O1 ++ (q, n) :: O2)
    (mret (zlen bs1 + zlen bs2 + zlen bs3)) [] (fp_of addr (O1 ++ O2)) (fun _ => O1 ++ (q, n) :: O2)
    (fun _ _ m sp a0 a1 a2 a3 a4 a5 _ _ =>
       a0 = wz (addr q) /\ a1 = wz n /\ 0 < addr q /\ addr q + n < 2 ^ 63
       /\ ro_bytes usegs Fm (gz_bytes (fmt_sss ++ [0])) /\ a2 = wz Fm
       /\ cstr usegs m P1 bs1 /\ str_home sp (O1 ++ O2) P1 bs1 /\ str_slack m P1 bs1 /\ a3 = wz P1
       /\ cstr usegs m P2 bs2 /\ str_home sp (O1 ++ O2) P2 bs2 /\ str_slack m P2 bs2 /\ a4 = wz P2
       /\ cstr usegs m P3 bs3 /\ str_home sp (O1 ++ O2) P3 bs3 /\ str_slack m P3 bs3 /\ a5 = wz P3)
    (fun r _ m' a0' => a0' = wz r /\ u8arr usegs m' (addr q) (gz_bytes (bs1 ++ bs2 ++ bs3 ++ [0]))).

End GzErr.
