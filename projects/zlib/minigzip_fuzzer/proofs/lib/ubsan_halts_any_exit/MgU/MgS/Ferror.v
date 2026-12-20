(** * MgS.Ferror —         (minigzip S2, 2026-11-03): musl's ferror (0x27954) on a fopen'd read FILE whose lock
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    word is -1: no __lockfile, the flags word's F_ERR bit (32), which a read FILE never has (flags 8, or 24 after
    EOF): 0.  No model action; the post keeps the FILE. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioReadF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fread.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ if_true | if_false
          | replace c with true by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
          | replace c with false by (timeout 5 (vm_compute; reflexivity)); cbv_concl_iota ] (* timeout-ok: bounds one branch of a first/try so that a failing branch stops and the next one runs *)
  | |- evt _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => idtac
  end.

Definition FERROR_STACK : Z := 32.

Lemma fe_disj_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n ->
  disjoint_from W a' n'.
Proof.
  induction W as [|[l h] W IH]; cbn; intros a n a' n' H H1 H2 H3; [exact I|].
  destruct H as [H H']. split; [lia | eapply IH; eauto].
Qed.

(** A read FILE survives writes that miss its block. *)
Lemma rfile_st_transport : forall W m m' Fp fd lk b eof,
  rfile_st m Fp fd lk b eof -> munch W m m' -> wmono usegs m m' -> disjoint_from W Fp 1264 ->
  rfile_st m' Fp fd lk b eof.
Proof.
  intros W m m' Fp fd lk b eof RF MU WM DJ.
  destruct RF as [(Eb & Ee & FC & junk & BJ) | (R & u & j1 & j2 & H1 & H2 & FC & BC)].
  - left. split; [exact Eb|]. split; [exact Ee|]. split.
    + eapply rw_cells_transport; [exact FC | exact MU | exact WM |]. rewrite ffile_cells_size.
      eapply fe_disj_sub; [exact DJ | lia | lia | lia].
    + exists junk. eapply rw_cells_transport; [exact BJ | exact MU | exact WM |]. cbn [cells_size csize].
      eapply fe_disj_sub; [exact DJ | lia | lia | lia].
  - right. exists R, u, j1, j2. split; [exact H1|]. split; [exact H2|]. split.
    + eapply rw_cells_transport; [exact FC | exact MU | exact WM |]. rewrite ffile_cells_size.
      eapply fe_disj_sub; [exact DJ | lia | lia | lia].
    + eapply rw_cells_transport; [exact BC | exact MU | exact WM |]. cbn [cells_size csize].
      unfold zlen in H2. eapply fe_disj_sub; [exact DJ | lia | lia | lia].
Qed.

Definition ferror_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp fd : Z) (b : list Z) (eof : bool) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - FERROR_STACK, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp) /\ rfile_st m' Fp fd (-1) b eof.

(** ferror(f) on a read FILE: 0, the FILE as it was. *)
Definition ferror_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (Fp fd : Z) (b : list Z) (eof : bool) (lo : Z),
    rfile_st m Fp fd (-1) b eof -> 0 < Fp -> Fp + 1264 <= lo ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FERROR_STACK -> mem_inv usegs m ->
    a0 = wz Fp ->
    evt usegs (ferror_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd b eof lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s__IO_ferror_unlocked)) fc None m (seg_rom usegs)).

Section FerrorProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m : mem) (Fp fd : Z) (b : list Z) (eof : bool) (lo : Z).
  Notation usp := (bv_unsigned sp).
  Hypothesis RF : rfile_st m Fp fd (-1) b eof.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis ST0 : stk usegs m lo usp.
  Hypothesis LO : lo <= usp - FERROR_STACK.
  Hypothesis MI0 : mem_inv usegs m.

  Lemma ferror_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    evt usegs (ferror_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd b eof lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s__IO_ferror_unlocked)) fc None m (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof LO as LO'. unfold FERROR_STACK in LO'.
    pose proof (munch_refl [(usp - 32, usp)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    pose proof ST0 as ST; pose proof MI0 as MI.
    (* the flags word as a literal *)
    assert (FCg : exists fl R1 R2 mo, (fl = 8 \/ fl = 24) /\
              rw_cells usegs m Fp (ffile_cells Fp (wz fl) R1 R2 0 0 0 fd mo (-1) (-1))).
    { destruct RF as [(_ & _ & FC & _) | (R & u & j1 & j2 & _ & _ & FC & _)].
      - exists 8, 0, 0, (wz 0). split; [left; reflexivity | exact FC].
      - exists (if eof then 24 else 8), R, (R + zlen b), (wz (-1)).
        split; [destruct eof; [right | left]; reflexivity | exact FC]. }
    destruct FCg as (fl & R1 & R2 & mo & Hfl & FC).
    unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    destruct Hfl as [-> | ->].
    all: carve_frame 32%nat ST.
    all: lazymatch goal with H : rw_cells _ _ (usp + -32) _ |- _ => rename H into FRE end.
    all: do 7 zstep. all: br_lit.
    all: do 3 zstep.
    all: do 5 zstep.
    all: release_frame FRE ST (bv_unsigned sp).
    all: lazymatch goal with |- context [Z.shiftr ?x 63] => replace (Z.shiftr x 63) with 0 by (vm_compute; reflexivity) end.
    all: unfold ferror_post; sys_finish.
    all: eapply rfile_st_transport; [exact RF | eassumption | eassumption | cbn [disjoint_from]; split; [lia | exact I]].
  Qed.

End FerrorProof.

Theorem ferror_proof : ferror_stmt.
Proof.
  unfold ferror_stmt. intros until lo. intros RF Fp0 FPLO ST LO MI ->.
  eapply ferror_main; eassumption.
Qed.
