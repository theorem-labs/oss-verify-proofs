(** * MgS.FerrorL —         (minigzip S2, 2026-11-03): musl's ferror (0x27954) on a fopen'd read FILE whose lock
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    word is -1 or 0 ([MgU.MgS.Lock.lock_ok]).  Lock -1: [MgS.Ferror].  Lock 0: __lockfile ([MgU.MgS.Lock.lockfile0_spec], the
    word becomes tid), the flags word, __unlockfile ([MgU.MgS.Lock.unlockfile_spec], back to 0).  0 either way. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import FileCells.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import StdioReadF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fread.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Ferror.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Lock.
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

(** A read FILE's head, and how to put the FILE back with another lock word after writes that miss its buffer. *)
Lemma rfile_st_head : forall m Fp fd lk b eof, rfile_st m Fp fd lk b eof ->
  exists fl R1 R2 mo, (fl = 8 \/ fl = 24) /\ rw_cells usegs m Fp (ffile_cells Fp (wz fl) R1 R2 0 0 0 fd mo lk (-1)) /\
    forall W m' lk', munch W m m' -> wmono usegs m m' -> disjoint_from W (Fp + 232) 1032 ->
      rw_cells usegs m' Fp (ffile_cells Fp (wz fl) R1 R2 0 0 0 fd mo lk' (-1)) -> rfile_st m' Fp fd lk' b eof.
Proof.
  intros m Fp fd lk b eof [(Eb & Ee & FC & junk & BJ) | (R & u & j1 & j2 & H1 & H2 & FC & BC)].
  - exists 8, 0, 0, (wz 0). split; [left; reflexivity|]. split; [exact FC|].
    intros W m' lk' MU WM DJ FC'. left. split; [exact Eb|]. split; [exact Ee|]. split; [exact FC'|].
    exists junk. eapply rw_cells_transport; [exact BJ | exact MU | exact WM |]. cbn [cells_size csize]. exact DJ.
  - exists (if eof then 24 else 8), R, (R + zlen b), (wz (-1)).
    split; [destruct eof; [right | left]; reflexivity|]. split; [exact FC|].
    intros W m' lk' MU WM DJ FC'. right. exists R, u, j1, j2. split; [exact H1|]. split; [exact H2|].
    split; [exact FC'|].
    eapply rw_cells_transport; [exact BC | exact MU | exact WM |]. cbn [cells_size csize].
    unfold zlen in H2. replace (Z.of_nat (8 + (Z.to_nat (R - (Fp + 240)) + (length b + (Z.to_nat (Fp + 1264 - R) - length b + 0))))) with 1032 by lia.
    exact DJ.
Qed.

Definition ferrorL_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp fd lk : Z) (b : list Z) (eof : bool) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - FERROR_STACK, bv_unsigned sp); (Fp + 140, Fp + 144)] m m' /\ wmono usegs m m'
    /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp) /\ rfile_st m' Fp fd lk b eof /\ lock_ok m' tp Fp lk.

(** ferror(f) on a read FILE, lock word -1 or 0: 0, the FILE as it was. *)
Definition ferrorL_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (Fp fd lk : Z) (b : list Z) (eof : bool) (lo : Z),
    rfile_st m Fp fd lk b eof -> lock_ok m tp Fp lk -> 0 < Fp -> Fp + 1264 <= lo ->
    (Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp) -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> tp = wz MgU.MallocP.RMallocRep.RATP ->
    stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - FERROR_STACK -> mem_inv usegs m ->
    a0 = wz Fp ->
    evt usegs (ferrorL_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd lk b eof lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s__IO_ferror_unlocked)) fc None m (seg_rom usegs)).

Section FerrorLProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m : mem) (Fp fd : Z) (b : list Z) (eof : bool) (lo tid : Z).
  Notation usp := (bv_unsigned sp).
  Hypothesis RF : rfile_st m Fp fd 0 b eof.
  Hypothesis FPA : Fp mod 8 = 0.
  Hypothesis TID : rw_cells usegs m (bv_unsigned tp + -168) [C4 (wz tid)].
  Hypothesis TIDR : 0 < tid < 2 ^ 30.
  Hypothesis Fp0 : 0 < Fp.
  Hypothesis FPLO : Fp + 1264 <= lo.
  Hypothesis ST0 : stk usegs m lo usp.
  Hypothesis LO : lo <= usp - FERROR_STACK.
  Hypothesis MI0 : mem_inv usegs m.
  Hypothesis TP : tp = wz MgU.MallocP.RMallocRep.RATP.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis FPR : Fp + 1264 <= 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= Fp.

  Lemma ferror0_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    evt usegs (ferrorL_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp fd 0 b eof lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz Fp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s__IO_ferror_unlocked)) fc None m (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    pose proof LO as LO'. unfold FERROR_STACK in LO'.
    pose proof (munch_refl [(usp - 32, usp); (Fp + 140, Fp + 144)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    pose proof ST0 as ST; pose proof MI0 as MI; pose proof TID as TIDc.
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold MgU.MallocP.RMallocRep.RATP; apply unsigned_lit; lia).
    destruct (rfile_st_head _ _ _ _ _ _ RF) as (fl & R1 & R2 & mo & Hfl & FC0 & BACK).
    pose proof FC0 as FC. unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC.
    carve_frame 32%nat ST.
    lazymatch goal with H : rw_cells _ _ (usp + -32) _ |- _ => rename H into FRE end.
    do 7 zstep. br_lit.
    do 2 zstep.
    (* __lockfile(f): the word becomes tid *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (FCf : rw_cells usegs mm Fp (ffile_cells Fp (wz fl) R1 R2 0 0 0 fd mo 0 (-1)))
        by (unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK; exact FC) end.
    eapply evt_cut.
    { eapply lockfile0_spec with (tid := tid); first [ exact FCf | eassumption | exact TIDR | exact FPA | lia ]. }
    intros msc (c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & c12 & c13 & c14 & mc & -> & A0 & MUc
                & WMc & MIc & FCc).
    cbv beta iota in A0. subst c3.
    lazymatch type of MUc with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUc WMc end.
    try clear MUc WMc.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_ferror_unlocked + 0x24)%Z))) with (wz (symaddr (Symbols.Ubsan.s_ferror_unlocked + 0x24)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    try clear FCf. pose proof FCc as FC1. unfold ffile_cells, F_STDIO_CLOSE, F_STDIO_READ, F_STDIO_WRITEF, F_STDIO_SEEK in FC1.
    zstep. zstep. br_lit.
    do 2 zstep.
    (* __unlockfile(f): back to 0 *)
    eapply evt_cut.
    { eapply unlockfile_spec with (tid := tid); first [ exact FCc | eassumption | exact TIDR | exact FPA | lia ]. }
    intros msc (d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & d8 & d9 & d10 & d11 & d12 & d13 & d14 & md & -> & _ & MUd
                & WMd & MId & FCd).
    lazymatch type of MUd with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUd WMd end.
    try clear MUd WMd.
    replace (ret_pc (wz (symaddr (Symbols.Ubsan.s_ferror_unlocked + 0x34)%Z))) with (wz (symaddr (Symbols.Ubsan.s_ferror_unlocked + 0x34)%Z)) by (apply bv_eq; vm_compute; reflexivity).
    zstep. do 2 zstep. do 5 zstep.
    release_frame FRE ST (bv_unsigned sp).
    destruct Hfl as [-> | ->].
    all: lazymatch goal with |- context [Z.shiftr ?x 63] => replace (Z.shiftr x 63) with 0 by (vm_compute; reflexivity) end.
    all: unfold ferrorL_post; sys_finish.
    all: try (eapply BACK; [eassumption | eassumption | cbn [disjoint_from]; repeat split; first [exact I | lia] | exact FCd]).
    all: try (right; split; [reflexivity | split; [exact FPA | exists tid; split; [eassumption | exact TIDR]]]).
  Qed.

End FerrorLProof.

Theorem ferrorL_proof : ferrorL_stmt.
Proof.
  unfold ferrorL_stmt. intros until lo. intros RF LK Fp0 FPLO FPR GLO TP ST LO MI ->.
  destruct LK as [-> | (-> & FPA & tid & TID & TIDR)].
  - eapply evt_mono; [eapply ferror_proof; eassumption || reflexivity |].
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU' & WM'
                & MI' & ST' & RF').
    unfold ferrorL_post. do 15 eexists. split; [reflexivity|].
    split; [eapply munch_weaken; [| exact MU']; intros x Hx; cbn [outside] in *; tauto|].
    split; [exact WM'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact RF'|]. left; reflexivity.
  - eapply ferror0_main; eassumption.
Qed.
