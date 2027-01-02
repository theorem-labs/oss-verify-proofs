(* SPDX-License-Identifier: MIT *)
(** * GzC3.PMemmove — musl's memmove (gzio 0x2b34c) between two disjoint runs: c3's [mmv_call]

    memmove returns at once when [dst = src].  Otherwise it compares [src - dst - n] with [-2n] (unsigned): for
    two disjoint runs with n > 0 that holds, and it tail-calls memcpy (the kit's [P.F_memcpy.memcpy_spec]),
    which leaves [dst] holding [src]'s bytes.  With n = 0 every path returns without a store.  memmove has no
    frame.  The caller's world by [GzEnvLaws.env_laws]: memcpy writes only [dst], inside a block the gz layer
    owns.  (Overlapping runs, musl's byte and word loops in both directions, are not needed by gzio: gzvprintf
    moves [in]'s second half down onto its first, which do not overlap.) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep Mem Cells Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require F_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf PGzPrintf.
Import ListNotations.
Open Scope Z_scope.

Lemma outside_in_mm : forall W x lo hi, outside W x -> In (lo, hi) W -> x < lo \/ hi <= x.
Proof.
  induction W as [|[a b] W IH]; intros x lo hi Ho Hin; [destruct Hin|].
  cbn in Ho. destruct Ho as [H1 H2]. destruct Hin as [E|Hin]; [injection E as <- <-; lia | exact (IH _ _ _ H2 Hin)].
Qed.

(** memmove's test [src - dst - n <= -2n] (unsigned) holds for two disjoint runs, n > 0: the bltu that would
    skip memcpy is not taken. *)
Lemma mm_cond_c3 : forall D S n, 0 < n < 2 ^ 32 -> 0 <= D -> D + n <= 2 ^ 64 -> 0 <= S -> S + n <= 2 ^ 64 ->
  (D + n <= S \/ S + n <= D) ->
  ~ (Z.land (0 - Z.land (n ≪ 1) 18446744073709551615) 18446744073709551615
     < Z.land (S - Z.land (n + D) 18446744073709551615) 18446744073709551615).
Proof.
  intros D S n Hn HD1 HD2 HS1 HS2 Hsep. change 18446744073709551615 with (Z.ones 64).
  rewrite !Z.land_ones by lia. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  rewrite (Z.mod_small (n * 2)) by lia.
  replace ((0 - n * 2) mod 2 ^ 64) with (2 ^ 64 - n * 2) by (apply Z.mod_unique with (-1); lia).
  destruct (Z.eq_dec (n + D) (2 ^ 64)) as [E|E].
  - rewrite E, Z.mod_same by lia. rewrite Z.sub_0_r, Z.mod_small by lia. lia.
  - rewrite (Z.mod_small (n + D)) by lia. destruct Hsep as [H|H].
    + rewrite Z.mod_small by lia. lia.
    + replace ((S - (n + D)) mod 2 ^ 64) with (2 ^ 64 + (S - (n + D)))
        by (apply Z.mod_unique with (-1); lia).
      lia.
Qed.

Section MM.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis Hlaws : env_laws psegs addr env frame client.
Variable mmv_stk : Z.

Theorem mmv_call_ok : mmv_call psegs gops addr env frame mmv_stk.
Proof.
  unfold mmv_call, call_contract. intros O Dst Src n dst src Kx Hn Ld Ls Hsep Hin Hdj.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv Hpre Hlo Hsp Hfc.
  destruct Hpre as (Hdst & Hsrc & Ea0 & Ea1 & Ea2). subst a0 a1 a2.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  destruct Hin as (p & k & Hpk & Hp1 & Hp2).
  pose proof (u8arr_bound psegs _ _ _ Hdst) as BD. pose proof (bytes_at_bound _ _ _ _ Hsrc) as BS.
  unfold gz_bytes in BD, BS. rewrite length_map in BD, BS. unfold zlen in Ld, Ls. rewrite Ld in BD. rewrite Ls in BS.
  rewrite gret_mret. apply implM_ret.
  destruct (Z.eq_dec n 0) as [E0|N0].
  - (* n = 0: no byte moves, and every path returns *)
    destruct dst as [|x dst]; [|cbn in Ld; lia]. destruct src as [|y src]; [|cbn in Ls; lia].
    rewrite E0 in *. clear Ld Ls.
    repeat (first [ let K := fresh "K" in br K | zstep ]).
    all: apply evt_done; unfold gz_post; do 18 eexists; split; [reflexivity|].
    all: split; [exact Hfc|]. all: split; [exact Henv|]. all: split; [apply Lrefl|].
    all: split; [intros x _; split; [reflexivity | exact (fun H => H)]|].
    all: split; [reflexivity | exact Hdst].
  - (* n > 0: two disjoint runs differ, the test sends them to memcpy *)
    zstep. brf Ke; [exfalso; lia|].
    do 5 zstep. brf Kc.
    2:{ exfalso. exact (mm_cond_c3 Dst Src n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hsep Kc). }
    zstep.
    eapply evt_mono.
    { eapply F_memcpy.memcpy_spec with (src := gz_bytes src) (junk := gz_bytes dst).
      - rewrite unsigned_lit by lia. exact Hsrc.
      - rewrite unsigned_lit by lia. unfold gz_bytes. rewrite length_map. lia.
      - rewrite !unsigned_lit by lia.
        replace (Z.to_nat n) with (length (gz_bytes dst)) by (unfold gz_bytes; rewrite length_map; lia).
        exact (rw_cells_of_u8arr psegs _ _ _ Hdst).
      - rewrite !unsigned_lit by lia. lia.
      - exact Hmi. }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI'
                & RW & _).
    subst ms'. rewrite !unsigned_lit in MU, RW by lia.
    destruct (Lown c s m m' O sp tp lo Henv) as [Henv' Hfr'].
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside fst snd] in Hx. destruct Hx as [Hx1 Hx2].
      pose proof (outside_in_mm _ _ _ _ Hx2 (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) O (p, k) Hpk))
        as Hx3.
      cbn [fst snd] in Hx3. cbn. split; [lia | exact I]. }
    { exact WM. }
    { exact MI'. }
    unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv'|]. split; [exact Hfr'|].
    split; [exact (disj_all_keeps psegs _ _ _ _ MU WM Hdj)|].
    split; [reflexivity | exact (u8arr_of_rw_cells psegs _ _ _ _ RW)].
Qed.

End MM.
