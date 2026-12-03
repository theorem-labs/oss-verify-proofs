(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Zg_isync_defsA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.


Local Ltac fold_K K :=
  match type of K with context [Z.land ?a 255] => let v := eval vm_compute in (Z.land a 255) in change (Z.land a 255) with v in K end.

Local Ltac model_step g G' tac :=
  lazymatch goal with |- context [syncsearch_loop (bz8 (?c :: ?d)) g ?idx] =>
    let EM := fresh "EM" in
    assert (EM : syncsearch_loop (bz8 (c :: d)) g idx = syncsearch_loop (bz8 d) G' (idx + 1))
      by (rewrite bz8_cons, ssl_cons by lia; f_equal; tac);
    rewrite EM; clear EM end.

Local Ltac s1_done := apply evt_done; do 2 eexists; cbn [fst snd]; zreg_eq.

(* the turn's tail from 0xa4b78 (add a6,a6,1 ; bgeu a6,a5), the new count G' < 4 in a3 *)
Local Ltac s1_tail_go IH BY' MI d p idx n G' :=
  zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s1_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bt;
    eapply evt_mono;
    [ eapply evt_eq;
      [| eapply IH with (p := p) (idx := idx + 1) (n := n) (got := G');
         [exact BY' | discriminate | lia | lia | lia | lia | lia | lia | exact MI]];
      zreg_eq
    | let ms' := fresh "ms'" in intros ms' (?x6' & ?x7' & ->); do 2 eexists; zreg_eq ] ].

(* the same when the new count is 4: `bltu a3,t0` falls through to the join *)
Local Ltac s1_tail_stop d :=
  zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s1_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bf; rewrite ssl_full by lia; s1_done ].

(* a hit: addw a3,a3,1 *)
Local Ltac s1_hit_step K g G' :=
  zs; model_step g G' ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).

(* a miss: snez t1,t1 ; subw a3,t0,a3 ; add t1,t1,-1 ; and a3,t1,a3 ; j *)
Local Ltac s1_miss_steps c K4 :=
  zs; zs; zs; zs; zs; rewrite (miss_val (bv_unsigned c) K4) by lia.

Lemma isy_s1_loop : forall (d : list byte) (x1 sp' gp tp x6 x7 x8 x9 x10 x11 x12 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p idx n got : Z),
  bytes_at bsegs m (p + idx) d -> d <> [] ->
  0 <= p -> 0 <= idx -> p + idx + Z.of_nat (length d) < 2^63 -> n = idx + Z.of_nat (length d) -> n < 2^32 -> 0 <= got < 4 ->
  mem_inv bsegs m ->
  evt bsegs (fun ms' => exists x6' x7',
      ms' = MS (mkR x1 sp' gp tp (wz 4) x6' x7' x8 x9 x10 x11 x12
                   (wz (fst (syncsearch_loop (bz8 d) got idx))) x14 (wz n) (wz (snd (syncsearch_loop (bz8 d) got idx))) (wz p)
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               F (wz ISY_J) fc None m (seg_rom bsegs))
    (MS (mkR x1 sp' gp tp (wz 4) x6 x7 x8 x9 x10 x11 x12 (wz got) x14 (wz n) (wz idx) (wz p)
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz ISY_S1) fc None m (seg_rom bsegs)).
Proof.
  induction d as [|c d IH]; intros until got; intros BY NE Hp Hi Hl Hn Hn32 Hg MI; [congruence|].
  cbn [length] in Hl, BY, Hn |- *. rewrite Nat2Z.inj_succ in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at bsegs m (p + (idx + 1)) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. replace (p + (idx + 1)) with (p + idx + 1) by lia. exact (proj2 BY). }
  unfold ISY_S1, ISY_J in *.
  (* add t1,a7,a6 ; lbu t1,0(t1) *)
  zs. az_rd BY (p + idx) 0 Rd. zs. clear Rd BY.
  assert (GC : got = 0 \/ got = 1 \/ got = 2 \/ got = 3) by lia.
  destruct GC as [-> | [-> | [-> | ->]]].
  - (* got = 0: sext.w t2,a3 ; sltiu t2,t2,2 ; add t2,t2,-1 ; zext.b t2,t2 ; beq t2,t1 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s1_hit_step K 0 1. s1_tail_go IH BY' MI d p idx n 1.
    + s1_miss_steps c 4.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 0 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s1_tail_go IH BY' MI d p idx n 0.
  - (* got = 1 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s1_hit_step K 1 2. s1_tail_go IH BY' MI d p idx n 2.
    + s1_miss_steps c 3.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 1 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s1_tail_go IH BY' MI d p idx n 0.
  - (* got = 2 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s1_hit_step K 2 3. s1_tail_go IH BY' MI d p idx n 3.
    + s1_miss_steps c 2.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 2 2 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s1_tail_go IH BY' MI d p idx n 2.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 2 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s1_tail_go IH BY' MI d p idx n 0.
  - (* got = 3 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s1_hit_step K 3 4. s1_tail_stop d.
    + s1_miss_steps c 1.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 3 1 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s1_tail_go IH BY' MI d p idx n 1.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 3 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s1_tail_go IH BY' MI d p idx n 0.
Qed.
