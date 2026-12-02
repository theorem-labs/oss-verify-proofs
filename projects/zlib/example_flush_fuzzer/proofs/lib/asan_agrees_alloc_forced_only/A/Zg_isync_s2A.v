(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zg_adler32_loops.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit Zg_adler32_kitA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_isync_defsA Zg_isync_pureA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Notation wz := (Z_to_bv 64).

(* a literal branch taken / not taken (no `if` left when zstep folded it) *)
Local Ltac bf := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_false | ifF ] | _ => idtac end.
Local Ltac bt := lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => first [ if_true | ifT ] | _ => idtac end.

(* the expected byte in the beq's hypothesis, as a literal: Z.land ((Z.b2z (got <? 2) + -1) mod 2^64) 255 *)
Local Ltac fold_K K :=
  match type of K with context [Z.land ?a 255] => let v := eval vm_compute in (Z.land a 255) in change (Z.land a 255) with v in K end.

(* one step of the model, the new count G' a literal; tac proves sync_step g (bv_unsigned c) = G' *)
Local Ltac model_step g G' tac :=
  lazymatch goal with |- context [syncsearch_loop (bz8 (?c :: ?d)) g ?idx] =>
    let EM := fresh "EM" in
    assert (EM : syncsearch_loop (bz8 (c :: d)) g idx = syncsearch_loop (bz8 d) G' (idx + 1))
      by (rewrite bz8_cons, ssl_cons by lia; f_equal; tac);
    rewrite EM; clear EM end.

Local Ltac s2_done := apply evt_done; do 3 eexists; cbn [fst snd]; zreg_eq.

(* the turn's tail from 0xa2588 (add t3 ; add t0 ; bgeu t3,t2), the new count G' < 4 in a7:
   out at the input's end, else bltu a7,t4 back to the head and the induction hypothesis *)
Local Ltac s2_tail_go IH BY' ACC' MI d p idx n G' :=
  zs; zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s2_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bt;
    eapply evt_mono;
    [ eapply evt_eq;
      [| eapply IH with (p := p) (idx := idx + 1) (n := n) (got := G');
         [exact BY' | exact ACC' | discriminate | lia | lia | lia | lia | lia | lia | exact MI]];
      zreg_eq
    | let ms' := fresh "ms'" in intros ms' (?x13' & ?x30' & ?x31' & ->); do 3 eexists; zreg_eq ] ].

(* the same tail with the new count 4: out either way (bgeu at the input's end, or bltu not taken and `j`) *)
Local Ltac s2_tail_stop d :=
  zs; zs; zs;
  destruct d as [|?c2 ?d2];
  [ cbn [length] in *; br_true; change (bz8 []) with (@nil Z); rewrite ssl_nil; s2_done
  | cbn [length] in *; rewrite !Nat2Z.inj_succ in *; br_false; zs; bf; zs; rewrite ssl_full by lia; s2_done ].

(* a hit (beq taken, 0xa2584): addw a7,a7,1 *)
Local Ltac s2_hit_step K g G' :=
  zs; model_step g G' ltac:(rewrite sync_step_hit; [reflexivity | symmetry; exact K]).

(* a miss (0xa2570): snez a3,a3 ; subw a7,t4,a7 ; add a3,a3,-1 ; and a7,a3,a7 ; j 0xa2588 *)
Local Ltac s2_miss_steps c K4 :=
  zs; zs; zs; zs; zs; rewrite (miss_val (bv_unsigned c) K4) by lia.

Lemma isy_s2_loop : forall (d : list byte) (x1 sp' gp tp x6 x8 x9 x10 x11 x12 x13 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x27 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p idx n got : Z),
  bytes_at asegs m (p + idx) d -> acc asegs m (p + idx) (Z.of_nat (length d)) -> d <> [] ->
  0 <= p -> 0 <= idx -> p + idx + Z.of_nat (length d) < 2^47 -> n = idx + Z.of_nat (length d) -> n < 2^32 -> 0 <= got < 4 ->
  mem_inv asegs m ->
  evt asegs (fun ms' => exists x13' x30' x31',
      ms' = MS (mkR x1 sp' gp tp (wz (snd (syncsearch_loop (bz8 d) got idx))) x6 (wz n) x8 x9 x10 x11 x12 x13' (wz p) x15 x16
                   (wz (fst (syncsearch_loop (bz8 d) got idx)))
                   x18 x19 x20 x21 x22 x23 x24 x25 (wz SHB) x27 (wz (snd (syncsearch_loop (bz8 d) got idx))) (wz 4) x30' x31')
               F (wz ISY_G) fc None m (seg_rom asegs))
    (MS (mkR x1 sp' gp tp (wz idx) x6 (wz n) x8 x9 x10 x11 x12 x13 (wz p) x15 x16 (wz got)
             x18 x19 x20 x21 x22 x23 x24 x25 (wz SHB) x27 (wz idx) (wz 4) x30 x31)
        F (wz ISY_S2) fc None m (seg_rom asegs)).
Proof.
  induction d as [|c d IH]; intros until got; intros BY ACC NE Hp Hi Hl Hn Hn32 Hg MI; [congruence|].
  cbn [length] in Hl, ACC, BY, Hn |- *. rewrite Nat2Z.inj_succ in *. unfold SHB in *.
  pose proof (bv_unsigned_in_range 8 c) as RC. change (bv_modulus 8) with 256 in RC.
  assert (BY' : bytes_at asegs m (p + (idx + 1)) d).
  { change (c :: d) with ([c] ++ d) in BY. apply bytes_at_app in BY. replace (p + (idx + 1)) with (p + idx + 1) by lia. exact (proj2 BY). }
  pose proof (acc_sub asegs m (p + idx) _ (p + (idx + 1)) (Z.of_nat (length d)) ACC ltac:(lia) ltac:(lia)) as ACC'.
  unfold ISY_S2, ISY_G in *.
  (* add a3,a4,t3 *)
  zs.
  az_sh1 ACC (p + idx) RS OK BB.
  (* srl t5,a3,3 ; add t5,t5,s10 ; lb t5,0(t5) ; bnez t5 (fast: on; slow: and t6,a3,7 ; blt t6,t5 back to 0xa2558) *)
  zs. zs. zs. clear RS. rewrite (sxb_small _) by lia.
  join 31 0xa2558; [zs; sh_cases OK; clear OK BB | clear OK BB ACC].
  (* lbu a3,0(a3) *)
  az_rd BY (p + idx) 0 Rd. zs. clear Rd BY.
  assert (GC : got = 0 \/ got = 1 \/ got = 2 \/ got = 3) by lia.
  destruct GC as [-> | [-> | [-> | ->]]].
  - (* got = 0, the expected byte is 0: sext.w t5,a7 ; sltiu t5,t5,2 ; add t5,t5,-1 ; zext.b t5,t5 ; beq t5,a3 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s2_hit_step K 0 1. s2_tail_go IH BY' ACC' MI d p idx n 1.
    + s2_miss_steps c 4.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 0 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s2_tail_go IH BY' ACC' MI d p idx n 0.
  - (* got = 1, the expected byte is 0 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s2_hit_step K 1 2. s2_tail_go IH BY' ACC' MI d p idx n 2.
    + s2_miss_steps c 3.
      replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      model_step 1 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | lia]).
      s2_tail_go IH BY' ACC' MI d p idx n 0.
  - (* got = 2, the expected byte is 255 *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s2_hit_step K 2 3. s2_tail_go IH BY' ACC' MI d p idx n 3.
    + s2_miss_steps c 2.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 2 2 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s2_tail_go IH BY' ACC' MI d p idx n 2.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 2 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s2_tail_go IH BY' ACC' MI d p idx n 0.
  - (* got = 3, the expected byte is 255; a hit ends the search *)
    zs. zs. zs. zs. zs. br_cases K; fold_K K.
    + s2_hit_step K 3 4. s2_tail_stop d.
    + s2_miss_steps c 1.
      destruct (Z.eq_dec (bv_unsigned c) 0) as [Z0|NZ].
      * replace (bv_unsigned c =? 0) with true by (symmetry; apply Z.eqb_eq; exact Z0). cbv iota.
        model_step 3 1 ltac:(rewrite sync_step_z; [reflexivity | intros X; apply K; rewrite X; reflexivity | exact Z0]).
        s2_tail_go IH BY' ACC' MI d p idx n 1.
      * replace (bv_unsigned c =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). cbv iota.
        model_step 3 0 ltac:(apply sync_step_nz; [intros X; apply K; rewrite X; reflexivity | exact NZ]).
        s2_tail_go IH BY' ACC' MI d p idx n 0.
Qed.
