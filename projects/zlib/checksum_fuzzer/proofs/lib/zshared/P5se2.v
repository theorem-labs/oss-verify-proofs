(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the walk of __stdio_exit, with __ofl_lock and the need_locks = 0 path of __lock,
   for any build over code hypotheses, the write function of stdout as a contract hypothesis, ending in a continuation,
   from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (lines 23-28, 39-53,
   55-57, 65-76: file_cells, written as fh_cells with every field a parameter, stdout_file and stderr_file, written out
   in the premises of stdio_exit_walk, and stdio_exit_post, written out in its continuations);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdout_write.v (lines 27-28, 114-124,
   126-236: stdout_cells, as the notation so_cells with addresses as parameters, and the statement of
   stdout_writefn_spec with stdout_writefn_post written out, for an empty string and in continuation form, as the
   hypothesis ZH_write); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_exit.v
   (lines 24-25, 28-31, 33-36, 54-171: if_refl with the proof of bv_eqb_refl inline, and if_lit, each ending in pcnorm,
   and the proof of stdio_exit_proof, whose steps stdio_exit_walk follows over code hypotheses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AExit.v (lines 27-30, 34-55: stdin_cells
   and the statement of stdio_exit_spec_stmt2, as the premises of stdio_exit_walk with addresses as parameters);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108: rng_aimg, written out
   with the image's bounds as parameters), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; in the lemma bv_nz, a goal of
   numerals alone closed by a boolean computation (zg5), not lia. *)
(* Modified by Theorem Labs, 2026-12: 13 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ITreeA StepF SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymAmo SymStep1 SymRet SymAcc.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SymAmo SharedWalkSteps.SymLd
  SharedWalkSteps.SymStep2 SymStep1 SymRet SymAcc.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import P5lock.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb),
   not by lia; any other goal goes to lia. *)
Local Ltac zg5_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg5_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  end.
Local Ltac zg5 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg5_go else lia
  end.

(** * __stdio_exit, with __ofl_lock and the need_locks = 0 path of __lock *)
(** The code: the same words in the plain and the UBSan build. *)
Definition __stdio_exit_items (s___ofl_lock d_24 s___lockfile d_116 d_208 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IJ 1 s___ofl_lock; IW 0x00053403; IW 0x12041663; IA 10 d_24;
   IL (load_word 3 8 10) d_24 4; IW 0x04040a63; IW 0x08c42503; IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile;
   IW 0x02843503; IW 0x03843583; IW 0x00b50c63; IW 0x04843683; IW 0x00040513; IW 0x00000593; IW 0x00000613;
   IW 0x000680e7; IW 0x00843503; IW 0x01043583; IW 0x00b50c63; IW 0x05043683; IW 0x40b505b3; IW 0x00100613;
   IW 0x00040513; IW 0x000680e7; IA 10 d_116; IL (load_word 3 8 10) d_116 4; IW 0x04040a63; IW 0x08c42503;
   IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile; IW 0x02843503; IW 0x03843583; IW 0x00b50c63; IW 0x04843683;
   IW 0x00040513; IW 0x00000593; IW 0x00000613; IW 0x000680e7; IW 0x00843503; IW 0x01043583; IW 0x00b50c63;
   IW 0x05043683; IW 0x40b505b3; IW 0x00100613; IW 0x00040513; IW 0x000680e7; IA 10 d_208;
   IL (load_word 3 8 10) d_208 4; IW 0x0a040e63; IW 0x08c42503; IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile;
   IW 0x02843503; IW 0x03843583; IW 0x00b50c63; IW 0x04843683; IW 0x00040513; IW 0x00000593; IW 0x00000613;
   IW 0x000680e7; IW 0x00843503; IW 0x01043583; IW 0x08b50063; IW 0x05043303; IW 0x40b505b3; IW 0x00100613;
   IW 0x00040513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00030067; IW 0x07043403; IW 0xec040ee3;
   IW 0x08c42503; IW 0x00054663; IW 0x00040513; IJ 1 s___lockfile; IW 0x02843503; IW 0x03843583; IW 0x00b50c63;
   IW 0x04843683; IW 0x00040513; IW 0x00000593; IW 0x00000613; IW 0x000680e7; IW 0x00843503; IW 0x01043583;
   IW 0xfcb500e3; IW 0x05043683; IW 0x40b505b3; IW 0x00100613; IW 0x00040513; IW 0x000680e7; IW 0xfa9ff06f;
   IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].
Definition __ofl_lock_items (d_12 c_24 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IA 10 d_12; IL (addi_word 8 10) d_12 4; IW 0x00040513; IJ 1 c_24;
   IW 0x00840513; IW 0x00813083; IW 0x00013403; IW 0x01010113; IW 0x00008067].

(** The first 144 bytes of a FILE (flags, rpos, rend, close, wend, wpos, wbase, read, write, seek, buf, buf_size,
    fd, mode, lock), every field a parameter; prev, next and the other words 0. *)
Definition fh_cells (flags : word) (rpos rend close wend wpos wbase rd wr sk buf bsz fd : Z) (mode lock : word)
    : list cell :=
  [C4 flags; C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 rpos); C8 (Z_to_bv 64 rend); C8 (Z_to_bv 64 close);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 wbase); C8 (Z_to_bv 64 rd);
   C8 (Z_to_bv 64 wr); C8 (Z_to_bv 64 sk); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 fd); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 mode; C4 lock].

(** A null test of a FILE pointer [x] with [0 < x < 2^64] (from the range facts). *)
Lemma bv_nz : forall x, 0 < x < 2^64 -> bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 0) = false.
Proof using.
  intros x H. unfold bv_eqb. rewrite (unsigned_lit x), (unsigned_lit 0) by zg5. apply Z.eqb_neq. lia.
Qed.
(** wpos = wbase + z with [0 < z < 2^64]: the buffer is not empty. *)
Lemma bv_ne_off : forall b z, 0 < z < 2^64 -> bv_eqb (Z_to_bv 64 (b + z)) (Z_to_bv 64 b) = false.
Proof using.
  intros b z H. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.eqb_neq.
  intro E. Z.div_mod_to_equations. lia.
Qed.

Lemma land72_64 : forall x, Z.land x 72 = 0 -> Z.land x 64 = 0.
Proof using. intros x H. change 64 with (Z.land 72 64). rewrite Z.land_assoc, H. reflexivity. Qed.

Lemma fh_cells_size : forall flags rpos rend close wend wpos wbase rd wr sk buf bsz fd mode lock,
  cells_size (fh_cells flags rpos rend close wend wpos wbase rd wr sk buf bsz fd mode lock) = 144%nat.
Proof using. reflexivity. Qed.

Section ZSE.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable segs : list Segment.
Variable atn : node -> footprint -> machine_state -> Prop.
Variable fst_ : node -> resp -> footprint -> footprint -> Prop.
Variable RNG : footprint.
Variables img_lo img_hi : Z.
Variables za s___ofl_lock s___lock s___lockfile d_24 d_116 d_208 d_12 d_0 : Z.
(** Kit Variables: the build's [wfn_of], [lbf_of] and [so_after]; the walk uses no fact about them. *)
Variables (wfn_v lbf_v : stdout_st -> Z) (sa_v : stdout_st -> stdout_st).
(** stdout's FILE and buffer, stderr's FILE, __stdio_close, __stdio_seek, the stack guard's GOT slot and word, the
    lowest stack bound of the callee, and the end of the munched buffer range. *)
Variables so_f BUF se_f CLOSE SEEK gssp sguard glo buf_end : Z.
Hypothesis ZCA : code_at segs za (fill za (__stdio_exit_items s___ofl_lock d_24 s___lockfile d_116 d_208)).
Hypothesis ZOK : items_okb za 0 (__stdio_exit_items s___ofl_lock d_24 s___lockfile d_116 d_208) = true.
Hypothesis ZCA1 : code_at segs s___ofl_lock (fill s___ofl_lock (__ofl_lock_items d_12 s___lock)).
Hypothesis ZOK1 : items_okb s___ofl_lock 0 (__ofl_lock_items d_12 s___lock) = true.
Hypothesis ZCA2 : code_at segs s___lock (fill s___lock (__lock_items d_0)).
Hypothesis ZOK2 : items_okb s___lock 0 (__lock_items d_0) = true.
Hypothesis ZCA3 : code_at segs (s___lock + 504) (fill (s___lock + 504) __lock_ret_items).
Hypothesis ZOK3 : items_okb (s___lock + 504) 0 __lock_ret_items = true.
(** The order facts, one boolean that each link proves by computation: the words at [d_24], [d_116], [d_208],
    [d_12 + 8] and [d_0 - 3] and the FILEs at [so_f] and [se_f] lie in the box [img_lo, img_hi); the objects that
    the walk reads after the write call lie outside the callee's writes ([so_f, so_f + 232) and its stack frame,
    above [glo]). *)
Hypothesis ZORD :
  ((0 <? img_lo) && ((img_lo <=? d_24) && (d_24 + 8 <=? img_hi)) && ((img_lo <=? d_116) && (d_116 + 8 <=? img_hi))
   && ((img_lo <=? d_208) && (d_208 + 8 <=? img_hi)) && ((img_lo <=? d_12) && (d_12 + 16 <=? img_hi))
   && ((img_lo <=? d_0 - 3) && (d_0 + 5 <=? img_hi)) && ((img_lo <=? so_f) && (so_f + 232 <=? img_hi))
   && ((img_lo <=? se_f) && (se_f + 232 <=? img_hi)) && (img_hi <=? glo)
   && (so_f + 232 <=? BUF) && (BUF + 1024 <=? glo) && (d_208 + 8 <=? so_f) && (se_f + 232 <=? so_f)
   && (gssp + 8 <=? so_f) && (gssp + 8 <=? glo) && (so_f + 232 <=? sguard) && (sguard + 8 <=? glo))%Z = true.

Local Notation M1 := (Z_to_bv 64 0xffffffff) (only parsing).
Local Notation so_cells so flags mode tail :=
  (fh_cells flags 0 0 CLOSE (BUF + 1024) (BUF + zlength (so_buf so)) BUF 0 (wfn_v so) SEEK BUF 1024 1 mode M1
   ++ [C4 (Z_to_bv 64 (lbf_v so)); C4 (Z_to_bv 64 0); CB 80 tail]) (only parsing).

(** The write function of stdout, called at the walk's footprint [RNG], in continuation form. *)
Hypothesis ZH_write :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (flags mode : word) (tail : list byte)
         (lo : Z) (canary : word) (Kw : unit -> St -> machine_state -> Prop),
    so_active (get_so st) = true ->
    rw_cells segs m so_f (so_cells (get_so st) flags mode tail) ->
    Z.land (bv_unsigned flags) 64 = 0 ->
    bytes_at segs m BUF (to_bytes (so_buf (get_so st))) -> zlength (so_buf (get_so st)) <= 1024 ->
    a0 = Z_to_bv 64 so_f -> a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 0 ->
    stk segs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 144 -> glo <= lo ->
    rw_cells segs m gssp [C8 (Z_to_bv 64 sguard)] -> rw_cells segs m sguard [C8 canary] ->
    mem_inv segs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG 0 0 ->
    bv_unsigned sp < 2^47 ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch [(bv_unsigned sp - 144, bv_unsigned sp); (so_f, so_f + 232)] m m' -> wmono segs m m' ->
       mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) ->
       rw_cells segs m' so_f (so_cells (sa_v (get_so st)) flags mode tail) ->
       rw_cells segs m' gssp [C8 (Z_to_bv 64 sguard)] -> rw_cells segs m' sguard [C8 canary] ->
       Kw tt (set_so (sa_v (get_so st)) st)
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs))) ->
    implF segs atn fst_ RNG (stdout_writefn get_so set_so [] st)
      (epostF (fun p R' ms' => R' = RNG /\ Kw (fst p) (snd p) ms'))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc (Z_to_bv 64 (wfn_v (get_so st)))) fc None m (seg_rom segs)).

Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact
  H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; sstep8_1 CA OK).
Local Ltac if_lit := lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  let v := eval vm_compute in c in change c with v; cbv iota; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __stdio_exit_items : simpl never.
Local Arguments __ofl_lock_items : simpl never.
Local Arguments __lock_items : simpl never.
Local Arguments __lock_ret_items : simpl never.
Local Ltac if_refl := lazymatch goal with |- evtF _ _ _ (MS _ _ (if bv_eqb ?x ?x then _ else _) _ _ _ _) =>
  replace (bv_eqb x x) with true by (symmetry; unfold bv_eqb; apply Z.eqb_refl); cbv iota; pcnorm end.
Local Ltac if_nz := lazymatch goal with
  |- evtF _ _ _ (MS _ _ (if bv_eqb (Z_to_bv 64 ?x) (Z_to_bv 64 0) then _ else _) _ _ _ _) =>
  rewrite (bv_nz x) by lia; cbv iota; pcnorm end.
Local Ltac if_ne := lazymatch goal with
  |- evtF _ _ _ (MS _ _ (if bv_eqb (Z_to_bv 64 (?b + ?z)) (Z_to_bv 64 ?b) then _ else _) _ _ _ _) =>
  rewrite (bv_ne_off b z) by lia; cbv iota; pcnorm end.
(** The order facts as Props in [ZO], each box pair kept as one pair for [acc_zrg]; [ZORD] leaves the context. *)
Local Ltac zord := pose proof ZORD as ZO; clear ZORD; rewrite !Bool.andb_true_iff, !Z.leb_le, Z.ltb_lt in ZO.

(** stdin's block [+24, +116): no call when stdin is null, or when its lock is -1 and its wpos = wbase, rpos = rend. *)
Lemma stdin_skip :
  forall (Q : machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (SIN : Z),
    rw_cells segs m d_24 [C8 (Z_to_bv 64 SIN)] ->
    (SIN = 0 \/ exists (iflags imode : word) (r iclose iwend w ird iwr isk ibuf ibsz ifd : Z),
                  rw_cells segs m SIN (fh_cells iflags r r iclose iwend w w ird iwr isk ibuf ibsz ifd imode M1)
                  /\ img_lo <= SIN /\ SIN + 144 <= img_hi) ->
    rng RNG img_lo (img_hi - img_lo) -> img_hi < 2^64 -> 0 < img_lo -> img_lo <= d_24 /\ d_24 + 8 <= img_hi ->
    (forall a0' a1' : word,
       evtF segs RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 SIN) s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 116)) fc None m (seg_rom segs))) ->
    evtF segs RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 24)) fc None m (seg_rom segs)).
Proof using segs RNG img_lo img_hi za s___ofl_lock s___lockfile d_24 d_116 d_208 ZCA ZOK.
  intros until SIN. intros RP SINF RI HB ZL0 ZR24 K. clear ZORD.
  do 3 step.
  destruct SINF as [-> | (iflags & imode & r & iclose & iwend & w & ird & iwr & isk & ibuf & ibsz & ifd & RW & ZS1
    & ZS2)].
  - if_lit. apply K.
  - pose proof (conj ZS1 ZS2) as ZRS. clear ZS1 ZS2. unfold fh_cells in RW.
    if_nz. do 2 step. if_lit. do 3 step. if_refl. do 3 step. if_refl. apply K.
Qed.

(** stderr's block [+208, +404) when stderr's lock is -1 and its wpos = wbase, rpos = rend: no call. *)
Lemma stderr_skip :
  forall (Q : machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (eflags emode elbf : word)
         (r eclose ewend w erd ewr esk ebuf ebsz efd : Z) (etail : list byte),
    rw_cells segs m d_208 [C8 (Z_to_bv 64 se_f)] ->
    rw_cells segs m se_f (fh_cells eflags r r eclose ewend w w erd ewr esk ebuf ebsz efd emode M1
                          ++ [C4 elbf; C4 (Z_to_bv 64 0); CB 80 etail]) ->
    rng RNG img_lo (img_hi - img_lo) -> img_hi < 2^64 -> 0 < img_lo -> img_lo <= d_208 /\ d_208 + 8 <= img_hi ->
    img_lo <= se_f /\ se_f + 232 <= img_hi ->
    (forall a0' a1' : word,
       evtF segs RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 se_f) s1 a0' a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
             F (Z_to_bv 64 (za + 404)) fc None m (seg_rom segs))) ->
    evtF segs RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (za + 208)) fc None m (seg_rom segs)).
Proof using segs RNG img_lo img_hi za s___ofl_lock s___lockfile d_24 d_116 d_208 se_f ZCA ZOK.
  intros until etail. intros RP RW RI HB ZL0 ZR208 ZRSE K. clear ZORD.
  unfold fh_cells in RW. cbn [app] in RW.
  do 3 step. if_nz. do 2 step. if_lit. do 3 step. if_refl. do 3 step. if_refl. apply K.
Qed.

(** The walk ends in the continuation [K]: [KC0] when stdout's buffer is empty (no call), [KC1] after the call. *)
Lemma stdio_exit_walk :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (s : St) (guard : word) (SIN : Z)
         (flags mode : word) (tail bufbytes : list byte) (ecs : list cell) (lc0 lc1 lc2 : byte) (lc4 : word)
         (K : unit -> St -> machine_state -> Prop),
    stk segs m lo (bv_unsigned sp) ->
    rw_cells segs m (d_0 - 3) [C1 lc0; C1 lc1; C1 lc2; C1 (Z_to_bv 8 0); C4 lc4] ->
    rw_cells segs m (d_12 + 8) [C8 (Z_to_bv 64 0)] ->
    rw_cells segs m d_24 [C8 (Z_to_bv 64 SIN)] ->
    (SIN = 0 \/ exists (iflags imode : word) (r iclose iwend w ird iwr isk ibuf ibsz ifd : Z),
                  rw_cells segs m SIN (fh_cells iflags r r iclose iwend w w ird iwr isk ibuf ibsz ifd imode M1)
                  /\ img_lo <= SIN /\ SIN + 144 <= img_hi) ->
    rw_cells segs m d_116 [C8 (Z_to_bv 64 so_f)] ->
    rw_cells segs m d_208 [C8 (Z_to_bv 64 se_f)] ->
    rw_cells segs m so_f
      (fh_cells flags 0 0 CLOSE (if so_active (get_so s) then BUF + 1024 else 0)
         (if so_active (get_so s) then BUF + zlength (so_buf (get_so s)) else 0)
         (if so_active (get_so s) then BUF else 0) 0 (wfn_v (get_so s)) SEEK BUF 1024 1 mode M1
       ++ [C4 (Z_to_bv 64 (lbf_v (get_so s))); C4 (Z_to_bv 64 0); CB 80 tail]) ->
    Z.land (bv_unsigned flags) 72 = 0 ->
    rw_cells segs m BUF [CB 1024 bufbytes] ->
    firstn (length (so_buf (get_so s))) bufbytes = to_bytes (so_buf (get_so s)) ->
    zlength (so_buf (get_so s)) <= 1024 ->
    (so_active (get_so s) = false -> so_buf (get_so s) = []) ->
    rw_cells segs m se_f ecs ->
    (exists (eflags emode elbf : word) (r eclose ewend w erd ewr esk ebuf ebsz efd : Z) (etail : list byte),
       ecs = fh_cells eflags r r eclose ewend w w erd ewr esk ebuf ebsz efd emode M1
             ++ [C4 elbf; C4 (Z_to_bv 64 0); CB 80 etail]) ->
    rw_cells segs m gssp [C8 (Z_to_bv 64 sguard)] -> rw_cells segs m sguard [C8 guard] ->
    mem_inv segs m ->
    lo <= bv_unsigned sp - 160 -> glo <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG img_lo (img_hi - img_lo) -> rng RNG 0 0 ->
    bv_unsigned sp < 2^47 ->
    (so_buf (get_so s) = [] ->
     forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch [(bv_unsigned sp - 160, bv_unsigned sp); (so_f, so_f + 232); (BUF, buf_end)] m m' ->
       wmono segs m m' -> mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) ->
       rw_cells segs m' so_f
         (fh_cells flags 0 0 CLOSE (if so_active (get_so s) then BUF + 1024 else 0)
            (if so_active (get_so s) then BUF + zlength (so_buf (get_so s)) else 0)
            (if so_active (get_so s) then BUF else 0) 0 (wfn_v (get_so s)) SEEK BUF 1024 1 mode M1
          ++ [C4 (Z_to_bv 64 (lbf_v (get_so s))); C4 (Z_to_bv 64 0); CB 80 tail]) ->
       rw_cells segs m' BUF [CB 1024 bufbytes] -> rw_cells segs m' se_f ecs ->
       rw_cells segs m' gssp [C8 (Z_to_bv 64 sguard)] -> rw_cells segs m' sguard [C8 guard] ->
       K tt s (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom segs))) ->
    (so_buf (get_so s) <> [] ->
     forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch [(bv_unsigned sp - 160, bv_unsigned sp); (so_f, so_f + 232); (BUF, buf_end)] m m' ->
       wmono segs m m' -> mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) ->
       rw_cells segs m' so_f (so_cells (sa_v (get_so s)) flags mode tail) ->
       rw_cells segs m' BUF [CB 1024 bufbytes] -> rw_cells segs m' se_f ecs ->
       rw_cells segs m' gssp [C8 (Z_to_bv 64 sguard)] -> rw_cells segs m' sguard [C8 guard] ->
       K tt (set_so (sa_v (get_so s)) s)
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs))) ->
    implF segs atn fst_ RNG (stdout_exit_flush get_so set_so s)
      (epostF (fun p R' ms' => R' = RNG /\ K (fst p) (snd p) ms'))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using St get_so set_so segs atn fst_ RNG img_lo img_hi za s___ofl_lock s___lock s___lockfile d_24 d_116 d_208
  d_12 d_0 wfn_v lbf_v sa_v so_f BUF se_f CLOSE SEEK gssp sguard glo buf_end ZCA ZOK ZCA1 ZOK1 ZCA2 ZOK2 ZCA3 ZOK3
  ZORD ZH_write.
  intros until K. intros ST LK OFL SINP SINF SOUT SERR SOF FL72 BUFC BUFP BUFL INACT SEF SEFX GOT GUARD MI LO GLO
    RSTK RIMG RG0 SP47 KC0 KC1.
  zord. destruct ZO as [[[[[[[[[[[[[[[[ZL0 ZR24] ZR116] ZR208] ZR12] ZR0] ZRSO] ZRSE] ZHG] ZS1] ZS2] ZS3] ZS4] ZS5] ZS6]
    ZS7] ZS8].
  destruct SEFX
    as (eflags & emode & elbf & er & eclose & ewend & ew & erd & ewr & esk & ebuf & ebsz & efd & etail & ->).
  unfold fh_cells in SOF, SEF. cbn [app] in SOF, SEF.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  change (stdout_exit_flush get_so set_so s) with
    ((if 0 <? zlength (so_buf (get_so s)) then stdout_writefn get_so set_so [] else mret tt) s).
  eapply implF_evtF. 2:{ intros ms' H; exact H. } cbv beta.
  carve_frame 16%nat ST.
  do 4 step.
  carve_frame 16%nat ST.
  do 7 step.
  apply (lock_walk segs s___lock d_0 ZCA2 ZOK2 ZCA3 ZOK3);
    [ exact (rw_cells_read_at segs _ (d_0 - 3) _ 3 (C1 (Z_to_bv 8 0)) 1 _ LK eq_refl eq_refl
               ltac:(change (Z.of_nat 3) with 3; rewrite Z.sub_add; reflexivity))
    | exact (rng_sub' RNG img_lo (img_hi - img_lo) d_0 1 RIMG ltac:(clear - ZR0; lia)) |]. intros a1'.
  do 5 step.
  release_frame FR0 ST (bv_unsigned sp + -16).
  do 2 step. if_lit.
  assert (SINF1 : SIN = 0 \/ exists (iflags imode : word) (r iclose iwend w ird iwr isk ibuf ibsz ifd : Z),
    rw_cells segs m1 SIN (fh_cells iflags r r iclose iwend w w ird iwr isk ibuf ibsz ifd imode M1)
    /\ img_lo <= SIN /\ SIN + 144 <= img_hi).
  { destruct SINF
      as [E | (iflags & imode & r & iclose & iwend & w & ird & iwr & isk & ibuf & ibsz & ifd & RW & Z1 & Z2)];
      [left; exact E | right; exists iflags, imode, r, iclose, iwend, w, ird, iwr, isk, ibuf, ibsz, ifd].
    split; [| exact (conj Z1 Z2)]. apply (rw_cells_transport segs _ m m1 SIN _ RW MU WM).
    rewrite fh_cells_size. cbn [disjoint_from]. lia. }
  clear SINF.
  apply (stdin_skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SIN SINP SINF1 RIMG
    ltac:(lia) ZL0 ZR24).
  intros a0' a1''.
  destruct (0 <? zlength (so_buf (get_so s))) eqn:CF.
  - pose proof (proj1 (Z.ltb_lt _ _) CF) as CF'.
    assert (ACT : so_active (get_so s) = true).
    { destruct (so_active (get_so s)) eqn:E; [reflexivity|]. exfalso. rewrite (INACT eq_refl) in CF'.
      unfold zlength in CF'. cbn in CF'. lia. }
    rewrite ACT in SOF.
    do 3 step. if_nz. do 2 step. if_lit. do 3 step. if_ne. do 5 step.
    apply evtF_done.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
    assert (BB : bytes_at segs m1 BUF (to_bytes (so_buf (get_so s)))).
    { pose proof (SysStep.rw_cells_bytes_at _ _ _ _ BUFC) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
      rewrite <- BUFP. rewrite <- (firstn_skipn (length (so_buf (get_so s))) bufbytes) in B.
      exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)). }
    pose proof (munch_weaken [(bv_unsigned sp - 160, bv_unsigned sp)]
      [(bv_unsigned sp - 160, bv_unsigned sp); (so_f, so_f + 232); (BUF, buf_end)] m m1
      ltac:(unfold sub_fp; cbn [outside]; intros; lia) MU) as MU'. clear MU. rename MU' into MU.
    eapply implF_epost_evtF.
    { eapply ZH_write with (st := s) (lo := lo) (canary := guard) (flags := flags) (mode := mode) (tail := tail)
        (Kw := fun u st' ms => evtF segs RNG (fun ms' => RNG = RNG /\ K u st' ms') ms);
      [ exact ACT | exact SOF | exact (land72_64 _ FL72) | exact BB | exact BUFL | reflexivity | reflexivity
      | reflexivity | rewrite ESP; exact ST | rewrite ESP; lia | exact GLO | exact GOT | exact GUARD | exact MI
      | rewrite ESP; eapply rng_sub'; [exact RSTK | lia] | exact RG0 | rewrite ESP; lia | ].
      intros t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x m2 MU2 WM2 MI2 ST2 SOF2 GOT2 GUARD2.
      rewrite ESP in MU2, ST2. clear GOT GUARD BB ST MI SOF SOUT SINP OFL LK SINF1.
      transport_after_call segs m1 m2 MU2 WM2.
      cbv beta. unfold fh_cells in SOF2. cbn [app] in SOF2.
      do 3 step. if_refl.
      apply (stderr_skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eflags emode elbf er
        eclose ewend ew erd ewr esk ebuf ebsz efd etail SERR SEF RIMG ltac:(lia) ZL0 ZR208 ZRSE).
      intros a0y a1y.
      do 4 step.
      release_frame FR ST2 (bv_unsigned sp).
      apply evtF_done. split; [reflexivity|].
      eapply KC1; [ intros E; rewrite E in CF'; unfold zlength in CF'; cbn in CF'; lia | exact MU | exact WM
                  | exact MI2 | exact ST2 | exact SOF2 | exact BUFC | exact SEF | exact GOT2 | exact GUARD2 ]. }
    intros a R' ms' [-> H]. exact H.
  - pose proof (proj1 (Z.ltb_ge _ _) CF) as CF'.
    assert (E0 : so_buf (get_so s) = []).
    { destruct (so_buf (get_so s)) eqn:E; [reflexivity|]. exfalso. unfold zlength in CF'. cbn [length] in CF'. lia. }
    do 3 step. if_nz. do 2 step. if_lit. do 3 step.
    replace (BUF + zlength (so_buf (get_so s))) with BUF by (rewrite E0; unfold zlength; cbn [length Z.of_nat]; lia).
    if_refl. do 3 step. if_refl.
    pose proof (munch_weaken [(bv_unsigned sp - 160, bv_unsigned sp)]
      [(bv_unsigned sp - 160, bv_unsigned sp); (so_f, so_f + 232); (BUF, buf_end)] m m1
      ltac:(unfold sub_fp; cbn [outside]; intros; lia) MU) as MU'. clear MU. rename MU' into MU.
    apply (stderr_skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eflags emode elbf er eclose
      ewend ew erd ewr esk ebuf ebsz efd etail SERR SEF RIMG ltac:(lia) ZL0 ZR208 ZRSE).
    intros a0y a1y.
    do 4 step.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. unfold mret. cbv beta. apply implF_ret_ok. apply evtF_done. cbv beta. split; [reflexivity|].
    eapply KC0; [ exact E0 | exact MU | exact WM | exact MI | exact ST | exact SOF | exact BUFC | exact SEF | exact GOT
                | exact GUARD ].
Qed.
End ZSE.
