(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: walks of exit, __libc_exit_fini, __do_fini and __towrite over code hypotheses for
   any build, and exit's prefix statements of today over field Variables (the ASan and the plain family), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AExit.v (lines 93-95, 97-104, 106-115,
   117-118, 121-134, 137-140, 143-213: MDTOR_DEPTH, MDTOR_W, module_dtor_post, module_dtor_stmt, AEXIT_W1 and
   aexit_prefix_post, renamed with p5_ and with addresses as parameters, and the statement of aexit_prefix_spec with its
   section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (line 108:
   rng_aimg, written out); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit.v
   (lines 56, 87-88, 125-131, 133-145: atx_addr, the statement of atx_exit_munch, funcs_on_exitA_post and
   funcs_on_exit_specA_stmt, as section hypotheses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Exit.v (lines 51-63, 65-113:
   pexit_prefix_post, renamed p5_pexit_prefix_post with addresses as parameters, and the statement of
   pexit_prefix_spec); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_atexit.v (lines
   44, 66-69, 126-132, 134-174: atx_addr, the statements of atx_cells0_munch and atx_cellsR_munch, funcs_on_exit_post
   and the statement of funcs_on_exit_spec, as section hypotheses);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_vfprintf.v (lines 40-44, 51-65, 67-84:
   gfile_cells, written as tw_cells with every field a parameter, and towrite_g_stmt and towrite_g_proof, generalised as
   towrite_walk over code hypotheses and a FILE with any rest), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; and
   copied from projects/zlib/checksum_fuzzer/proofs/lib/A/Prog/exit_c.v (lines 56, 122-158, 164-186: the field names in
   place of the addresses and the parameters k1 to k6, in the p5_ definitions and the statement of aexit_prefix_spec);
   and, written new into Plain/Exit.v's text above, the field names in place of the addresses and the parameter k1,
   in p5_pexit_prefix_post and the statement of pexit_prefix_spec. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 6 comments are reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Exec ITree Nodes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow ITreeA StepF
  SysStepF ExecF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymAmo SymStep1 SymRet SymAcc SymPlain.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SymAmo SharedWalkSteps.SymLd
  SharedWalkSteps.SymStep2 SymStep1 SymRet SymAcc SymPlain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SymPort SymStore.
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
Local Ltac zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac zs_idioms_in H ::= SFModel.zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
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

(** * exit's walks: (c) __do_fini with __cxa_finalize *)
(** The code: the same words in all four builds. *)
Definition __do_fini_items (d_16 d_60 d_76 c_88 d_96 d_112 : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IW 0x01010413; IA 10 d_16; IL (addi_word 10 10) d_16 4;
   IW 0x00054503; IW 0x00157513; IW 0x00050663; IW 0x0040006f; IW 0x0580006f; IA 10 d_16;
   IL (addi_word 11 10) d_16 4; IW 0x00100513; IW 0x00a58023; IA 10 d_60; IL (load_word 3 10 10) d_60 4;
   IW 0x00050e63; IW 0x0040006f; IA 10 d_76; IL (addi_word 10 10) d_76 4; IW 0x00053503; IJ 1 c_88; IW 0x0040006f;
   IA 10 d_96; IL (load_word 3 10 10) d_96 4; IW 0x00050c63; IW 0x0040006f; IA 10 d_112;
   IL (addi_word 10 10) d_112 4; IW 0x000000ef; IW 0x0040006f; IW 0x00813083; IW 0x00013403; IW 0x01010113;
   IW 0x00008067].
Definition exit_items (d_24 s___funcs_on_exit s_libc_exit_fini s___stdio_exit_needed s__Exit : Z) : list item :=
  [IW 0xff010113; IW 0x00113423; IW 0x00813023; IW 0x00000593; IW 0x00020613; IW 0xf5862603; IA 13 d_24;
   IL (addi_word 13 13) d_24 4; IW 0x1606a72f; IW 0x00b71663; IW 0x1ec6a7af; IW 0xfe079ae3; IW 0x0007059b;
   IW 0x02c58263; IW 0x02058263; IW 0x04900893; IW 0x00000593; IW 0x00000613; IW 0x00000693; IW 0x00000513;
   IW 0x00000073; IW 0xff9ff06f; IW 0x00000023; IW 0x00050413; IJ 1 s___funcs_on_exit; IJ 1 s_libc_exit_fini;
   IJ 1 s___stdio_exit_needed; IW 0x00040513; IJ 1 s__Exit].
(** The code of __cxa_finalize and of the 4-byte function at __libc_exit_fini - 4: one [ret]. *)
Definition __libc_exit_fini_items (d_16 d_20 c_72 : Z) : list item :=
  [IW 0xfe010113; IW 0x00113c23; IW 0x00813823; IW 0x00913423; IA 10 d_16; IA 11 d_20;
   IL (load_word 3 10 10) d_16 8; IL (load_word 3 8 11) d_20 8; IW 0x00a47c63; IW 0xff853583; IW 0xff850493;
   IW 0x000580e7; IW 0x00048513; IW 0xfe9468e3; IW 0x01813083; IW 0x01013403; IW 0x00813483; IW 0x02010113;
   IJ 0 c_72].

(** A null test of a pointer [x] with [0 < x < 2^64] (from the order facts). *)
Lemma bv_nz : forall x, 0 < x < 2^64 -> bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 0) = false.
Proof using.
  intros x H. unfold bv_eqb. rewrite (unsigned_lit x), (unsigned_lit 0) by zg5. apply Z.eqb_neq. lia.
Qed.

(** A callee's contract in continuation form: called at [e] with [P] on memory and [D] bytes of stack below [sp], it
    returns to [ra] with the callee-saved registers kept, having written only in [W sp], with [Q] on memory. *)
Definition cps_call (segs : list Segment) (RNG : footprint) (glo e D : Z) (W : Z -> list ivl)
    (P Q : (word -> option byte) -> Prop) : Prop :=
  forall (K : machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
    P m -> stk segs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - D -> glo <= lo -> mem_inv segs m ->
    rng RNG lo (bv_unsigned sp - lo) ->
    (forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch (W (bv_unsigned sp)) m m' -> wmono segs m m' -> mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) ->
       Q m' ->
       K (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs))) ->
    evtF segs RNG K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 e) fc None m (seg_rom segs)).

(** A point outside a list of intervals is outside each part. *)
Lemma outside_app : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x /\ outside W2 x.
Proof using.
  induction W1 as [|[a b] W1 IH]; intros W2 x H; cbn [app outside] in *; [tauto|].
  destruct H as [H1 H2]. destruct (IH W2 x H2). tauto.
Qed.

(** An array of 8-byte words: its size, and the cell of its entry [i]. *)
Lemma cells_size_C8s : forall es : list Z, cells_size (map (fun e => C8 (Z_to_bv 64 e)) es) = (8 * length es)%nat.
Proof using.
  induction es as [|e es IH]; cbn [map cells_size length]; [reflexivity|]. rewrite IH. cbn [csize]. lia.
Qed.

Lemma rw_cells_slot : forall segs m A (es : list Z) (i : nat) (e : Z),
  rw_cells segs m A (map (fun e => C8 (Z_to_bv 64 e)) es) -> nth_error es i = Some e ->
  rw_cells segs m (A + 8 * Z.of_nat i) [C8 (Z_to_bv 64 e)].
Proof using.
  intros segs m A es i e [[Hwf Hb] Hw] Hn.
  destruct (nth_error_split es i e Hn) as (l1 & l2 & -> & <-).
  rewrite map_app in Hwf, Hb, Hw. cbn [map] in Hwf, Hb, Hw.
  apply cells_wf_app in Hwf. destruct Hwf as [W1 W2].
  rewrite cells_bytes_app in Hb. apply bytes_at_app in Hb. destruct Hb as [_ Hb].
  rewrite (cells_bytes_length _ W1), cells_size_C8s in Hb.
  cbn [cells_bytes] in Hb. apply bytes_at_app in Hb. destruct Hb as [Hb _].
  rewrite cells_size_app, cells_size_C8s in Hw. cbn [cells_size csize] in Hw.
  split; [split|].
  - split; [exact I | exact I].
  - cbn [cells_bytes]. rewrite app_nil_r. replace (A + 8 * Z.of_nat (length l1)) with (A + Z.of_nat (8 * length l1))
      by lia. exact Hb.
  - destruct Hw as (H0 & H1 & H). cbn [cells_size csize]. split; [lia|]. split; [lia|].
    intros j Hj. replace (A + 8 * Z.of_nat (length l1) + j) with (A + (Z.of_nat (8 * length l1) + j)) by lia.
    apply H. lia.
Qed.

Local Ltac acc_hint ::= acc_zrg.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact
  H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StepF.step ::= mpc; pcnorm; with_code ltac:(fun CA OK => pcnorm; sstep8_1 CA OK).
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __do_fini_items : simpl never.
Local Arguments __libc_exit_fini_items : simpl never.
Local Arguments exit_items : simpl never.
Local Ltac if_lit := lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  let v := eval vm_compute in c in change c with v; cbv iota; pcnorm end.
Local Ltac if_nz := lazymatch goal with
  |- evtF _ _ _ (MS _ _ (if bv_eqb (Z_to_bv 64 ?x) (Z_to_bv 64 0) then _ else _) _ _ _ _) =>
  rewrite (bv_nz x) by lia; cbv iota; pcnorm end.

Section ZDF.
Variable segs : list Segment.
Variable RNG : footprint.
Variables img_lo img_hi glo : Z.
Variables zd d_16 d_60 d_76 c_88 d_96 d_112 : Z.
Hypothesis ZCA : code_at segs zd (fill zd (__do_fini_items d_16 d_60 d_76 c_88 d_96 d_112)).
Hypothesis ZOK : items_okb zd 0 (__do_fini_items d_16 d_60 d_76 c_88 d_96 d_112) = true.
Hypothesis ZCA1 : code_at segs c_88 (fill c_88 [IW 0x00008067]).
Hypothesis ZOK1 : items_okb c_88 0 [IW 0x00008067] = true.
(** The order facts, one boolean that each link proves by computation: the byte at [d_16] and the words at [d_60],
    [d_60 + 8] and [d_76] lie in the box [img_lo, img_hi), below the stack bound [glo]; the words lie below the byte,
    so that the store to the byte keeps them; [d_96 = d_60 + 8]. *)
Hypothesis ZORD :
  ((0 <? img_lo) && ((img_lo <=? d_16) && (d_16 + 1 <=? img_hi)) && ((img_lo <=? d_60) && (d_60 + 16 <=? img_hi))
   && ((img_lo <=? d_76) && (d_76 + 8 <=? img_hi)) && ((img_lo <=? c_88) && (c_88 <? img_hi)) && (img_hi <=? glo)
   && (img_hi <? 2^47) && (d_60 + 16 <=? d_16) && (d_76 + 8 <=? d_16) && (d_96 =? d_60 + 8))%Z = true.

(** __do_fini when its [completed] byte is 0: it sets the byte, calls __cxa_finalize (a [ret]) with the dso handle,
    finds no deregister function and returns.  The walk ends in the continuation [K]. *)
Lemma do_fini_walk :
  forall (K : machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (dso : word),
    stk segs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> glo <= lo ->
    rw_cells segs m d_16 [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m d_60 [C8 (Z_to_bv 64 c_88); C8 (Z_to_bv 64 0)] ->
    rw_cells segs m d_76 [C8 dso] ->
    mem_inv segs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG img_lo (img_hi - img_lo) ->
    (forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch [(bv_unsigned sp - 16, bv_unsigned sp); (d_16, d_16 + 1)] m m' -> wmono segs m m' ->
       mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) ->
       rw_cells segs m' d_16 [C1 (Z_to_bv 8 1)] ->
       rw_cells segs m' d_60 [C8 (Z_to_bv 64 c_88); C8 (Z_to_bv 64 0)] ->
       rw_cells segs m' d_76 [C8 dso] ->
       K (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs))) ->
    evtF segs RNG K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 zd) fc None m (seg_rom segs)).
Proof using segs RNG img_lo img_hi glo zd d_16 d_60 d_76 c_88 d_96 d_112 ZCA ZOK ZCA1 ZOK1 ZORD.
  intros until dso. intros ST LO GLO CPL CXA DSO MI RSTK RIMG KC.
  pose proof ZORD as ZO. clear ZORD. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq in ZO.
  destruct ZO as [[[[[[[[[ZL0 ZR16] ZR60] ZR76] ZC88] ZHG] ZH47] ZS1] ZS2] ->].
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (d_16, d_16 + 1)]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  carve_frame 16%nat ST.
  do 9 step. if_lit.
  do 7 step. if_nz.
  do 10 step. if_lit.
  do 4 step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done.
  eapply KC; [ exact MU | exact WM | exact MI | exact ST | exact CPL | exact CXA | exact DSO ].
Qed.

End ZDF.

(** * (b) __libc_exit_fini: it calls the entries of the .fini_array from the last to the first, then jumps to a
    [ret].  The walk is generic over the array: [es] are the entries at [fs]; entry [i] is called when [Inv (S i)]
    holds and returns with [Inv i], writing in the window [W sp] of its stack pointer [sp] (hypothesis [CALL]). *)
Section ZLEF.
Variable segs : list Segment.
Variable RNG : footprint.
Variables img_lo img_hi glo : Z.
Variables zl d_16 d_20 c_72 : Z.
Hypothesis ZCA : code_at segs zl (fill zl (__libc_exit_fini_items d_16 d_20 c_72)).
Hypothesis ZOK : items_okb zl 0 (__libc_exit_fini_items d_16 d_20 c_72) = true.
Hypothesis ZCA1 : code_at segs c_72 (fill c_72 [IW 0x00008067]).
Hypothesis ZOK1 : items_okb c_72 0 [IW 0x00008067] = true.
Variable es : list Z.
Variable fs : Z.
Variable W : Z -> list ivl.
Variable D : Z.
Variable Inv : nat -> (word -> option byte) -> Prop.
(** The order facts: the two words at [d_16] (the array's end, then its start), the [ret] and the array lie in the
    box; each entry is an even address in the box. *)
Hypothesis ZORD :
  ((0 <? img_lo) && ((img_lo <=? d_16) && (d_16 + 16 <=? img_hi)) && (d_20 =? d_16 + 8)
   && ((img_lo <=? c_72) && (c_72 + 4 <=? img_hi))
   && ((img_lo <=? fs) && (fs + 8 * Z.of_nat (length es) <=? img_hi)) && (img_hi <=? glo) && (img_hi <? 2^47)
   && (0 <=? D) && forallb (fun e => (img_lo <=? e) && (e <? img_hi) && (e mod 2 =? 0)) es)%Z = true.
Hypothesis CALL : forall (i : nat) (e : Z), nth_error es i = Some e -> cps_call segs RNG glo e D W (Inv (S i)) (Inv i).

(** The loop, at its head with [a0 = fs + 8 k]: the entries [k - 1], ..., [0] are still to be called. *)
Lemma lef_loop :
  forall (k : nat) (K : machine_state -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (jb : list byte)
         (rx t0 t1 t2 sx a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mc : word -> option byte),
    (1 <= k <= length es)%nat ->
    stk segs mc lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp + -32 - D -> glo <= lo ->
    rw_cells segs mc (bv_unsigned sp + -32) [CB 8 jb; C8 s1; C8 s0; C8 ra] ->
    rw_cells segs mc fs (map (fun e => C8 (Z_to_bv 64 e)) es) ->
    Inv k mc -> mem_inv segs mc ->
    munch ((bv_unsigned sp + -32, bv_unsigned sp) :: W (bv_unsigned sp + -32)) m mc -> wmono segs m mc ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG img_lo (img_hi - img_lo) ->
    disjoint_from (W (bv_unsigned sp + -32)) (bv_unsigned sp + -32) 32 ->
    disjoint_from (W (bv_unsigned sp + -32)) fs (8 * Z.of_nat (length es)) ->
    (forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch ((bv_unsigned sp + -32, bv_unsigned sp) :: W (bv_unsigned sp + -32)) m m' -> wmono segs m m' ->
       mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) -> Inv 0 m' ->
       K (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs))) ->
    evtF segs RNG K
      (MS (mkR rx (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 fs) sx
               (Z_to_bv 64 (fs + 8 * Z.of_nat k)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (zl + 36)) fc None mc (seg_rom segs)).
Proof using segs RNG img_lo img_hi glo zl d_16 d_20 c_72 ZCA ZOK ZCA1 ZOK1 es fs W D Inv ZORD CALL.
  induction k as [|k IH]; intros until mc; intros HK ST LO GLO FR ARR INV MI MU WM RSTK RIMG DFR DAR KC;
    [ lia | ].
  pose proof ZORD as ZO. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq in ZO.
  destruct ZO as [[[[[[[[ZL0 ZR16] ED20] ZC72] ZRFS] ZHG] ZH47] ZD0] ZEV].
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct (nth_error es k) as [e|] eqn:NE; [| apply nth_error_None in NE; lia].
  pose proof (rw_cells_slot segs mc fs es k e ARR NE) as SL.
  lazymatch type of ARR with ?T => change T with (sf_hide T) in ARR end.
  replace (fs + 8 * Z.of_nat (S k)) with (fs + 8 * Z.of_nat k + 8) by lia.
  remember (fs + 8 * Z.of_nat k) as q eqn:EQ.
  do 3 step.
  assert (EE : img_lo <= e < img_hi /\ e mod 2 = 0).
  { pose proof (proj1 (forallb_forall _ es) ZEV e (nth_error_In es k NE)) as H. cbv beta in H.
    rewrite !Bool.andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq in H. destruct H as [[H1 H2] H3]. lia. }
  rewrite (ret_pc_even e) by lia.
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
  apply (evtF_cut segs RNG (evtF segs RNG K) K); [| intros ms' H; exact H].
  eapply (CALL k e NE); rewrite ?ESP;
    [ exact INV | exact ST | lia | exact GLO | exact MI | eapply rng_sub'; [exact RSTK | lia] | ].
  intros t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MUc WMc MIc STc INVc.
  unfold sf_hide in ARR.
  pose proof (rw_cells_transport segs _ mc m' _ _ FR MUc WMc DFR) as FR'.
  pose proof (rw_cells_transport segs _ mc m' _ _ ARR MUc WMc
                ltac:(rewrite cells_size_C8s, Nat2Z.inj_mul; exact DAR)) as ARR'.
  pose proof (munch_trans _ m mc m' MU
    (munch_weaken (W (bv_unsigned sp + -32)) ((bv_unsigned sp + -32, bv_unsigned sp) :: W (bv_unsigned sp + -32))
       mc m' ltac:(unfold sub_fp; intros x [_ H]; exact H) MUc)) as MU'.
  pose proof (wmono_trans segs m mc m' WM WMc) as WM'.
  clear FR ARR MU WM ST MI INV SL MUc WMc.
  ret_norm.
  do 2 step.
  rewrite bv_ltu_Z, !unsigned_lit by lia.
  destruct (Nat.eq_dec k 0) as [-> | NZ].
  - subst q. replace (fs <? fs + 8 * Z.of_nat 0) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota. pcnorm.
    do 6 step.
    release_frame FR' STc (bv_unsigned sp).
    apply evtF_done.
    eapply KC; [exact MU' | exact WM' | exact MIc | exact STc | exact INVc].
  - replace (fs <? q) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota. pcnorm.
    subst q.
    eapply IH; [lia | exact STc | exact LO | exact GLO | exact FR' | exact ARR' | exact INVc | exact MIc | exact MU'
               | exact WM' | exact RSTK | exact RIMG | exact DFR | exact DAR | exact KC].
Qed.

Lemma lef_walk :
  forall (K : machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
    stk segs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 - D -> glo <= lo ->
    rw_cells segs m d_16 [C8 (Z_to_bv 64 (fs + 8 * Z.of_nat (length es))); C8 (Z_to_bv 64 fs)] ->
    rw_cells segs m fs (map (fun e => C8 (Z_to_bv 64 e)) es) ->
    Inv (length es) m -> mem_inv segs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG img_lo (img_hi - img_lo) ->
    disjoint_from (W (bv_unsigned sp - 32)) (bv_unsigned sp - 32) 32 ->
    disjoint_from (W (bv_unsigned sp - 32)) fs (8 * Z.of_nat (length es)) ->
    (forall k m1 m2, Inv k m1 -> munch [(bv_unsigned sp - 32, bv_unsigned sp)] m1 m2 -> wmono segs m1 m2 -> Inv k m2) ->
    (forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch ((bv_unsigned sp - 32, bv_unsigned sp) :: W (bv_unsigned sp - 32)) m m' -> wmono segs m m' ->
       mem_inv segs m' -> stk segs m' lo (bv_unsigned sp) -> Inv 0 m' ->
       K (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom segs))) ->
    evtF segs RNG K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 zl) fc None m (seg_rom segs)).
Proof using segs RNG img_lo img_hi glo zl d_16 d_20 c_72 ZCA ZOK ZCA1 ZOK1 es fs W D Inv ZORD CALL.
  intros until lo. intros ST LO GLO FA ARR INV MI RSTK RIMG DFR DAR INVF KC.
  pose proof ZORD as ZO. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq in ZO.
  destruct ZO as [[[[[[[[ZL0 ZR16] ED20] ZC72] ZRFS] ZHG] ZH47] ZD0] ZEV].
  pose proof (rw_cells_slot segs m d_16 [fs + 8 * Z.of_nat (length es); fs] 1 fs FA eq_refl) as FA2.
  replace (d_16 + 8 * Z.of_nat 1) with d_20 in FA2 by lia.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl ((bv_unsigned sp - 32, bv_unsigned sp) :: W (bv_unsigned sp - 32))%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MUF.
  lazymatch type of ARR with ?T => change T with (sf_hide T) in ARR end.
  carve_frame 32%nat ST.
  do 9 step.
  rewrite bv_ltu_Z, !unsigned_lit by lia.
  pose proof (INVF _ m m0 INV MUF WM) as INV0.
  unfold sf_hide in ARR.
  pose proof (rw_cells_transport segs _ m m0 _ _ ARR MUF WM
                ltac:(rewrite cells_size_C8s; cbn [disjoint_from]; lia)) as ARR0.
  clear INV ARR MUF INVF.
  destruct (Nat.eq_dec (length es) 0) as [E0 | NZ].
  - rewrite E0 in INV0 |- *.
    replace (fs <? fs + 8 * Z.of_nat 0) with false by (symmetry; apply Z.ltb_ge; lia).
    cbv beta iota delta [negb]. pcnorm.
    do 6 step.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done.
    eapply KC; [exact MU | exact WM | exact MI | exact ST | exact INV0].
  - replace (fs <? fs + 8 * Z.of_nat (length es)) with true by (symmetry; apply Z.ltb_lt; lia).
    cbv beta iota delta [negb]. pcnorm.
    eapply lef_loop; [lia | exact ST | lia | exact GLO | exact FR | exact ARR0 | exact INV0 | exact MI | exact MU
                     | exact WM | exact RSTK | exact RIMG | exact DFR | exact DAR | exact KC].
Qed.

End ZLEF.

(** * (a) exit: it takes exit_lock with the thread's id, calls __funcs_on_exit and __libc_exit_fini, then calls
    __stdio_exit; the walk ends at that call.  The two callees are hypotheses: [FOE] from [P1] to [P2], [LEF] from
    [P2] to [P3]. *)
Section ZEX.
Variable segs : list Segment.
Variable RNG : footprint.
Variables img_lo img_hi glo : Z.
Variables ze d_24 s___funcs_on_exit s_libc_exit_fini s___stdio_exit_needed s__Exit rtp : Z.
Hypothesis ZCA :
  code_at segs ze (fill ze (exit_items d_24 s___funcs_on_exit s_libc_exit_fini s___stdio_exit_needed s__Exit)).
Hypothesis ZOK :
  items_okb ze 0 (exit_items d_24 s___funcs_on_exit s_libc_exit_fini s___stdio_exit_needed s__Exit) = true.
Variables DF DL : Z.
Variables WF WL : Z -> list ivl.
Variables P1 P2 P3 : (word -> option byte) -> Prop.
(** The order facts: the thread's id at [rtp - 168] and exit_lock at [d_24], in this order, lie in the box. *)
Hypothesis ZORD :
  ((0 <? img_lo) && ((img_lo <=? d_24) && (d_24 + 4 <=? img_hi))
   && ((img_lo <=? rtp - 168) && (rtp - 164 <=? img_hi)) && (rtp - 164 <=? d_24)
   && (img_hi <=? glo) && (img_hi <? 2^47) && (0 <=? DF) && (0 <=? DL) && (d_24 mod 4 =? 0))%Z = true.
Hypothesis FOE : cps_call segs RNG glo s___funcs_on_exit DF WF P1 P2.
Hypothesis LEF : cps_call segs RNG glo s_libc_exit_fini DL WL P2 P3.

Lemma exit_walk :
  forall (K : machine_state -> Prop)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo code t : Z),
    stk segs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp + -16 - DF -> lo <= bv_unsigned sp + -16 - DL ->
    glo <= lo -> tp = Z_to_bv 64 rtp -> a0 = Z_to_bv 64 code -> 0 < t < 4194304 ->
    rw_cells segs m (rtp - 168) [C4 (Z_to_bv 64 t)] -> rw_cells segs m d_24 [C4 (Z_to_bv 64 0)] ->
    P1 m -> mem_inv segs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG img_lo (img_hi - img_lo) ->
    (forall m1 m2, P1 m1 -> munch [(bv_unsigned sp + -16, bv_unsigned sp); (d_24, d_24 + 4)] m1 m2 ->
       wmono segs m1 m2 -> P1 m2) ->
    disjoint_from (WF (bv_unsigned sp + -16)) (bv_unsigned sp + -16) 16 ->
    disjoint_from (WF (bv_unsigned sp + -16)) d_24 4 -> disjoint_from (WF (bv_unsigned sp + -16)) (rtp - 168) 4 ->
    disjoint_from (WL (bv_unsigned sp + -16)) (bv_unsigned sp + -16) 16 ->
    disjoint_from (WL (bv_unsigned sp + -16)) d_24 4 -> disjoint_from (WL (bv_unsigned sp + -16)) (rtp - 168) 4 ->
    (forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
       munch ((bv_unsigned sp + -16, bv_unsigned sp) :: (d_24, d_24 + 4)
                :: WF (bv_unsigned sp + -16) ++ WL (bv_unsigned sp + -16)) m m' ->
       wmono segs m m' -> mem_inv segs m' -> stk segs m' lo (bv_unsigned sp + -16) ->
       rw_cells segs m' (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
       rw_cells segs m' (rtp - 168) [C4 (Z_to_bv 64 t)] -> rw_cells segs m' d_24 [C4 (Z_to_bv 64 t)] -> P3 m' ->
       K (MS (mkR (Z_to_bv 64 (ze + 108)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0' t1' t2' (Z_to_bv 64 code) s1
                a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 s___stdio_exit_needed) fc None m' (seg_rom segs))) ->
    evtF segs RNG K
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 ze) fc None m (seg_rom segs)).
Proof using segs RNG img_lo img_hi glo ze d_24 s___funcs_on_exit s_libc_exit_fini s___stdio_exit_needed s__Exit rtp
  ZCA ZOK DF DL WF WL P1 P2 P3 ZORD FOE LEF.
  intros until t. intros ST LOF LOL GLO -> -> HT TID EXL HP1 MI RSTK RIMG P1F DF1 DF2 DF3 DL1 DL2 DL3 KC.
  pose proof ZORD as ZO. clear ZORD. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq in ZO.
  destruct ZO as [[[[[[[[ZL0 ZR24] ZRT] ZST] ZHG] ZH47] ZDF] ZDL] ZA24].
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl ((bv_unsigned sp + -16, bv_unsigned sp) :: (d_24, d_24 + 4)
                            :: WF (bv_unsigned sp + -16) ++ WL (bv_unsigned sp + -16))%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp + -16, bv_unsigned sp); (d_24, d_24 + 4)]%Z m) as MUF.
  carve_frame 16%nat ST.
  do 5 step.
  replace (rtp - 168) with (rtp + -168) in TID by lia.
  step.
  replace (sx32 (Z_to_bv 64 t)) with (Z_to_bv 64 t)
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply bv_swrap_small;
        unfold bv_half_modulus, bv_modulus; cbn; lia).
  do 4 step. if_lit.
  do 2 step. if_lit.
  replace (sx32 (Z_to_bv 64 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  do 2 step.
  replace (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 t)) with false
    by (symmetry; unfold bv_eqb; rewrite !unsigned_lit by zg5; apply Z.eqb_neq; lia).
  cbv iota. pcnorm.
  step. if_lit.
  do 2 step.
  pose proof (P1F m m0 HP1 MUF WM) as HP1'. clear HP1 P1F MUF.
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  replace (rtp + -168) with (rtp - 168) in TID by lia.
  (* __funcs_on_exit *)
  apply (evtF_cut segs RNG (evtF segs RNG K) K); [| intros ms' H; exact H].
  eapply FOE; rewrite ?ESP;
    [ exact HP1' | exact ST | lia | exact GLO | exact MI | eapply rng_sub'; [exact RSTK | lia] | ].
  intros t0x t1x t2x a0x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x m2 MU2 WM2 MI2 ST2 HP2.
  pose proof (rw_cells_transport segs _ m0 m2 _ _ FR MU2 WM2 DF1) as FR2.
  pose proof (rw_cells_transport segs _ m0 m2 _ _ TID MU2 WM2 DF3) as TID2.
  pose proof (rw_cells_transport segs _ m0 m2 _ _ EXL MU2 WM2 DF2) as EXL2.
  pose proof (munch_trans _ m m0 m2 MU
    (munch_weaken (WF (bv_unsigned sp + -16)) ((bv_unsigned sp + -16, bv_unsigned sp) :: (d_24, d_24 + 4)
                     :: WF (bv_unsigned sp + -16) ++ WL (bv_unsigned sp + -16)) m0 m2
       ltac:(unfold sub_fp; intros x [_ [_ H]]; exact (proj1 (outside_app _ _ x H))) MU2)) as MU2'.
  pose proof (wmono_trans segs m m0 m2 WM WM2) as WM2'.
  clear FR TID EXL MU WM MU2 WM2 ST MI HP1'.
  ret_norm.
  step.
  (* __libc_exit_fini *)
  apply (evtF_cut segs RNG (evtF segs RNG K) K); [| intros ms' H; exact H].
  eapply LEF; rewrite ?ESP;
    [ exact HP2 | exact ST2 | lia | exact GLO | exact MI2 | eapply rng_sub'; [exact RSTK | lia] | ].
  intros t0y t1y t2y a0y a1y a2y a3y a4y a5y a6y a7y t3y t4y t5y t6y m3 MU3 WM3 MI3 ST3 HP3.
  pose proof (rw_cells_transport segs _ m2 m3 _ _ FR2 MU3 WM3 DL1) as FR3.
  pose proof (rw_cells_transport segs _ m2 m3 _ _ TID2 MU3 WM3 DL3) as TID3.
  pose proof (rw_cells_transport segs _ m2 m3 _ _ EXL2 MU3 WM3 DL2) as EXL3.
  pose proof (munch_trans _ m m2 m3 MU2'
    (munch_weaken (WL (bv_unsigned sp + -16)) ((bv_unsigned sp + -16, bv_unsigned sp) :: (d_24, d_24 + 4)
                     :: WF (bv_unsigned sp + -16) ++ WL (bv_unsigned sp + -16)) m2 m3
       ltac:(unfold sub_fp; intros x [_ [_ H]]; exact (proj2 (outside_app _ _ x H))) MU3)) as MU3'.
  pose proof (wmono_trans segs m m2 m3 WM2' WM3) as WM3'.
  ret_norm.
  step.
  apply evtF_done.
  eapply KC; [exact MU3' | exact WM3' | exact MI3 | exact ST3 | exact FR3 | exact TID3 | exact EXL3 | exact HP3].
Qed.

End ZEX.

(** * exit's ASan top: the statement of [aexit_prefix_spec] (AsanW/AExit.v, module AExit of BothW/BothExit.v) over field
    Variables

    The [p5_] definitions are the definitions of these two, with
    [asegs] / [bsegs] as [segs] and each address as the field
    Variable (or the parameter [k1] to [k6]) that A/Prog/exit_c.v puts in its place. *)
Definition p5_MDTOR_DEPTH : Z := 1024.
Definition p5_MDTOR_W (s____asan_globals_registered s___do_init___initialized s_allow_after_dynamic_init k1 k2 k3 k4 k5
    k6 : Z) : list (Z * Z) :=
  [(s____asan_globals_registered, s___do_init___initialized);
   (s_allow_after_dynamic_init + 64, s_allow_after_dynamic_init + 72); (k1, k2); (k3, k4); (k5, k6)]%Z.

Definition p5_module_dtor_post (segs : list Segment) (s____asan_globals_registered s___do_init___initialized
    s_allow_after_dynamic_init k1 k2 k3 k4 k5 k6 : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 1024, bv_unsigned sp); (s____asan_globals_registered, s___do_init___initialized);
              (s_allow_after_dynamic_init + 64, s_allow_after_dynamic_init + 72); (k1, k2); (k3, k4); (k5, k6)]%Z
         m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp).

Definition p5_module_dtor_stmt (segs : list Segment) (s____asan_globals_registered s___do_init___initialized
    s_allow_after_dynamic_init k1 k2 k3 k4 k5 k6 s_asan_module_dtor : Z) (PRE : (word -> option byte) -> Prop) : Prop :=
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z),
    PRE m ->
    stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - p5_MDTOR_DEPTH) -> (KHIGH <= lo) ->
    mem_inv segs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG 0x10000 0x5e7000 ->
    Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv))
      (p5_MDTOR_W s____asan_globals_registered s___do_init___initialized s_allow_after_dynamic_init k1 k2 k3 k4
         k5 k6) ->
    evtF segs RNG (p5_module_dtor_post segs s____asan_globals_registered s___do_init___initialized
                     s_allow_after_dynamic_init k1 k2 k3 k4 k5 k6 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
                     lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s_asan_module_dtor) fc None m (seg_rom segs)).

Definition p5_AEXIT_W1 (s_exit_exit_lock s_finished_atexit s___do_fini___finalized : Z) (sp : Z) : list (Z * Z) :=
  [(sp - 48 - p5_MDTOR_DEPTH, sp); (s_exit_exit_lock, s_exit_exit_lock + 4);
   (s_finished_atexit, s_finished_atexit + 24);
   (s___do_fini___finalized, s___do_fini___finalized + 1)]%Z.

Definition p5_aexit_prefix_post (segs : list Segment) (s_exit s____environ s___stdio_exit s_exit_exit_lock
    s_finished_atexit s___do_fini___finalized s____asan_globals_registered s___do_init___initialized
    s_allow_after_dynamic_init k1 k2 k3 k4 k5 k6 : Z) (sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (lo code t : Z) (ra : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 (s_exit + 108)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 (s____environ + 208))
                 t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s___stdio_exit) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48 - 1024, bv_unsigned sp); (s_exit_exit_lock, s_exit_exit_lock + 4);
              (s_finished_atexit, s_finished_atexit + 24); (s___do_fini___finalized, s___do_fini___finalized + 1);
              (s____asan_globals_registered, s___do_init___initialized);
              (s_allow_after_dynamic_init + 64, s_allow_after_dynamic_init + 72); (k1, k2); (k3, k4); (k5, k6)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -16)
    /\ rw_cells segs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ rw_cells segs m' (s____environ + 40) [C4 (Z_to_bv 64 t)]
    /\ rw_cells segs m' s_exit_exit_lock [C4 (Z_to_bv 64 t)]
    /\ rw_cells segs m' s___do_fini___finalized [C1 (Z_to_bv 8 1)].

(** An order boolean: proved from linear facts ([zb]), or split into them ([zsplit]). *)
Local Ltac zb := cbn [forallb length];
  repeat lazymatch goal with
  | |- andb _ _ = true => apply andb_true_intro; split
  | |- (_ <=? _)%Z = true => apply Z.leb_le
  | |- (_ <? _)%Z = true => apply Z.ltb_lt
  | |- (_ =? _)%Z = true => apply Z.eqb_eq
  end; first [reflexivity | assumption | zg5].
Local Ltac zatom H := first [apply Z.leb_le in H | apply Z.ltb_lt in H | apply Z.eqb_eq in H | idtac].
Local Ltac zsplit H := lazymatch type of H with
  | andb _ _ = true => apply andb_prop in H; let H2 := fresh "ZO" in destruct H as [H H2]; zatom H2; zsplit H
  | _ => zatom H
  end.
(** A cell kept across a write window. *)
Local Ltac tr H MU WM := eapply (rw_cells_transport _ _ _ _ _ _ H MU WM); cbn [disjoint_from cells_size csize];
  repeat split; lia.
Local Ltac sub_lia := unfold sub_fp; cbn [outside app]; intros; lia.

Section ZEXA.
Variable segs : list Segment.
(** The fields of [AsanS.t] that exit's walk uses, the parameters [k1] to [k6] of A/Prog/exit_c.v, and the item
    parameters of __libc_exit_fini ([d_20], [c_72]) and __do_fini ([d_96], [d_112]). *)
Variables s_exit s____environ s_exit_exit_lock s___funcs_on_exit s___libc_exit_fini s___stdio_exit s__Exit : Z.
Variables s___libc s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE s_finished_atexit s_oft_in_callback : Z.
Variables g__ZL7preinit s__ZL7preinit x_fini_array s_asan_module_dtor s___do_fini s___do_fini___finalized : Z.
Variables g___cxa_finalize s___cxa_finalize s___dso_handle : Z.
Variables s____asan_globals_registered s___do_init___initialized s_allow_after_dynamic_init : Z.
Variables k1 k2 k3 k4 k5 k6 : Z.
Variables d_20 c_72 d_96 d_112 : Z.
(** Kit Variables: each build's [AATX_N], [atx_addr], [atx_exit], [funcs_on_exitA_post] and [funcs_on_exit_specA_stmt]
    (AsanW/AF_atexit.v, module AF_atexit of BothW/BothExit.v), with three defining equations and the lemma
    [atx_exit_munch]. *)
Variable AATX_N : Z.
Variable atx_addr : Z -> Prop.
Variable atx_exit : (word -> option byte) -> Prop.
Variable foe_post : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> word -> bvmap 5 word -> bv 32 -> Z -> (word -> option byte) -> machine_state -> Prop.
Variable foe_stmt : Prop.
Hypothesis ADDR_eq : atx_addr = fun a : Z => (s_finished_atexit <= a < s_finished_atexit + AATX_N)
                                           \/ (s_oft_in_callback <= a < s_oft_in_callback + 1).
Hypothesis ATXM : forall W m m', munch W m m' -> wmono segs m m' -> (forall a, atx_addr a -> outside W a) ->
  atx_exit m -> atx_exit m'.
Hypothesis FOEP_eq : foe_post =
  fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
      (m : word -> option byte) (ms' : machine_state) =>
  exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (s_finished_atexit, s_finished_atexit + 24)] m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp).
Hypothesis FOE_eq : foe_stmt =
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (cdt thr sec : byte) (tm1 : word),
    stk segs m lo (bv_unsigned sp) ->
    atx_exit m ->
    rw_cells segs m s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    rw_cells segs m s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)] ->
    mem_inv segs m ->
    (lo <= bv_unsigned sp - 48)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG 0x10000 0x5e7000 ->
    evtF segs RNG (foe_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s___funcs_on_exit) fc None m (seg_rom segs)).
(** The code of exit, __libc_exit_fini, the [ret] it jumps to, __do_fini and __cxa_finalize. *)
Hypothesis ZC_EX :
  code_ok segs s_exit (exit_items s_exit_exit_lock s___funcs_on_exit s___libc_exit_fini s___stdio_exit s__Exit).
Hypothesis ZC_LEF : code_ok segs s___libc_exit_fini (__libc_exit_fini_items g__ZL7preinit d_20 c_72).
Hypothesis ZC_R72 : code_ok segs c_72 [IW 0x00008067].
Hypothesis ZC_DF : code_ok segs s___do_fini
  (__do_fini_items s___do_fini___finalized g___cxa_finalize s___dso_handle s___cxa_finalize d_96 d_112).
Hypothesis ZC_CXA : code_ok segs s___cxa_finalize [IW 0x00008067].
(** The order facts, one boolean that each link proves by computation: the code addresses lie in the box
    [0x10000, 0x5f7000) (the two entries of the .fini_array even); the data lie in this order: the .fini_array (whose
    end is [s__ZL7preinit]), the cells at [g__ZL7preinit], [g___cxa_finalize] and [s___dso_handle], then the parts
    of module_dtor's window [s____asan_globals_registered] to [s___do_init___initialized], then the finalized byte,
    then [s_allow_after_dynamic_init + 64] to [+ 72], the sancov flag and [s_oft_in_callback] (each before
    exit_lock), the thread's id at [s____environ + 40], the atexit cells ([AATX_N] bytes, at least 24), exit_lock
    (4-aligned), [s___libc] (12 bytes), the box's end; then [k1] to [k6], then [KHIGH]; and the equations
    [d_20 = g__ZL7preinit + 8] and [d_96 = g___cxa_finalize + 8]. *)
Hypothesis ZORD :
  ((0x10000 <=? s_exit) && (s_exit + 116 <=? 0x5f7000) && (0x10000 <=? s___libc_exit_fini)
   && (s___libc_exit_fini <? 0x5f7000) && (0x10000 <=? c_72) && (c_72 + 4 <=? 0x5f7000)
   && (0x10000 <=? s___do_fini) && (s___do_fini <? 0x5f7000) && (s___do_fini mod 2 =? 0)
   && (0x10000 <=? s_asan_module_dtor) && (s_asan_module_dtor <? 0x5f7000) && (s_asan_module_dtor mod 2 =? 0)
   && (0x10000 <=? s___cxa_finalize) && (s___cxa_finalize <? 0x5f7000)
   && (0x10000 <=? x_fini_array) && (s__ZL7preinit =? x_fini_array + 16)
   && (0x10000 <=? g__ZL7preinit) && (0x10000 <=? g___cxa_finalize) && (0x10000 <=? s___dso_handle)
   && (s__ZL7preinit <=? s____asan_globals_registered) && (g__ZL7preinit + 16 <=? s____asan_globals_registered)
   && (g___cxa_finalize + 16 <=? s____asan_globals_registered) && (s___dso_handle + 8 <=? s____asan_globals_registered)
   && (s____asan_globals_registered <=? s___do_init___initialized)
   && (s___do_init___initialized <=? s___do_fini___finalized)
   && (s___do_fini___finalized + 1 <=? s_allow_after_dynamic_init + 64)
   && (s_allow_after_dynamic_init + 72 <=? s____environ + 40)
   && (s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE + 1 <=? s_exit_exit_lock)
   && (0x10000 <=? s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE)
   && (s_oft_in_callback + 1 <=? s_exit_exit_lock) && (0x10000 <=? s_oft_in_callback)
   && (s____environ + 44 <=? s_finished_atexit) && (24 <=? AATX_N)
   && (s_finished_atexit + AATX_N <=? s_exit_exit_lock) && (s_exit_exit_lock mod 4 =? 0)
   && (s_exit_exit_lock + 4 <=? s___libc) && (s___libc + 12 <=? 0x5f7000)
   && (0x5f7000 <=? k1) && (k1 <=? k2) && (k2 <=? k3) && (k3 <=? k4) && (k4 <=? k5) && (k5 <=? k6) && (k6 <=? KHIGH)
   && (d_20 =? g__ZL7preinit + 8) && (d_96 =? g___cxa_finalize + 8))%Z = true.

Lemma aexit_top : forall PRE : (word -> option byte) -> Prop,
  p5_module_dtor_stmt segs s____asan_globals_registered s___do_init___initialized s_allow_after_dynamic_init k1 k2 k3 k4
    k5 k6 s_asan_module_dtor PRE ->
  (forall sp m m', PRE m -> (KHIGH <= sp - 48 - p5_MDTOR_DEPTH)%Z ->
     munch (p5_AEXIT_W1 s_exit_exit_lock s_finished_atexit s___do_fini___finalized sp) m m' -> wmono segs m m' ->
     PRE m') ->
  foe_stmt ->
  forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (cdt thr sec : byte) (tm1 dso : word),
    PRE m ->
    stk segs m lo (bv_unsigned sp) ->
    rw_cells segs m (s____environ + 40) [C4 (Z_to_bv 64 t)] ->
    rw_cells segs m s_exit_exit_lock [C4 (Z_to_bv 64 0)] ->
    rw_cells segs m s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    atx_exit m ->
    rw_cells segs m s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m g__ZL7preinit [C8 (Z_to_bv 64 s__ZL7preinit); C8 (Z_to_bv 64 x_fini_array)] ->
    rw_cells segs m x_fini_array [C8 (Z_to_bv 64 s_asan_module_dtor); C8 (Z_to_bv 64 s___do_fini)] ->
    rw_cells segs m s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
    rw_cells segs m g___cxa_finalize [C8 (Z_to_bv 64 s___cxa_finalize); C8 (Z_to_bv 64 0)] ->
    rw_cells segs m s___dso_handle [C8 dso] ->
    mem_inv segs m ->
    tp = Z_to_bv 64 (s____environ + 208) -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 48 - p5_MDTOR_DEPTH)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG 0x10000 0x5e7000 ->
    Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv))
      (p5_MDTOR_W s____asan_globals_registered s___do_init___initialized s_allow_after_dynamic_init k1 k2 k3 k4
         k5 k6) ->
    evtF segs RNG (p5_aexit_prefix_post segs s_exit s____environ s___stdio_exit s_exit_exit_lock s_finished_atexit
                     s___do_fini___finalized s____asan_globals_registered s___do_init___initialized
                     s_allow_after_dynamic_init k1 k2 k3 k4 k5 k6 sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
                     code t ra m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 s_exit) fc None m (seg_rom segs)).
Proof using All.
  intros PRE MDTOR PRE_frame FOE RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 F fc m lo code t cdt thr sec tm1 dso.
  intros HPRE ST TID EXL LIBC ATX COV GF FA FIN GCX DSO MI -> -> HT LO KH RSTK RIMG RW.
  pose proof ZORD as ZO. zsplit ZO.
  unfold p5_MDTOR_DEPTH in LO, PRE_frame. unfold p5_module_dtor_stmt in MDTOR. rewrite FOE_eq in FOE.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct ZC_EX as [ZCA_EX ZOK_EX]. destruct ZC_LEF as [ZCA_LEF ZOK_LEF]. destruct ZC_R72 as [ZCA_R72 ZOK_R72].
  destruct ZC_DF as [ZCA_DF ZOK_DF]. destruct ZC_CXA as [ZCA_CXA ZOK_CXA].
  (* the memory facts before, between and after the two calls of exit *)
  set (P2 := fun mm : word -> option byte =>
    PRE mm /\ rw_cells segs mm g__ZL7preinit [C8 (Z_to_bv 64 s__ZL7preinit); C8 (Z_to_bv 64 x_fini_array)]
    /\ rw_cells segs mm x_fini_array [C8 (Z_to_bv 64 s_asan_module_dtor); C8 (Z_to_bv 64 s___do_fini)]
    /\ rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells segs mm g___cxa_finalize [C8 (Z_to_bv 64 s___cxa_finalize); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs mm s___dso_handle [C8 dso]).
  set (P1 := fun mm : word -> option byte =>
    atx_exit mm /\ rw_cells segs mm s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ rw_cells segs mm s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)] /\ P2 mm).
  set (P3 := fun mm : word -> option byte => rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 1)]).
  set (W := fun s : Z => (s - 1024, s) :: (s___do_fini___finalized, s___do_fini___finalized + 1)
    :: p5_MDTOR_W s____asan_globals_registered s___do_init___initialized s_allow_after_dynamic_init k1 k2 k3 k4 k5 k6).
  set (Inv := fun (k : nat) (mm : word -> option byte) => match k with
    | O => rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 1)]
    | S O => PRE mm /\ rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 1)]
    | _ => PRE mm /\ rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 0)]
           /\ rw_cells segs mm g___cxa_finalize [C8 (Z_to_bv 64 s___cxa_finalize); C8 (Z_to_bv 64 0)]
           /\ rw_cells segs mm s___dso_handle [C8 dso]
    end).
  (* __funcs_on_exit, from its kit statement *)
  assert (CF : cps_call segs RNG KHIGH s___funcs_on_exit 1056
                 (fun s => [(s - 48, s); (s_finished_atexit, s_finished_atexit + 24)]) P1 P2).
  { intros K ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10'
      s11' t3' t4' t5' t6' F' fc' mm lo' (HA & HL & HC & HP & Y1 & Y2 & Y3 & Y4 & Y5) ST' LO' GLO' MI' RSTK' KC.
    pose proof (bv_unsigned_in_range 64 sp') as RSP'. unfold bv_modulus in RSP'. cbn in RSP'.
    apply (evtF_cut segs RNG (foe_post ra' sp' gp' tp' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' F' fc' lo' mm)
             K).
    - eapply FOE; [exact ST' | exact HA | exact HL | exact HC | exact MI' | lia | lia | exact RSTK' | exact RIMG].
    - intros ms' PO. rewrite FOEP_eq in PO.
      destruct PO as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & mm' & -> & MU
                      & WM & MI2 & ST2).
      apply evtF_done. apply KC; [exact MU | exact WM | exact MI2 | exact ST2 |].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      + eapply (PRE_frame (bv_unsigned sp' + 16)); [exact HP | lia | | exact WM].
        eapply munch_weaken; [| exact MU]. unfold p5_AEXIT_W1, p5_MDTOR_DEPTH. sub_lia.
      + tr Y1 MU WM.
      + tr Y2 MU WM.
      + tr Y3 MU WM.
      + tr Y4 MU WM.
      + tr Y5 MU WM. }
  (* __libc_exit_fini over the .fini_array [module_dtor; __do_fini] *)
  assert (CL : cps_call segs RNG KHIGH s___libc_exit_fini 1056 (fun s => (s - 32, s) :: W (s - 32)) P2 P3).
  { intros K ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10'
      s11' t3' t4' t5' t6' F' fc' mm lo' (HP & Y1 & Y2 & Y3 & Y4 & Y5) ST' LO' GLO' MI' RSTK' KC.
    pose proof (bv_unsigned_in_range 64 sp') as RSP'. unfold bv_modulus in RSP'. cbn in RSP'.
    assert (CALL : forall (i : nat) (e : Z), nth_error [s_asan_module_dtor; s___do_fini] i = Some e ->
                     cps_call segs RNG KHIGH e 1024 W (Inv (S i)) (Inv i)).
    { intros [|[|i]] e NE; cbn [nth_error] in NE;
        [ injection NE as <- | injection NE as <- | destruct i; discriminate NE ].
      - (* module_dtor *)
        intros K2 rb sb gb tb u0 u1 u2 r0 r1 b0 b1 b2 b3 b4 b5 b6 b7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 u3 u4 u5 u6 Fb fcb
          mb lb (HPb & HF) STb LOb GLOb MIb RSTKb KCb.
        apply (evtF_cut segs RNG (p5_module_dtor_post segs s____asan_globals_registered s___do_init___initialized
                 s_allow_after_dynamic_init k1 k2 k3 k4 k5 k6 rb sb gb tb r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11
                 Fb fcb lb
                 mb) K2).
        + eapply MDTOR; [exact HPb | exact STb | unfold p5_MDTOR_DEPTH; lia | lia | exact MIb | exact RSTKb
                        | exact RIMG | exact RW].
        + intros ms' PO. unfold p5_module_dtor_post in PO.
          destruct PO as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & mb' & -> & MU
                          & WM & MI2 & ST2).
          apply evtF_done. apply KCb; [| exact WM | exact MI2 | exact ST2 | ].
          * eapply munch_weaken; [| exact MU]. unfold W, p5_MDTOR_W. sub_lia.
          * cbv beta iota. tr HF MU WM.
      - (* __do_fini *)
        intros K2 rb sb gb tb u0 u1 u2 r0 r1 b0 b1 b2 b3 b4 b5 b6 b7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 u3 u4 u5 u6 Fb fcb
          mb lb (HPb & HF & HG & HD) STb LOb GLOb MIb RSTKb KCb.
        refine (do_fini_walk segs RNG 0x10000 0x5f7000 KHIGH s___do_fini s___do_fini___finalized g___cxa_finalize
                  s___dso_handle s___cxa_finalize d_96 d_112 ZCA_DF ZOK_DF ZCA_CXA ZOK_CXA ltac:(zb) K2 rb sb gb tb u0
                  u1 u2 r0 r1 b0 b1 b2 b3 b4 b5 b6 b7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 u3 u4 u5 u6 Fb fcb mb lb dso STb
                  ltac:(lia) GLOb HF HG HD MIb RSTKb RIMG _).
        intros v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 mb' MU WM MI2 ST2 HF1 _ _.
        apply KCb; [| exact WM | exact MI2 | exact ST2 | split; [| exact HF1]].
        * eapply munch_weaken; [| exact MU]. unfold W, p5_MDTOR_W. sub_lia.
        * eapply (PRE_frame (bv_unsigned sb + 48)); [exact HPb | lia | | exact WM].
          eapply munch_weaken; [| exact MU]. unfold p5_AEXIT_W1, p5_MDTOR_DEPTH. sub_lia. }
    replace s__ZL7preinit with (x_fini_array + 8 * Z.of_nat (length [s_asan_module_dtor; s___do_fini])) in Y1
      by (cbn [length]; lia).
    refine (lef_walk segs RNG 0x10000 0x5f7000 KHIGH s___libc_exit_fini g__ZL7preinit d_20 c_72 ZCA_LEF ZOK_LEF ZCA_R72
              ZOK_R72 [s_asan_module_dtor; s___do_fini] x_fini_array W 1024 Inv ltac:(zb) CALL K ra' sp' gp' tp' t0'
              t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6'
              F' fc' mm lo' ST' ltac:(lia) GLO' Y1 Y2 _ MI' RSTK' RIMG _ _ _ KC).
    - cbn [length]. cbv beta iota. exact (conj HP (conj Y3 (conj Y4 Y5))).
    - unfold W, p5_MDTOR_W. cbn [disjoint_from]. repeat split; lia.
    - unfold W, p5_MDTOR_W. cbn [disjoint_from length]. repeat split; lia.
    - intros [|[|k]] m1 m2 HI MU WM; cbv beta iota in HI |- *.
      + tr HI MU WM.
      + destruct HI as [HPk HF]. split; [| tr HF MU WM].
        eapply (PRE_frame (bv_unsigned sp' + 16)); [exact HPk | lia | | exact WM].
        eapply munch_weaken; [| exact MU]. unfold p5_AEXIT_W1, p5_MDTOR_DEPTH. sub_lia.
      + destruct HI as (HPk & HF & HG & HD). refine (conj _ (conj _ (conj _ _))).
        * eapply (PRE_frame (bv_unsigned sp' + 16)); [exact HPk | lia | | exact WM].
          eapply munch_weaken; [| exact MU]. unfold p5_AEXIT_W1, p5_MDTOR_DEPTH. sub_lia.
        * tr HF MU WM.
        * tr HG MU WM.
        * tr HD MU WM. }
  (* exit *)
  refine (exit_walk segs RNG 0x10000 0x5f7000 KHIGH s_exit s_exit_exit_lock s___funcs_on_exit s___libc_exit_fini
            s___stdio_exit s__Exit (s____environ + 208) ZCA_EX ZOK_EX 1056 1056
            (fun s => [(s - 48, s); (s_finished_atexit, s_finished_atexit + 24)]) (fun s => (s - 32, s) :: W (s - 32))
            P1 P2 P3 ltac:(zb) CF CL _ ra sp gp _ t0 t1 t2 s0 s1 _ a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
            t4 t5 t6 F fc m lo code t ST ltac:(lia) ltac:(lia) KH eq_refl eq_refl HT _ EXL _ MI RSTK RIMG _ _ _ _ _ _ _
            _).
  - replace (s____environ + 208 - 168) with (s____environ + 40) by lia. exact TID.
  - exact (conj ATX (conj LIBC (conj COV (conj HPRE (conj GF (conj FA (conj FIN (conj GCX DSO)))))))).
  - intros m1 m2 (HA & HL & HC & HP & Y1 & Y2 & Y3 & Y4 & Y5) MU WM.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    + eapply ATXM; [exact MU | exact WM | | exact HA]. rewrite ADDR_eq. intros a Ha. cbn [outside]. lia.
    + tr HL MU WM.
    + tr HC MU WM.
    + eapply (PRE_frame (bv_unsigned sp)); [exact HP | lia | | exact WM].
      eapply munch_weaken; [| exact MU]. unfold p5_AEXIT_W1, p5_MDTOR_DEPTH. sub_lia.
    + tr Y1 MU WM.
    + tr Y2 MU WM.
    + tr Y3 MU WM.
    + tr Y4 MU WM.
    + tr Y5 MU WM.
  - cbn [disjoint_from]. repeat split; lia.
  - cbn [disjoint_from]. repeat split; lia.
  - cbn [disjoint_from]. repeat split; lia.
  - unfold W, p5_MDTOR_W. cbn [disjoint_from]. repeat split; lia.
  - unfold W, p5_MDTOR_W. cbn [disjoint_from]. repeat split; lia.
  - unfold W, p5_MDTOR_W. cbn [disjoint_from]. repeat split; lia.
  - intros v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 m' MU WM MI2 ST2 FR2 TID2 EXL2 HP3.
    unfold p5_aexit_prefix_post.
    exists v0, v1, v2, c0, c1, c2, c3, c4, c5, c6, c7, v3, v4, v5, v6, m'.
    split; [cbv delta [mkR]; reflexivity|].
    refine (conj _ (conj WM (conj MI2 (conj ST2 (conj FR2 (conj _ (conj EXL2 HP3))))))).
    + eapply munch_weaken; [| exact MU]. unfold W, p5_MDTOR_W. sub_lia.
    + replace (s____environ + 40) with (s____environ + 208 - 168) by lia. exact TID2.
Qed.

End ZEXA.

(** * exit's plain top: the statement of [pexit_prefix_spec] (Plain/Exit.v, PlainUT/Exit.v) over field Variables

    [p5_pexit_prefix_post] is [pexit_prefix_post], with [psegs] as [segs], each address as a parameter named after its
    field of [HeapS.t] (Prog/HeapS.v), and the kit definition [PATX_N] as a parameter. *)
Definition p5_pexit_prefix_post (segs : list Segment) (s_exit s____environ s___stdio_exit s_exit_exit_lock
    s___stack_chk_guard s___do_fini___finalized s_read_stage s_finished_atexit PATX_N : Z)
    (sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo code t : Z) (td0 td1 td2 td3 ra : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 (s_exit + 108)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 (s____environ + 208))
                 t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 s___stdio_exit) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (s_exit_exit_lock, s___stack_chk_guard);
              (s___do_fini___finalized, s_read_stage); (s_finished_atexit, s_finished_atexit + PATX_N)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp + -16)
    /\ rw_cells segs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ rw_cells segs m' (s____environ + 8) [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)]
    /\ rw_cells segs m' s_exit_exit_lock [C4 (Z_to_bv 64 t)]
    /\ rw_cells segs m' s___do_fini___finalized [C1 (Z_to_bv 8 1)].

Section ZEXP.
Variable segs : list Segment.
(** The fields of [HeapS.t] that exit's walk uses, the parameter [k1] (the stack's lower bound), and
    the item parameters of __libc_exit_fini ([d_20], [c_72]) and __do_fini ([d_96], [d_112]). *)
Variables s_exit s____environ s_exit_exit_lock s___stack_chk_guard s___funcs_on_exit s___libc_exit_fini : Z.
Variables s___stdio_exit s__Exit s___libc s_finished_atexit s_oft_in_callback g_stderr s_stderr s___fini : Z.
Variables s___do_fini s___do_fini___finalized s_read_stage g___cxa_finalize s___cxa_finalize s___dso_handle k1 : Z.
Variables d_20 c_72 d_96 d_112 : Z.
(** Kit Variables: each build's [PATX_N], [atx_addr], [atx_cells0], [atx_cellsR] and [funcs_on_exit_post]
    (Plain/F_atexit.v, PlainUT/F_atexit.v), with two defining equations, the lemmas [atx_cells0_munch] and
    [atx_cellsR_munch], and [funcs_on_exit_spec] as the callee's contract. *)
Variable PATX_N : Z.
Variable atx_addr : Z -> Prop.
Variables atx_cells0 atx_cellsR : (word -> option byte) -> Prop.
Variable foe_post : word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word -> word ->
  word -> word -> word -> word -> bvmap 5 word -> bv 32 -> Z -> (word -> option byte) -> machine_state -> Prop.
Hypothesis ADDR_eq : atx_addr = fun a : Z => (s_finished_atexit <= a < s_finished_atexit + PATX_N)
                                           \/ (s_oft_in_callback <= a < s_oft_in_callback + 1).
Hypothesis M0 : forall W m m', munch W m m' -> wmono segs m m' -> (forall a, atx_addr a -> outside W a) ->
  atx_cells0 m -> atx_cells0 m'.
Hypothesis MR : forall W m m', munch W m m' -> wmono segs m m' -> (forall a, atx_addr a -> outside W a) ->
  atx_cellsR m -> atx_cellsR m'.
Hypothesis FOEP_eq : foe_post =
  fun (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z)
      (m : word -> option byte) (ms' : machine_state) =>
  exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (s_finished_atexit, s_finished_atexit + PATX_N)] m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp).
Hypothesis FOE :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (cdt thr sec : byte) (tm1 : word),
  stk segs m lo (bv_unsigned sp) ->
  (atx_cells0 m \/ atx_cellsR m) ->
  rw_cells segs m s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  mem_inv segs m ->
  (lo <= bv_unsigned sp - 48)%Z -> (k1 <= lo)%Z ->
  evt segs (foe_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s___funcs_on_exit) fc None m (seg_rom segs)).
(** The record fact [HeapS.s___fini_eq_s_stderr]: the .fini_array's one entry ends at [s_stderr]. *)
Hypothesis EQF : s___fini + 8 = s_stderr.
(** The code of exit, __libc_exit_fini, the [ret] it jumps to, __do_fini and __cxa_finalize. *)
Hypothesis ZC_EX :
  code_ok segs s_exit (exit_items s_exit_exit_lock s___funcs_on_exit s___libc_exit_fini s___stdio_exit s__Exit).
Hypothesis ZC_LEF : code_ok segs s___libc_exit_fini (__libc_exit_fini_items g_stderr d_20 c_72).
Hypothesis ZC_R72 : code_ok segs c_72 [IW 0x00008067].
Hypothesis ZC_DF : code_ok segs s___do_fini
  (__do_fini_items s___do_fini___finalized g___cxa_finalize s___dso_handle s___cxa_finalize d_96 d_112).
Hypothesis ZC_CXA : code_ok segs s___cxa_finalize [IW 0x00008067].
(** The order facts, one boolean that each link proves by computation: the code addresses lie in [0x10000, k1) (the
    entry of the .fini_array even); the data lie in this order: the .fini_array and the cells at [g_stderr],
    [g___cxa_finalize] and [s___dso_handle], then the finalized byte (whose window ends at [s_read_stage]), the
    thread descriptor at [s____environ + 8] (40 bytes), the atexit cells ([PATX_N >= 0] bytes) and [s_oft_in_callback]
    (each before exit_lock), exit_lock (4-aligned; its window ends at [s___stack_chk_guard]), [s___libc] (12 bytes),
    then [k1] (below 2^47); and the equations [d_20 = g_stderr + 8] and [d_96 = g___cxa_finalize + 8]. *)
Hypothesis ZORD :
  ((0x10000 <=? s_exit) && (s_exit + 116 <=? k1) && (0x10000 <=? s___libc_exit_fini) && (s___libc_exit_fini <? k1)
   && (0x10000 <=? c_72) && (c_72 + 4 <=? k1)
   && (0x10000 <=? s___do_fini) && (s___do_fini <? k1) && (s___do_fini mod 2 =? 0)
   && (0x10000 <=? s___cxa_finalize) && (s___cxa_finalize <? k1)
   && (0x10000 <=? s___fini) && (0x10000 <=? g_stderr) && (0x10000 <=? g___cxa_finalize)
   && (0x10000 <=? s___dso_handle)
   && (s___fini + 8 <=? s___do_fini___finalized) && (g_stderr + 16 <=? s___do_fini___finalized)
   && (g___cxa_finalize + 16 <=? s___do_fini___finalized) && (s___dso_handle + 8 <=? s___do_fini___finalized)
   && (s___do_fini___finalized + 1 <=? s_read_stage) && (s___do_fini___finalized + 1 <=? s____environ + 8)
   && (s____environ + 48 <=? s_finished_atexit) && (0 <=? PATX_N) && (s_finished_atexit + PATX_N <=? s_exit_exit_lock)
   && (s_oft_in_callback + 1 <=? s_exit_exit_lock) && (s_exit_exit_lock mod 4 =? 0)
   && (s_exit_exit_lock + 4 <=? s___stack_chk_guard) && (s_exit_exit_lock + 4 <=? s___libc)
   && (s___libc + 12 <=? k1) && (k1 <? 2^47)
   && (d_20 =? g_stderr + 8) && (d_96 =? g___cxa_finalize + 8))%Z = true.

Lemma pexit_top :
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (td0 td1 td2 td3 : word) (cdt thr sec : byte)
    (tm1 : word),
  stk segs m lo (bv_unsigned sp) ->
  rw_cells segs m (s____environ + 8) [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] ->
  rw_cells segs m s_exit_exit_lock [C4 (Z_to_bv 64 0)] ->
  rw_cells segs m g_stderr [C8 (Z_to_bv 64 s_stderr); C8 (Z_to_bv 64 s___fini)] ->
  rw_cells segs m s___fini [C8 (Z_to_bv 64 s___do_fini)] ->
  rw_cells segs m s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m g___cxa_finalize [C8 (Z_to_bv 64 s___cxa_finalize); C8 (Z_to_bv 64 0)] ->
  rw_cells segs m s___dso_handle [C8 (Z_to_bv 64 s___dso_handle)] ->
  rw_cells segs m s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  (atx_cells0 m \/ atx_cellsR m) ->
  mem_inv segs m ->
  tp = Z_to_bv 64 (s____environ + 208) -> a0 = Z_to_bv 64 code ->
  (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 64)%Z -> (k1 <= lo)%Z ->
  evt segs (p5_pexit_prefix_post segs s_exit s____environ s___stdio_exit s_exit_exit_lock s___stack_chk_guard
              s___do_fini___finalized s_read_stage s_finished_atexit PATX_N sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
              s11 F fc lo code t td0 td1 td2 td3 ra m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s_exit) fc None m (seg_rom segs)).
Proof using All.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    code t td0 td1 td2 td3 cdt thr sec tm1.
  intros ST TD EXL GF FA FIN GCX DSO LIBC ATX MI -> -> HT LO KL.
  pose proof ZORD as ZO. zsplit ZO.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct ZC_EX as [ZCA_EX ZOK_EX]. destruct ZC_LEF as [ZCA_LEF ZOK_LEF]. destruct ZC_R72 as [ZCA_R72 ZOK_R72].
  destruct ZC_DF as [ZCA_DF ZOK_DF]. destruct ZC_CXA as [ZCA_CXA ZOK_CXA].
  (* the thread descriptor: its four words, then the thread's id *)
  destruct (proj1 (Stdio_pure.rw_cells_app segs m (s____environ + 8) [C8 td0; C8 td1; C8 td2; C8 td3]
                     [C4 (Z_to_bv 64 t)]) TD) as [TDW TID].
  cbn [cells_size csize Nat.add] in TID.
  replace (s____environ + 8 + Z.of_nat 32) with (s____environ + 208 - 168) in TID by lia.
  assert (RIMG : rng allF 0x10000 (k1 - 0x10000)) by (apply rng_allF; zg5).
  (* the memory facts before, between and after the two calls of exit *)
  set (P2 := fun mm : word -> option byte =>
    rw_cells segs mm g_stderr [C8 (Z_to_bv 64 s_stderr); C8 (Z_to_bv 64 s___fini)]
    /\ rw_cells segs mm s___fini [C8 (Z_to_bv 64 s___do_fini)]
    /\ rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells segs mm g___cxa_finalize [C8 (Z_to_bv 64 s___cxa_finalize); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs mm s___dso_handle [C8 (Z_to_bv 64 s___dso_handle)]).
  set (P1 := fun mm : word -> option byte =>
    (atx_cells0 mm \/ atx_cellsR mm) /\ rw_cells segs mm s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ P2 mm).
  set (P3 := fun mm : word -> option byte => rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 1)]).
  set (W := fun s : Z => [(s - 16, s); (s___do_fini___finalized, s___do_fini___finalized + 1)]).
  set (Inv := fun (k : nat) (mm : word -> option byte) => match k with
    | O => rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 1)]
    | _ => rw_cells segs mm s___do_fini___finalized [C1 (Z_to_bv 8 0)]
           /\ rw_cells segs mm g___cxa_finalize [C8 (Z_to_bv 64 s___cxa_finalize); C8 (Z_to_bv 64 0)]
           /\ rw_cells segs mm s___dso_handle [C8 (Z_to_bv 64 s___dso_handle)]
    end).
  (* __funcs_on_exit, from its contract *)
  assert (CF : cps_call segs allF k1 s___funcs_on_exit 48
                 (fun s => [(s - 48, s); (s_finished_atexit, s_finished_atexit + PATX_N)]) P1 P2).
  { intros K ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10'
      s11' t3' t4' t5' t6' F' fc' mm lo' (HA & HL & Y1 & Y2 & Y3 & Y4 & Y5) ST' LO' GLO' MI' RSTK' KC.
    pose proof (bv_unsigned_in_range 64 sp') as RSP'. unfold bv_modulus in RSP'. cbn in RSP'.
    apply (evtF_cut segs allF (foe_post ra' sp' gp' tp' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' F' fc' lo' mm)
             K).
    - apply evt_evtF_allF.
      exact (FOE ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9'
               s10' s11' t3' t4' t5' t6' F' fc' mm lo' cdt thr sec tm1 ST' HA HL MI' LO' GLO').
    - intros ms' PO. rewrite FOEP_eq in PO.
      destruct PO as (x0 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & mm' & -> & MU
                      & WM & MI2 & ST2).
      apply evtF_done. apply KC; [exact MU | exact WM | exact MI2 | exact ST2 |].
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      + tr Y1 MU WM.
      + tr Y2 MU WM.
      + tr Y3 MU WM.
      + tr Y4 MU WM.
      + tr Y5 MU WM. }
  (* __libc_exit_fini over the .fini_array [__do_fini] *)
  assert (CL : cps_call segs allF k1 s___libc_exit_fini 48 (fun s => (s - 32, s) :: W (s - 32)) P2 P3).
  { intros K ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10'
      s11' t3' t4' t5' t6' F' fc' mm lo' (Y1 & Y2 & Y3 & Y4 & Y5) ST' LO' GLO' MI' RSTK' KC.
    pose proof (bv_unsigned_in_range 64 sp') as RSP'. unfold bv_modulus in RSP'. cbn in RSP'.
    assert (CALL : forall (i : nat) (e : Z), nth_error [s___do_fini] i = Some e ->
                     cps_call segs allF k1 e 16 W (Inv (S i)) (Inv i)).
    { intros [|i] e NE; cbn [nth_error] in NE; [injection NE as <- | destruct i; discriminate NE].
      intros K2 rb sb gb tb u0 u1 u2 r0 r1 b0 b1 b2 b3 b4 b5 b6 b7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 u3 u4 u5 u6 Fb fcb
        mb lb (HF & HG & HD) STb LOb GLOb MIb RSTKb KCb.
      refine (do_fini_walk segs allF 0x10000 k1 k1 s___do_fini s___do_fini___finalized g___cxa_finalize
                s___dso_handle s___cxa_finalize d_96 d_112 ZCA_DF ZOK_DF ZCA_CXA ZOK_CXA ltac:(zb) K2 rb sb gb tb u0
                u1 u2 r0 r1 b0 b1 b2 b3 b4 b5 b6 b7 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 u3 u4 u5 u6 Fb fcb mb lb
                (Z_to_bv 64 s___dso_handle) STb ltac:(lia) GLOb HF HG HD MIb RSTKb RIMG _).
      intros v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 mb' MU WM MI2 ST2 HF1 _ _.
      exact (KCb v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 mb' MU WM MI2 ST2 HF1). }
    rewrite <- EQF in Y1.
    replace (s___fini + 8) with (s___fini + 8 * Z.of_nat (length [s___do_fini])) in Y1 by (cbn [length]; lia).
    refine (lef_walk segs allF 0x10000 k1 k1 s___libc_exit_fini g_stderr d_20 c_72 ZCA_LEF ZOK_LEF ZCA_R72 ZOK_R72
              [s___do_fini] s___fini W 16 Inv ltac:(zb) CALL K ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4'
              a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F' fc' mm lo' ST' ltac:(lia) GLO'
              Y1 Y2 (conj Y3 (conj Y4 Y5)) MI' RSTK' RIMG _ _ _ KC).
    - unfold W. cbn [disjoint_from]. repeat split; lia.
    - unfold W. cbn [disjoint_from length]. repeat split; lia.
    - intros [|k] m1 m2 HI MU WM; cbv beta iota in HI |- *.
      + tr HI MU WM.
      + destruct HI as (HF & HG & HD). refine (conj _ (conj _ _)).
        * tr HF MU WM.
        * tr HG MU WM.
        * tr HD MU WM. }
  (* exit *)
  apply (evtF_evt segs allF).
  refine (exit_walk segs allF 0x10000 k1 k1 s_exit s_exit_exit_lock s___funcs_on_exit s___libc_exit_fini
            s___stdio_exit s__Exit (s____environ + 208) ZCA_EX ZOK_EX 48 48
            (fun s => [(s - 48, s); (s_finished_atexit, s_finished_atexit + PATX_N)])
            (fun s => (s - 32, s) :: W (s - 32))
            P1 P2 P3 ltac:(zb) CF CL _ ra sp gp _ t0 t1 t2 s0 s1 _ a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
            t4 t5 t6 F fc m lo code t ST ltac:(lia) ltac:(lia) KL eq_refl eq_refl HT TID EXL
            (conj ATX (conj LIBC (conj GF (conj FA (conj FIN (conj GCX DSO)))))) MI
            ltac:(apply rng_allF; lia) RIMG _ _ _ _ _ _ _ _).
  - intros m1 m2 (HA & HL & Y1 & Y2 & Y3 & Y4 & Y5) MU WM.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + assert (HW : forall a, atx_addr a -> outside [(bv_unsigned sp + -16, bv_unsigned sp);
                                                    (s_exit_exit_lock, s_exit_exit_lock + 4)] a)
        by (rewrite ADDR_eq; intros a Ha; cbn [outside]; lia).
      destruct HA as [HA|HA]; [left; exact (M0 _ _ _ MU WM HW HA) | right; exact (MR _ _ _ MU WM HW HA)].
    + tr HL MU WM.
    + tr Y1 MU WM.
    + tr Y2 MU WM.
    + tr Y3 MU WM.
    + tr Y4 MU WM.
    + tr Y5 MU WM.
  - cbn [disjoint_from]. repeat split; lia.
  - cbn [disjoint_from]. repeat split; lia.
  - cbn [disjoint_from]. repeat split; lia.
  - unfold W. cbn [disjoint_from]. repeat split; lia.
  - unfold W. cbn [disjoint_from]. repeat split; lia.
  - unfold W. cbn [disjoint_from]. repeat split; lia.
  - intros v0 v1 v2 c0 c1 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 m' MU WM MI2 ST2 FR2 TID2 EXL2 HP3.
    unfold p5_pexit_prefix_post.
    exists v0, v1, v2, c0, c1, c2, c3, c4, c5, c6, c7, v3, v4, v5, v6, m'.
    split; [cbv delta [mkR]; reflexivity|].
    refine (conj _ (conj WM (conj MI2 (conj ST2 (conj FR2 (conj _ (conj EXL2 HP3))))))).
    + eapply munch_weaken; [| exact MU]. unfold W. sub_lia.
    + apply (proj2 (Stdio_pure.rw_cells_app segs m' (s____environ + 8) [C8 td0; C8 td1; C8 td2; C8 td3]
                      [C4 (Z_to_bv 64 t)])).
      split; [tr TDW MU WM |].
      cbn [cells_size csize Nat.add]. replace (s____environ + 8 + Z.of_nat 32) with (s____environ + 208 - 168) by lia.
      exact TID2.
Qed.

End ZEXP.

(* The walk of __towrite.  It uses the tactics of SymPort and SymStore, imported here so that the walks above
   keep their names, and the Ltac setting below. *)
Import SymPort SymStore.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha
  Hl.

(** * __towrite *)
(** The code of __towrite: the same words in all four builds. *)
Definition __towrite_items : list item :=
  [IW 0x08852603; IW 0x00056583; IW 0xfff60693; IW 0x00c6e633; IW 0x0085f693; IW 0x08c52423; IW 0x02069663;
   IW 0x05853603; IW 0x06053683; IW 0x02c53c23; IW 0x00d606b3; IW 0x00053423; IW 0x00053823; IW 0x02d53023;
   IW 0x02c53423; IW 0x00000513; IW 0x00008067; IW 0x0205e593; IW 0x00b52023; IW 0xfff00513; IW 0x00008067].

Notation z64 := (Z_to_bv 64 0) (only parsing).
(** The first 148 bytes of a FILE, every field a parameter. *)
Definition tw_cells (flags : word) (rpos rend close wend wpos wbase writefn seekfn buf bufsize fd : Z)
    (mode lock : word) (lbf : Z) : list cell :=
  [C4 flags; C4 z64; C8 (Z_to_bv 64 rpos); C8 (Z_to_bv 64 rend); C8 (Z_to_bv 64 close);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 z64; C8 (Z_to_bv 64 wbase); C8 z64;
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 seekfn); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 z64; C8 z64; C4 (Z_to_bv 64 fd); C4 z64; C8 z64; C4 mode; C4 lock; C4 (Z_to_bv 64 lbf)].

Section ZTW.
Variable segs : list Segment.
Variable za : Z.
Hypothesis ZCA : code_at segs za (fill za __towrite_items).
Hypothesis ZOK : items_okb za 0 __towrite_items = true.
Local Ltac zstep ::= pcnorm; sstep8c ZCA ZOK.
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __towrite_items : simpl never.
Local Ltac StepF.step ::= pcnorm; sstep8_1 ZCA ZOK.
Local Ltac acc_hint ::= acc_zrg.
Local Ltac tw_zs := zstep; try mem_after_store_opt.
Local Ltac tw_if_lit :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    first [ assert_fails (idtac; match c with context [?x] => is_var x end);
            let v := eval vm_compute in c in change c with v; cbv iota; pcnorm
          | let K := fresh "ZK" in destruct c eqn:K; zify_cond K; try (exfalso; lia); pcnorm ]
  end.

Section CANSEC1. Context {rc : runConstT}.
(** One walk for the plain and the ASan statements: the FILE is [tw_cells ... ++ rest] (plain [towrite_g_proof]:
    [rest = []]; plain [towrite_proof] and the ASan contract: the 84 bytes after the first 148). *)
Lemma towrite_walk :
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
         (flags mode lock : word) (rpos rend close wend wpos wbase writefn seekfn buf bufsize fd lbf : Z)
         (rest : list cell),
    rw_cells segs m (bv_unsigned a0)
      (tw_cells flags rpos rend close wend wpos wbase writefn seekfn buf bufsize fd mode lock lbf ++ rest) ->
    Z.land (bv_unsigned flags) 8 = 0 ->
    (0 <= buf) -> (buf + bufsize < 2^64) -> (0 <= bufsize) ->
    mem_inv segs m ->
    rng RNG (bv_unsigned a0) (148 + Z.of_nat (cells_size rest)) ->
    evtF segs RNG (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (mode' : word)
                                     (m' : word -> option byte),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6
                             s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom segs)
                 /\ munch [(bv_unsigned a0, bv_unsigned a0 + (148 + Z.of_nat (cells_size rest)))] m m'
                 /\ wmono segs m m' /\ mem_inv segs m'
                 /\ rw_cells segs m' (bv_unsigned a0)
                      (tw_cells flags 0 0 close (buf + bufsize) buf buf writefn seekfn buf bufsize fd mode' lock lbf
                       ++ rest))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 za) fc None m (seg_rom segs)).
Proof using segs za ZCA ZOK. ltac2:(PinC.pin_clear [@segs; @za; @ZCA; @ZOK]).
  intros until rest. intros FC NOWR B0 BHI BS0 MI RFP. rewrite <- (Z.add_0_r za).
  pose proof (rw_cells_bound _ _ _ _ FC) as FB. rewrite cells_size_app in FB.
  cbn [cells_size tw_cells csize Nat.add] in FB.
  apply Stdio_pure.rw_cells_app in FC. destruct FC as [FC FR]. cbn [cells_size tw_cells csize Nat.add] in FR.
  set (Fp := bv_unsigned a0) in *.
  replace a0 with (Z_to_bv 64 Fp) by (unfold Fp; rewrite Z_to_bv_bv_unsigned; reflexivity).
  pose proof (munch_refl [(Fp, Fp + (148 + Z.of_nat (cells_size rest)))]%Z m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold tw_cells in FC.
  assert (FL8 : Z.land (bv_unsigned (zx32 flags)) 8 = 0%Z).
  { unfold zx32. rewrite unsigned_lit by (pose proof (Z.mod_pos_bound (bv_unsigned flags) (2^32) ltac:(zg5)); lia).
    rewrite <- Z.land_ones by zg5.
    rewrite <- Z.land_assoc. change (Z.land (Z.ones 32) 8) with 8%Z. exact NOWR. }
  do 5 tw_zs.
  rewrite FL8.
  tw_zs.
  tw_zs.
  tw_if_lit.
  do 10 tw_zs.
  apply evtF_done. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [cbv delta [mkR]; reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
  apply Stdio_pure.rw_cells_app. unfold tw_cells. cbn [cells_size csize Nat.add].
  split; eassumption.
Qed.
End CANSEC1.
End ZTW.
