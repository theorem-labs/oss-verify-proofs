(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_aensure.v (release lines 66,
   68, 71-79, 81-97, 99-101, 103-122, 124-125, 127-346; addresses written as Symbols names), F_apopulate.v (release
   lines 48-56, 132, 134, 137-143, 178-179, 183-184, 547-583, 970-1151; 1 name not in the release; addresses written as
   Symbols names), F_agetfrom.v (release lines 21-29, 95-99, 101-102, 104-111, 113-132, 134-148, 150-155, 157, 159,
   162-224, 226-236, 238-320, 322-323, 325-327, 329-333, 335-377, 379-741; addresses written as Symbols names),
   F_arefill.v (release lines 21-29, 77, 79, 82-91, 93-94, 99-114, 116-124, 126-127, 129-133, 135-139, 141-146, 148-152,
   158-162, 164-254, 256-262, 264-265, 267-310, 312-479, 481-485, 487-492, 494-632, 639-752; addresses written as
   Symbols names), ARefillP.v (release lines 22, 24-25, 27-32, 34-38, 40-47, 49-57, 59-65, 67-74, 76-86, 88-93, 95-100,
   102-103, 105-113, 115-116, 118-122, 124-131, 134-141, 143-165, 171-186, 188-191, 193-194, 196-197, 201-208, 215-244,
   249-254, 256-261, 263-337, 339-745, 750-847, 850-851), ACallocG.v (release lines 22-23, 26-33, 40-57, 59-105,
   107-221; addresses written as Symbols names), AFreeRefillP.v (release lines 30-31, 33-34, 36-79; addresses written as
   Symbols names), AMallocPG.v (release lines 26-39, 41-53, 55-83, 85-94, 96-106, 108-109, 113-120, 123-137, 148-579;
   addresses written as Symbols names), ASec.v (release lines 20-21, 24-34, 36-40, 42-43, 45-49, 51-67, 69-75, 77-83,
   86-98, 100, 102-103, 105; addresses written as Symbols names), ASecFrame.v (release lines 19-30, 32-35, 55-65, 67-80,
   82-93, 95-112, 114-125, 127-142, 157-164, 166-187, 190-238, 241-243), AInstance.v (release lines 19-20, 22, 24-27,
   29-37, 39-42); in the 11 modules made from release files, these sentences that the release texts do not have: 39
   Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of
   ZArithSel (a Require of ZArithSel in all 11 modules); 56 Local redefinitions that set the tactic hooks acc_facts,
   transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; 22 other Local redefinitions, of transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (11 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 1 release sentence in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (a Local redefinition); Proof
   using lines on 134 lemmas, 100 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 2 sentences besides the Local redefinitions, the name ARefill_iface.refill_ret written
   with a longer module path in front, as C8_1.ARefill_iface.refill_ret; in those modules, besides the Requires of
   ZArithSel, 204 Require, Import and Export sentences that the release texts do not have (73 Import sentences of
   modules of the merged ck/ files (for example Import C8_1.AProto); 69 release sentences with some of their names only;
   50 release sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only is
   written asan_agrees_alloc_forced_only; 4 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW; 5 Requires of
   lib/Symbols.v; 3 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ARepFrame ARepKit)), in
   place of 61 of theirs; in the 11 modules made from release files, against the release texts, leaving out changes only
   of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; module paths of asan_ubsan_agrees_alloc_forced_only written as paths of
   asan_agrees_alloc_forced_only; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Section
   CANSEC, Context and End CANSEC lines): 45 new or changed proofs, in the modules F_aensure, F_apopulate, F_agetfrom
   and F_arefill; 35 new or changed lemma statements, in the modules F_aensure, F_apopulate, F_agetfrom and F_arefill; 3
   other new or changed sentences, in the module F_apopulate; besides the cited lines, the modules with cited lines copy
   word for word these lines of the same release files (each release line counted once): 62 lines of Require and Import
   sentences; 66 lines of Section, Variable, Variables, Hypothesis and End sentences; 4 lines of Let definitions; 11
   lines of Unset sentences; 11 lines of Open Scope sentences; and 101 lines of Ltac definitions and Ltac redefinitions;
   outside the cited lines, the modules with cited lines hold 18 release lines whose only change is white space (line
   breaks or indentation), 3 whose only change, apart from white space, is that numbers are written as Symbols names,
   and 46 whose only change, apart from white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are
   written as paths of asan_agrees_alloc_forced_only (45 lines of Require sentences and 1 line of Ltac redefinitions).
   *)
(* Modified by Theorem Labs, 2026-12: 25 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 11 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the lemmas RK_img, RK_obj, RK_tlow, RK_thigh, RK_tstat, RK_rec
   and RK_slots name, for each written range, the one hypothesis that keeps it apart, with the tactics kpre_refill and
   kws of that file; the tactic kind starts with kpre_refill too, through the new tactic kpre, in place of its own first
   step. *)
(* Modified by Theorem Labs, 2026-12: the tactic kind proves each written range with lia_d1 of ck/CellLia.v in place of
   lia; a comment is added. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; lines that got too long are broken; 3 comments are reworded; 7
   comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_handoff0.v, SHA-256
   9810193297abf3a6fccef14719d8f00d2de6897c67158d33d46b5058f0c7af4a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AResv.v, SHA-256
   836b24f7427dc6e1b53c2d04260f3f076019db784166815677b4b7333b35423a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Spec/AsanHandoff.v, SHA-256
   74bcacc8f5474b2323936e07698ee9bdca86158a786ac39f38b2325569159b55 and
   projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_11.v, SHA-256
   b7956f08db2adee398853705204f9bcbb33a2bf9315352fbccd51db223c2fdd3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepExt.v, SHA-256
   e0346ee39a2f5b977c0f3283ee2c4f463d6698839b3920d5a20eb07279a02a2e; 2 files joined in one, each a module with its old
   name; items without data of asan_agrees_alloc_forced_only/AsanW/AD_handoff0.v,
   asan_agrees_alloc_forced_only/AsanW/AResv.v, asan_agrees_alloc_forced_only/Spec/AsanHandoff.v; items without data of
   ck/C8_11.v. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AsanHandoff_generalAndC8_11_general.v, SHA-256
   eb40e763d2c119599046ad7f257123242bce3a93c1da52571e5e2deaa827c48b,
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepInit_AAnd2More.v, SHA-256
   42c188bb12169d7cb9684be944fe07aa5904ce93eb7d4b57137f8c8870295a17, and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/Stdio_pureAndMM_syscalls.v,
   SHA-256 08527a37ab5f4d15b5699aa587b1c99f13a8a159e7f778b77698ec4a256b5580; one module of it, as a file of its own;
   loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/AsanHandoff_general.v, SHA-256
   a39b77429cb49c2c00a8afdf6f735da78ff4e3f0115688e9c751df9dbfd4e021; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from AsanW.AD_handoff0 (AD_handoff0);
   AsanW.ARepInit_BAndAResv.AResv (AResv); AsanHandoff (AsanHandoff). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String
  Numbers.Cyclic.Int63.Uint63.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode
  Riscv.DecodeC Riscv.Sem Riscv.Fpu LinuxProcessSem.Fs LinuxProcessSem.Specs EquivalenceDefinition.Equivalence.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals MemAnd3More LiaTuning ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require
  AsanInvAnd3More.

Module AD_handoff0.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.StackLayout LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineStepsAndNumberGoals.Step MemAnd3More.Mem StepFAndExecF.ExecF Shadow
  AsanMainEntry.MainExport STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Definition ho_pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | _, _ => false
  end.
Lemma ho_pfact_eqb_eq : forall f g, ho_pfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat (apply andb_prop in H as [H ?X]);
    repeat match goal with
    | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
    | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K
    | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
    end; subst; reflexivity.
Qed.
Lemma ho_pfact_find : forall V (l : list pfact) f,
  Forall (pfact_ok V) l -> existsb (ho_pfact_eqb f) l = true -> pfact_ok V f.
Proof.
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply ho_pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.
Ltac pf V HP f H := pose proof (ho_pfact_find V _ f HP ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok zv] in H.
Ltac aimg_with aimg_chunk V m HM A cs H :=
  pose proof (aimg_chunk V m _ A cs HM ltac:(vm_compute; reflexivity) ltac:(cbn; repeat split; exact I)
                ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(cbn; lia)) as H.
Lemma bytes_eq_of_unsigned : forall (bs bs' : list byte), map bv_unsigned bs = map bv_unsigned bs' -> bs = bs'.
Proof.
  induction bs as [|b bs IH]; intros [|b' bs'] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hb Hbs. f_equal; [apply bv_eq; exact Hb| apply IH; exact Hbs].
Qed.
Ltac norm_addr := match goal with |- rw_cells _ _ ?A _ => let a := eval vm_compute in A in change A with a end.
Definition zlit_of (e : zexp) : option Z := match e with ZLit z => Some z | _ => None end.
Lemma zlit_of_zv : forall V e z, zlit_of e = Some z -> zv V e = z.
Proof. intros V e z H. destruct e; cbn in H; try discriminate. injection H as ->. reflexivity. Qed.
Lemma firstn_add_split : forall {A} (a b : nat) (l : list A), firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  intros A a b l. revert l. induction a as [|a IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn; [destruct b; reflexivity| f_equal; apply IH].
Qed.
Ltac lit_divs := repeat match goal with |- context [?a / ?b] =>
  let v := eval vm_compute in (a / b) in lazymatch v with Zpos _ => change (a / b) with v | Z0 => change (a / b) with v end end.
Lemma page_base_of_val : forall z, 0 <= z < 2^64 -> bv_unsigned (page_base_of z) = z / 4096 * 4096.
  Proof.
    idtac. intros z Hz. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
  Qed.
Section HandoffFacts2.
Variables (m : word -> option byte).
Lemma sh_sub0 : forall base len lo hi,
    (forall i, 0 <= i < len -> m (wa (base + i)) = Some (Z_to_bv 8 0)) ->
    base <= lo -> lo <= hi -> hi <= base + len -> 0 <= base -> base + len <= 2^64 ->
    shadow_bytes m lo hi (fun _ => 0).
  Proof.
    idtac. intros base len lo hi Hz H1 H2 H3 H4 H5. split; [lia|]. split; [lia|]. intros s Hs.
    replace s with (base + (s - base)) by lia. apply Hz. lia.
  Qed.
End HandoffFacts2.
Definition round_dn64 (x : Z) : Z := x / 64 * 64.
Definition round_up64 (x : Z) : Z := (x + 63) / 64 * 64.
Section VisRng.
Variables (lz : list (word * word)) (AL : word -> Prop).
Lemma rng_empty : forall b, 0 <= b <= 2^64 -> rng (fp_ok lz AL) b 0.
  Proof. idtac. intros b Hb. apply rng_fp_ok; [lia| lia|]. intros z Hz. lia. Qed.
End VisRng.
End AD_handoff0.

Module AResv.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run AsanMainEntry.MainExport.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Ltac pv_with pfact_find PF k lo hi :=
  let H := fresh in pose proof (pfact_find _ (PVar k lo hi) PF ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok] in H.
End AResv.

Module AsanHandoff.
Local Set Keyed Unification.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.Bool.Bool Stdlib.micromega.Lia
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  MemAnd3More.Mem AsanMainEntry.MainExport AsanInvAnd3More.AsanInv
  LinuxProcessSemantics.EquivalenceDefinition.Equivalence LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition a_space_beg0 (V : nat -> Z) : Z := 4096 * V 208%nat - 4096 * V 209%nat + 65536.
Definition a_ptr_array0 (V : nat -> Z) : Z := 4096 * V 226%nat.
Definition a_usp0 (V : nat -> Z) : Z := 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat.
Lemma ivs_sep_seps : forall l, ivs_sep l -> seps l.
Proof.
  induction l as [|p l IH]; intros H; [constructor|]. constructor.
  - apply Forall_forall. intros q Hq. apply In_nth_error in Hq as [j Hj].
    destruct (H 0%nat (Datatypes.S j) p q ltac:(lia) eq_refl Hj) as [A|B]; unfold wsep; [left; exact A| right; exact B].
  - apply IH. intros i j p' q' Hij Hi Hj. apply (H (Datatypes.S i) (Datatypes.S j) p' q'); [lia| exact Hi| exact Hj].
Qed.
Lemma ivs_sum_app : forall l1 l2, ivs_sum (l1 ++ l2) = ivs_sum l1 + ivs_sum l2.
Proof. induction l1 as [|e l1 IH]; intros; cbn [ivs_sum app]; [lia|]. rewrite IH. lia. Qed.
Lemma ivs_sum_nonneg : forall l, 0 <= ivs_sum l.
Proof. induction l as [|e l IH]; cbn [ivs_sum]; [lia|]. pose proof (bv_unsigned_in_range _ (snd e)). lia. Qed.
Lemma ledger_den_In : forall V l maps, ledger_den V l maps ->
  forall b n k, In (LMap b n k) l -> In (wa (zv V b), wa n) maps.
Proof.
  induction l as [|[b n k|n] l IH]; intros maps HD b' n' k' Hin; cbn [ledger_den] in HD.
  - contradiction.
  - destruct HD as (maps' & -> & HD'). destruct Hin as [E|Hin].
    + injection E as -> -> ->. left. reflexivity.
    + right. eapply IH; eauto.
  - destruct Hin as [E|Hin]; [discriminate|].
    destruct HD as [HD'|(iv & maps' & -> & _ & HD')]; [eapply IH; eauto| right; eapply IH; eauto].
Qed.
Lemma ledger_den_length : forall V l maps, ledger_den V l maps -> (length maps <= length l)%nat.
Proof.
  induction l as [|[b n k|n] l IH]; intros maps HD; cbn [ledger_den] in HD.
  - subst maps. cbn. lia.
  - destruct HD as (maps' & -> & HD'). cbn. pose proof (IH _ HD'). lia.
  - destruct HD as [HD'|(iv & maps' & -> & _ & HD')]; cbn; pose proof (IH _ HD'); lia.
Qed.
Definition pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | PDisjS a1 n1 a2 n2, PDisjS a1' n1' a2' n2' => zexp_eqb a1 a1' && zexp_eqb n1 n1' && zexp_eqb a2 a2' && zexp_eqb n2 n2'
  | _, _ => false
  end.
Lemma pfact_eqb_eq : forall f g, pfact_eqb f g = true -> f = g.
Proof.
  intros [n lo hi|e lo hi|a1 n1 a2 n2|a1 n1 a2 n2] [n' lo' hi'|e' lo' hi'|a1' n1' a2' n2'|a1' n1' a2' n2'] H; cbn in H; try discriminate.
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. subst. reflexivity.
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply zexp_eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. subst. reflexivity.
  - apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply zexp_eqb_eq in H1. apply Z.eqb_eq in H2. apply zexp_eqb_eq in H3. apply Z.eqb_eq in H4. subst. reflexivity.
  - apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply zexp_eqb_eq in H1. apply zexp_eqb_eq in H2. apply zexp_eqb_eq in H3. apply zexp_eqb_eq in H4. subst. reflexivity.
Qed.
Definition uns2 (p : word * word) : Z * Z := (bv_unsigned (fst p), bv_unsigned (snd p)).
Lemma Forall_uns2 : forall (P : Z * Z -> Prop) l, Forall P (map uns2 l) -> Forall (fun e => P (uns2 e)) l.
Proof. induction l as [|e l IH]; intros H; [constructor|]. cbn [map] in H. apply Forall_cons_iff in H as [H1 H2]. constructor; auto. Qed.
(* helpers for the launch's reservation tail rx (amodel's am_reserved) *)
Lemma live_bytes_app : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a n] l IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.
Lemma region_free_of_wsep : forall l (lo n : word), (forall e, In e l -> wsep (lo, n) e) -> region_free l lo n = true.
Proof.
  induction l as [|[a sz] l IH]; intros lo n H; [reflexivity|]. cbn [region_free].
  rewrite (IH lo n (fun e He => H e (or_intror He))), andb_true_r.
  pose proof (H (a, sz) (or_introl eq_refl)) as Hw. unfold wsep in Hw. cbn [fst snd] in Hw.
  unfold iv_overlap. apply negb_true_iff. apply andb_false_iff.
  destruct Hw as [Hw|Hw]; [right| left]; apply Z.ltb_ge; lia.
Qed.
End AsanHandoff.
