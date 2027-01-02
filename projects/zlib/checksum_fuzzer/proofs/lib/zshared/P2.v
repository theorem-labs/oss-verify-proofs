(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the symbolic walks of __fwritex and fwrite, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_fwritex_gen.v (release lines 20,
   22, 26-32, 34-61, 64-74, 76-145, 148-192, with new proofs at 34-61, 76-145, 148-192), F_fwritex_stdout.v (release
   lines 13-18, 20-26, 28-29, 31-37, 39-43, 45-49, 66, 69-78, 80-91, 96-102, 104-117, 119-165, 168-171, 173-180, with
   new proofs at 119-165), F_fwrite.v (release lines 33-36, 42-91, 97-104, with new proofs at 42-91); the declarations
   at these lines keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the
   lines of new proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for
   each block of code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the
   section GEN (the walks of __fwritex, with its scan loop) and in the lemmas after_last_nl_app_nonl,
   after_last_nl_range and land8_of_land40, a goal of numerals alone is closed by a boolean computation (zbl, new; a
   goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 17 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the tactics fwx_side and fwx_bounds of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_1a.v, sha256
   afb8ba2bed01ac5ea977777df9db53de44b423e0023cd06c685e3c07b8519c7d,
   are now here, for the plain and the UBSan build; fwx_bounds takes the build's file_cells as an argument, and fwx_side
   writes lia as Lia.lia; their comment is reworded; it loads SymPlain.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   7 comments are reworded. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import F_fmt_fp_lib
  Stdio_pure.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.StdioFiles AsanW.KitCore.AProto AsanW.KitCore.MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymZh.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymZh.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.SymMonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymTab SymCall SymRet SymAcc SymStore.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SymPlain.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require printf_core_c.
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
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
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
Notation mem := (word -> option byte).
Set Suggest Proof Using.

(** * __fwritex: one walk for both ASan builds *)

Definition __fwritex_items (s___towrite c_256 : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x00060413; IW 0x00058493; IW 0x02063583; IW 0x00050913; IW 0x08058263; IW 0x02843503;
   IW 0x40a585b3; IW 0x0295fc63; IW 0x04843303; IW 0x00040513; IW 0x00090593; IW 0x00048613; IW 0x03813083;
   IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
   IW 0x00030067; IW 0x09042583; IW 0x00000993; IW 0x0605ce63; IW 0x06048c63; IW 0x00000a13; IW 0x00990ab3;
   IW 0xfff00593; IW 0x00a00613; IW 0x00ba86b3; IW 0x0006c683; IW 0x02c68a63; IW 0x001a0a13; IW 0xfff58593;
   IW 0xff4496e3; IW 0x00000993; IW 0x0480006f; IW 0x00040513; IJ 1 s___towrite; IW 0x00050663; IW 0x00000513;
   IW 0x0500006f; IW 0x02043583; IW 0xf69ff06f; IW 0x04843683; IW 0x414489b3; IW 0x00040513; IW 0x00090593;
   IW 0x00098613; IW 0x000680e7; IW 0x03356663; IW 0x02843503; IW 0x414a8933; IW 0x000a0493; IW 0x00090593;
   IW 0x00048613; IJ 1 c_256; IW 0x02843503; IW 0x00950533; IW 0x02a43423; IW 0x00998533; IW 0x03813083;
   IW 0x03013403; IW 0x02813483; IW 0x02013903; IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113;
   IW 0x00008067].

Local Ltac acc_hint ::= first [ acc_zrg
  | lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end ].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact
  H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
(* zbl closes a goal with no evar and no variable (once intros, subst and the local definitions leave none), or the goal
   False with such a hypothesis, by computing a boolean over the numerals (stdpp's bool_decide); every other goal goes
   to lia. *)
Local Ltac zbl_b :=
  lazymatch goal with
  | |- False => idtac
  | |- ?g =>
      assert_fails (idtac; has_evar g);
      tryif assert_fails (idtac; match g with context [?x] => is_var x end) then idtac
      else (intros; subst; repeat match goal with x := _ |- _ => subst x end)
  end;
  lazymatch goal with
  | |- False =>
      match goal with
      | H : ?P |- _ =>
          assert_fails (idtac; has_evar P); assert_fails (idtac; match P with context [?x] => is_var x end);
          refine (bool_decide_eq_false_1 P _ H); vm_compute; reflexivity
      end
  | |- ?g =>
      assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end);
      refine (bool_decide_eq_true_1 g _); vm_compute; reflexivity
  end.
Local Ltac zbl := first [ zbl_b | lia ].
(** A branch on a closed condition: compute the condition (a closed boolean), then take the branch. *)
Local Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => let v := eval vm_compute in c in change c with v; cbv iota
  end.

(** List facts for the newline scan of a line-buffered __fwritex (no machine state). *)
Lemma combine_app1 {A B} : forall (l1 : list A) (l2 : list B) a b,
  length l1 = length l2 -> combine (l1 ++ [a]) (l2 ++ [b]) = combine l1 l2 ++ [(a, b)].
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] a b L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Lemma after_last_nl_snoc : forall s c,
  after_last_nl (s ++ [c]) = if c =? 10 then zlength s + 1 else after_last_nl s.
Proof.
  intros s c. unfold after_last_nl. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, map_app. cbn [map].
  rewrite combine_app1 by (rewrite length_map, length_seq; reflexivity).
  rewrite fold_left_app. cbn [fold_left fst snd]. unfold zlength. rewrite Nat.add_0_l. destruct (c =? 10); reflexivity.
Qed.

Lemma after_last_nl_nil : after_last_nl [] = 0.
Proof. reflexivity. Qed.

Lemma after_last_nl_app_nonl : forall s t, ~ In 10 t -> after_last_nl (s ++ t) = after_last_nl s.
Proof.
  intros s t. induction t as [|c t IH] using rev_ind; intros NI.
  - rewrite app_nil_r. reflexivity.
  - rewrite app_assoc, after_last_nl_snoc. rewrite in_app_iff in NI. cbn in NI.
    destruct (Z.eqb_spec c 10); [exfalso; apply NI; right; left; zbl|]. apply IH. intros H; apply NI; left; exact H.
Qed.

Lemma after_last_nl_found : forall s t, ~ In 10 t -> after_last_nl (s ++ 10 :: t) = zlength s + 1.
Proof.
  intros s t NI. change (s ++ 10 :: t) with (s ++ [10] ++ t). rewrite app_assoc, after_last_nl_app_nonl by exact NI.
  rewrite after_last_nl_snoc. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma after_last_nl_range : forall s, 0 <= after_last_nl s <= zlength s.
Proof.
  induction s as [|c s IH] using rev_ind. { rewrite after_last_nl_nil. unfold zlength. cbn. zbl. }
  rewrite after_last_nl_snoc. unfold zlength in *. rewrite length_app. cbn [length]. destruct (c =? 10); lia.
Qed.

Lemma land8_of_land40 : forall f, Z.land f 40 = 0 -> Z.land f 8 = 0.
Proof.
  intros f H. apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.eq_dec i 3) as [->|NE].
  - pose proof (f_equal (fun z => Z.testbit z 3) H) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
    change (Z.testbit 8 3) with true. change (Z.testbit 40 3) with true in T. exact T.
  - change 8 with (2^3). rewrite Z.pow2_bits_eqb by zbl. destruct (Z.eqb_spec 3 i); [lia|]. apply Bool.andb_false_r.
Qed.

Lemma zb_app : forall a b, zb (a ++ b) = zb a ++ zb b.
Proof. intros. unfold zb. apply map_app. Qed.
Lemma zb_length : forall a, length (zb a) = length a.
Proof. intros. unfold zb. apply length_map. Qed.
Lemma zb_to_bytes : forall l, zb l = to_bytes l.
Proof. reflexivity. Qed.
Lemma zb_firstn : forall n l, zb (firstn n l) = firstn n (zb l).
Proof. intros. unfold zb. rewrite firstn_map. reflexivity. Qed.
Lemma zb_skipn : forall n l, zb (skipn n l) = skipn n (zb l).
Proof. intros. unfold zb. rewrite skipn_map. reflexivity. Qed.

Lemma split_at_znth : forall (cs : list Z) i, 0 <= i < zlength cs ->
  cs = firstn (Z.to_nat i) cs ++ znth cs i :: skipn (Z.to_nat (i + 1)) cs.
Proof.
  intros cs i Hi. unfold zlength in Hi.
  rewrite <- (firstn_skipn (Z.to_nat i) cs) at 1. f_equal.
  replace (Z.to_nat (i + 1)) with (1 + Z.to_nat i)%nat by lia. rewrite <- skipn_skipn.
  unfold znth. destruct (Z.ltb_spec i 0); [lia|].
  rewrite <- (Nat.add_0_r (Z.to_nat i)) at 2. rewrite <- (nth_skipn _ cs 0 0%Z).
  destruct (skipn (Z.to_nat i) cs) as [|c rest] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
  - reflexivity.
Qed.

Lemma zbv_sub_wrap : forall e k, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 e) - k) = Z_to_bv 64 (e - k).
Proof.
  intros e k. apply MachineStepsAndNumberGoals.ZBridge.Z_to_bv_eqm. rewrite unsigned_lit_wrap. rewrite
    Zminus_mod_idemp_l. reflexivity.
Qed.
(** Kit lemmas for any image, over the contract's own definitions (printf_core_c.S_PRO); they name no field. *)
(** Footprint weakenings: each interval of the first footprint lies inside one of the second's. *)
Lemma munch_in1 : forall (m m' : mem) a b lo hi (X Y : Z * Z),
  lo <= a -> b <= hi -> munch [(a, b)] m m' -> munch [(lo, hi); X; Y] m m'.
Proof.
  intros m m' a b lo hi [x1 x2] [y1 y2] H1 H2 MU. eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside].
  intros x (A & _ & _). split; [lia | exact I].
Qed.

Lemma munch_in2 : forall (m m' : mem) a b F lo hi (Y : Z * Z),
  lo <= a -> b <= hi -> munch [(a, b); (F, F + 232)] m m' -> munch [(lo, hi); (F, F + 232); Y] m m'.
Proof.
  intros m m' a b F lo hi [y1 y2] H1 H2 MU. eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside].
  intros x (A & B & _). split; [lia| split; [exact B | exact I]].
Qed.

Lemma munch_in3 : forall (m m' : mem) lo hi F w l B BS,
  B <= w -> w + l <= B + BS -> munch [(lo, hi); (F + 40, F + 48); (w, w + l)] m m' ->
  munch [(lo, hi); (F, F + 232); (B, B + BS)] m m'.
Proof.
  intros m m' lo hi F w l B BS H1 H2 MU. eapply munch_weaken; [| exact MU]. unfold sub_fp; cbn [outside].
  intros x (A & C & D & _). split; [exact A|]. split; [lia|]. split; [lia | exact I].
Qed.
Section KIT.
Context {rc : runConstT} (segs : list Segment).
Local Notation shclean := (printf_core_c.S_PRO.shclean segs).
Local Notation rclean := (printf_core_c.S_PRO.rclean segs).

(** The memcpy call of __fwritex in any build, at the footprint [RNG].  [XC m q lo Dst Src N] holds the facts that only
  one build's
    memcpy needs; a call returns with the caller's stack below [q] down to [lo] and the destination written. *)
Definition memcpy_postg (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (Dst Src N : Z) (src : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(lo, q); (Dst, Dst + N)] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo q
    /\ rw_cells segs m' Dst [CB (Z.to_nat N) src]
    /\ bytes_at segs m' Src src.

Definition memcpy_zh_g (tgt : Z) (XC : mem -> Z -> Z -> Z -> Z -> Z -> Prop) (RNG : footprint) : Prop :=
  forall (lo : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word)
      fc (m : mem) (q Dst Src N : Z) (src junk : list byte),
    bytes_at segs m Src src -> length src = Z.to_nat N -> rw_cells segs m Dst [CB (Z.to_nat N) junk] ->
    (Src + N <= Dst \/ Dst + N <= Src) -> (0 <= N < 2^64) -> (0 <= Src < 2^64) -> (0 <= Dst < 2^64) ->
    mem_inv segs m -> (0 <= q < 2^64) -> stk segs m lo q -> lo <= q -> (Dst + N <= lo \/ q <= Dst) ->
    rng RNG lo (q - lo) -> rng RNG Src N -> rng RNG Dst N -> XC m q lo Dst Src N ->
    evtF segs RNG (memcpy_postg ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Dst Src N src lo m)
      (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) (Z_to_bv 64 Src) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 tgt) fc None m (seg_rom segs)).

(** [xc_after XC m0 W ...]: [XC] holds in each memory that writes inside [W] alone make from [m0]. *)
Definition xc_after (XC : mem -> Z -> Z -> Z -> Z -> Z -> Prop) (m0 : mem)
    (W : list (Z * Z)) (q lo Dst Src N : Z) : Prop :=
  forall m', munch W m0 m' -> wmono segs m0 m' -> XC m' q lo Dst Src N.
End KIT.

(** * __fwritex: walks for each build with this code

    The plain, ASan and ASan+UBSan builds have the same __fwritex code up to its two call targets.  These walks take
    the footprint [RNG] (each range it must hold as a hypothesis) and [XC], the facts that only one build's memcpy
    needs, as Section Variables, and the memcpy call at [RNG] as a hypothesis: a plain build can take [allF] and
    [fun _ _ _ _ _ _ => True]; the ASan builds take [XC_a RNG] below. *)
Section GEN.
Context {rc : runConstT}.
Variable segs : list Segment.
Variable s___fwritex : Z.
Variable s___towrite : Z.
Variable c_256 : Z.
Variable s___stdio_close : Z.
Variable s___stdio_seek : Z.
Hypothesis ZCA : code_at segs s___fwritex (fill s___fwritex (__fwritex_items s___towrite c_256)).
Hypothesis ZOK : items_okb s___fwritex 0 (__fwritex_items s___towrite c_256) = true.
Variable RNG : footprint.
Variable XC : mem -> Z -> Z -> Z -> Z -> Z -> Prop.
Hypothesis ZHB : zhb (zhyp 0 (memcpy_zh_g segs c_256 XC RNG)).
Local Ltac zstep ::= pcnorm; first [ sstep8c ZCA ZOK | zswap; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | zswap; sstep8_1 ZCA ZOK ].
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __fwritex_items : simpl never.

Definition file_cells_w (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z)
    (tail : list byte) : list cell :=
  [C4 flags; C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 s___stdio_close);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 z64; C8 (Z_to_bv 64 wbase); C8 z64;
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 s___stdio_seek); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 z64; C8 z64; C4 (Z_to_bv 64 fd); C4 z64; C8 z64; C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 z64;
   CB 80 tail].

Definition fwx_nofit_post_g (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp S l wfn lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 (Z_to_bv 64 wfn) t2 s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 wfn) fc None m' (seg_rom segs)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp).

Lemma fwx_nofit_g : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
  t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) (S l lo : Z),
  rw_cells segs m Fp (file_cells_w flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos <= wend) -> (wend - wpos < l < 2^64) -> (0 <= S < 2^64) -> (0 <= wfn < 2^64) -> (wfn mod 2 = 0) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) ->
  mem_inv segs m ->
  (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 ->
  evtF segs RNG (fwx_nofit_post_g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp S l wfn lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s___fwritex + 0x0)) fc None m (seg_rom segs)).
Proof using ZCA ZOK. ltac2:(PinC.pin_clear [@ZCA; @ZOK]).
  intros until lo. intros FC -> -> -> WEND WPOS L SR WFN WFE ST LO LO0 MI SEPF RSTK RFP.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold file_cells_w in FC.
  carve_frame 64%nat ST.
  do 13 step.
  if_cases Hw; zify_cond Hw. 1:{ exfalso. lia. }
  do 3 step.
  if_cases Hr; zify_cond Hr. 1:{ exfalso. rewrite ?land_W64 in Hr. rewrite ?Z.mod_small in Hr by lia. lia. }
  do 13 step.
  rewrite (ret_pc_even wfn) by (first [lia | exact WFE]).
  release_frame FR ST (bv_unsigned sp).
  unfold fwx_nofit_post_g. sys_finish.
Qed.

(** The __towrite call of __fwritex at the footprint [RNG]: the build's [towrite_stmt] at [RNG]. *)
Definition towrite_zh_g : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (flags mode : word) (wend wpos wbase writefn buf bufsize fd lbf : Z) (tail : list byte),
    rw_cells segs m (bv_unsigned a0) (file_cells_w flags wend wpos wbase writefn buf bufsize fd mode lbf tail) ->
    Z.land (bv_unsigned flags) 8 = 0 ->
    (0 <= buf) -> (buf + bufsize < 2^64) -> (0 <= bufsize) ->
    mem_inv segs m ->
    rng RNG (bv_unsigned a0) 232 ->
    evtF segs RNG (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (mode' : word)
                                (m' : mem),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                      s10 s11 t3' t4' t5' t6')
                 F (ret_pc ra) fc None m' (seg_rom segs)
        /\ munch [(bv_unsigned a0, bv_unsigned a0 + 232)] m m' /\ wmono segs m m' /\ mem_inv segs m'
        /\ rw_cells segs m' (bv_unsigned a0)
             (file_cells_w flags (buf + bufsize) buf buf writefn buf bufsize fd mode' lbf tail))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s___towrite) fc None m (seg_rom segs)).
Hypothesis ZHT : zhb (zhyp 0 towrite_zh_g).

(** No room and no write buffer yet ([wend] 0): __towrite sets the buffer up, then the walk from the entry to the
    jump to the FILE's write function. *)
Lemma fwx_nofit0_g : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
      t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wpos wbase wfn bufp fd : Z) (mode : word) (lbf : Z) (tail : list byte) (S l lo : Z),
  rw_cells segs m Fp (file_cells_w flags 0 wpos wbase wfn bufp 0 fd mode lbf tail) ->
  Z.land (bv_unsigned flags) 8 = 0 ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < bufp < 2^63) -> (0 < l < 2^64) -> (0 <= S < 2^64) -> (0 <= wfn < 2^64) -> (wfn mod 2 = 0) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) ->
  mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 ->
  evtF segs RNG (fun ms' => exists (t0' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (mode' : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0' (Z_to_bv 64 wfn) t2' s0 s1 (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) a3' a4' a5'
                    a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (Z_to_bv 64 wfn) fc None m' (seg_rom segs)
      /\ munch [(lo, bv_unsigned sp); (Fp, Fp + 232)] m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' Fp (file_cells_w flags bufp bufp bufp wfn bufp 0 fd mode' lbf tail))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (s___fwritex + 0x0)) fc None m (seg_rom segs)).
Proof using ZCA ZHT ZOK. ltac2:(PinC.pin_clear [@ZCA; @ZHT; @ZOK]).
  intros until lo. intros FC FL8 -> -> -> BUFP L SR WFN WFE ST LO LO0 MI Fp0 SEPF RSTK RFP.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp, Fp + 232)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (rw_cells_bound _ _ _ _ FC) as BF. cbn [cells_size file_cells_w csize Nat.add length] in BF.
  unfold file_cells_w in FC.
  carve_frame 64%nat ST.
  do 13 step.
  if_lit.
  step. step.
  eapply evtF_cut.
  { eapply (ZHT _ (Z_to_bv 64 (bv_unsigned sp + -64))) with (buf := bufp) (bufsize := 0);
      [ rewrite unsigned_lit by (clear - BF Fp0; lia); exact FC | exact FL8 | lia | lia | zbl | exact MI
      | rewrite unsigned_lit by (clear - BF Fp0; lia); exact RFP ]. }
  cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode' & m1
    & -> & MU1 & WM1 & MI1 & FC1).
  rewrite unsigned_lit in MU1, FC1 by lia.
  ret_norm.
  transport_after_call segs m0 m1 MU1 WM1.
  unfold file_cells_w in FC1.
  step. if_lit.
  do 5 step.
  if_cases Hr; zify_cond Hr. 1:{ exfalso. rewrite ?land_W64, ?Z.mod_small in Hr by lia. clear - Hr L. lia. }
  do 13 step.
  rewrite (ret_pc_even wfn) by (first [lia | exact WFE]).
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done. do 12 eexists. exists m1.
  split; [cbv delta [mkR]; reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI1|]. split; [exact ST|].
  unfold file_cells_w. rewrite ?Z.add_0_r in FC1. exact FC1.
Qed.

Definition fwx_ret_post_g (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l r lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' Fp (file_cells_w flags wend (wpos + l) wbase wfn bufp bufsize fd mode lbf tail)
    /\ rw_cells segs m' wpos [CB (length src) src; CB (cap - length src) (skipn (length src) junk)]
    /\ bytes_at segs m' S src.

Lemma fwx_tail_g : forall (x1 ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m0 m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l i lo : Z),
  rw_cells segs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells segs m Fp (file_cells_w flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  rw_cells segs m wpos [CB cap junk] -> (length src <= cap)%nat ->
  bytes_at segs m S src -> Z.of_nat (length src) = l ->
  stk segs m lo (bv_unsigned sp + -64) -> (0 <= lo <= bv_unsigned sp - 64) -> (bv_unsigned sp < 2^63) ->
  munch [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m0 m -> wmono segs m0 m -> mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (0 <= wpos) -> (wpos + Z.of_nat cap < 2^64) -> (wpos + Z.of_nat cap <= lo \/ bv_unsigned sp <= wpos) ->
  (wpos + Z.of_nat cap <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wpos + l <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp + 40 \/ Fp + 48 <= S) ->
  (0 <= i) -> (i + l < 2^63) -> (S < 2^64) ->
  xc_after segs XC m0 [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] (bv_unsigned sp + -64) lo wpos S l ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG S l -> rng RNG wpos (Z.of_nat cap) ->
  evtF segs RNG (fwx_ret_post_g ra sp gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode lbf tail cap junk src S l (i + l) lo m0)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp) (Z_to_bv 64 l)
               (Z_to_bv 64 wpos) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 i) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s___fwritex + 0xf8)) fc None m (seg_rom segs)).
Proof using ZCA ZHB ZOK. ltac2:(PinC.pin_clear [@ZCA; @ZHB; @ZOK]).
  intros until lo. intros FR FC DST CAP SRC LEN ST LO0 SPHI MU WM MI Fp0 SEPF W0 WHI SEPW1 SEPW2 SEPS1 SEPS2 SEPS3 I0 IL
    SHI
    XCA RSTK RFP RS RW.
  pose proof (XCA m MU WM) as XCm. rewrite <- LEN in XCm.
  pose proof (rw_cells_bound _ _ _ _ DST) as BD. cbn [cells_size csize Nat.add] in BD. rewrite Nat.add_0_r in BD.
  assert (LJ : length junk = cap) by (destruct DST as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  pose proof (rw_cells_bound _ _ _ _ FC) as BF.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  unfold file_cells_w in FC.
  apply (rw_cells_split_CB segs _ _ [] cap junk [] [length src; cap - length src]%nat) in DST; [ | cbn; lia ].
  cbn [mk_CB_cells app] in DST.
  apply (proj1 (rw_cells_app segs _ _ [_] _)) in DST. destruct DST as [DSTa DSTb].
  cbn [cells_size csize Nat.add] in DSTb. rewrite Nat.add_0_r in DSTb.
  step. step. step.
  replace (Z_to_bv 64 l : word) with (Z_to_bv 64 (Z.of_nat (length src)) : word) by (rewrite LEN; reflexivity).
  assert (SEPfr : bv_unsigned sp + -64 + 64 <= wpos \/ wpos + Z.of_nat (length src) <= bv_unsigned sp + -64) by lia.
  call (ZHB lo).
  1:{ exact SRC. }
  1:{ rewrite Nat2Z.id. reflexivity. }
  1:{ rewrite Nat2Z.id. exact DSTa. }
  1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ exact MI. }
  1:{ lia. } 1:{ exact ST. } 1:{ lia. } 1:{ lia. }
  1:{ exact XCm. }
  rewrite !Nat2Z.id in *.
  match goal with H : stk _ _ lo _ |- _ => rename H into STc end.
  match goal with H : rw_cells _ _ wpos [CB (length src) src] |- _ => rename H into DSTc end.
  do 4 step.
  do 9 step.
  release_frame FR STc (bv_unsigned sp).
  rewrite firstn_all2 in DSTb by (rewrite length_skipn; lia).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (DST' : rw_cells segs mm wpos ([CB (length src) src] ++ [CB (cap - length src)%nat (skipn (length src)
      junk)]))
      by (apply (proj2 (rw_cells_app segs _ _ [_] _)); split; [exact DSTc|]; cbn [cells_size csize]; rewrite
        Nat.add_0_r; exact DSTb)
  end.
  cbn [app] in DST'. rewrite !LEN in *.
  unfold fwx_ret_post_g, file_cells_w. sys_finish.
Qed.

Lemma fwx_fit_plain_g : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
  t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l lo : Z),
  rw_cells segs m Fp (file_cells_w flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  rw_cells segs m wpos [CB cap junk] -> Z.of_nat cap = wend - wpos ->
  bytes_at segs m S src -> Z.of_nat (length src) = l ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) ->
  (2^31 <= lbf < 2^32) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (wend <= lo \/ bv_unsigned sp <= wpos) -> (wend <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wend <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp \/ Fp + 232 <= S) ->
  xc_after segs XC m [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] (bv_unsigned sp + -64) lo wpos S l ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG S l -> rng RNG wpos (Z.of_nat cap) ->
  evtF segs RNG (fwx_ret_post_g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode lbf tail cap junk src S l l lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s___fwritex + 0x0)) fc None m (seg_rom segs)).
Proof using ZCA ZHB ZOK. ltac2:(PinC.pin_clear [@ZCA; @ZHB; @ZOK]).
  intros until lo. intros FC DST CAPE SRC LEN -> -> -> WEND W0 FIT SHI LBF ST LO LO0 SPHI MI Fp0 SEPF SEPW1 SEPW2 SEPS1
    SEPS2 SEPS3
    XCA RSTK RFP RS RW.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold file_cells_w in FC.
  carve_frame 64%nat ST.
  do 13 step.
  if_cases Hw; zify_cond Hw. 1:{ exfalso. lia. }
  do 3 step.
  if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite ?land_W64 in Hr. rewrite ?Z.mod_small in Hr by lia. lia. }
  do 3 step.
  pose proof (sx32_neg (Z_to_bv 64 lbf)) as NEG. rewrite unsigned_lit in NEG by lia. rewrite Z.mod_small in NEG by lia.
  specialize (NEG ltac:(lia)).
  if_cases Hl; zify_cond Hl. 2:{ exfalso. lia. }
  eapply fwx_tail_g;
    first [ exact FR | exact FC | exact DST | exact SRC | exact LEN | exact ST | exact MU | exact WM | exact MI
          | exact XCA | exact RSTK | exact RFP | exact RS | exact RW | zbl ].
Qed.

Lemma CB_prefix_bytes_at_g : forall m A n (bb : list byte) (p : list byte),
  rw_cells segs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at segs m A p.
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n bb p H E.
  pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite <- E. rewrite <- (firstn_skipn (length p) bb) in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

(** ** A line-buffered FILE ([lbf] 10): the scan back from the end of the data for its last newline *)
Section Scan.
  Variables (ra sp gp tp t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem).
  Variables (Fp wpos S l : Z) (bs : list Z).
  Variable POST : machine_state -> Prop.
  Hypothesis SRC : bytes_at segs m S (zb bs).
  Hypothesis LEN : zlength bs = l.
  Hypothesis BYT : Forall (fun c => 0 <= c < 256) bs.
  Hypothesis L1 : 1 <= l.
  Hypothesis LHI : l < 2^62.
  Hypothesis RS : rng RNG S l.

  Definition scan_st_g (k : Z) (a3 : word) : machine_state :=
    MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp) (Z_to_bv 64 l) (Z_to_bv 64 wpos)
            (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0) (Z_to_bv 64 k)
            (Z_to_bv 64 (S + l)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (s___fwritex + 0x94)) fc None m (seg_rom
              segs).
  Hypothesis NF : forall a3,
    after_last_nl bs = 0 ->
    evtF segs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp) (Z_to_bv 64 l)
            (Z_to_bv 64 wpos) (Z_to_bv 64 (-1 - l)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0)
              (Z_to_bv 64 l)
            (Z_to_bv 64 (S + l)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (s___fwritex + 0xac)) fc None m (seg_rom
              segs)).
  Hypothesis FD : forall k a3,
    0 <= k < l -> after_last_nl bs = l - k ->
    evtF segs RNG POST (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp) (Z_to_bv 64 l)
            (Z_to_bv 64 wpos) (Z_to_bv 64 (-1 - k)) (Z_to_bv 64 10) a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 0)
              (Z_to_bv 64 k)
            (Z_to_bv 64 (S + l)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (s___fwritex + 0xd0)) fc None m (seg_rom
              segs)).

  Lemma scan_loop_g : forall (n : nat) k a3,
    Z.of_nat n = l - k -> 0 <= k < l ->
    ~ In 10 (skipn (Z.to_nat (l - k)) bs) ->
    evtF segs RNG POST (scan_st_g k a3).
  Proof using BYT FD L1 LEN LHI NF RS SRC ZCA ZOK. ltac2:(PinC.pin_clear [@BYT; @FD; @L1; @LEN; @LHI; @NF; @RS; @SRC;
    @ZCA; @ZOK]).
    induction n as [|n IH]; intros k a3 Hn Hk NI; [lia|].
    unfold scan_st_g.
    pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS. unfold zlength in LEN.
    assert (RD : ov_read_bytes segs m (wa (S + (l - 1 - k))) 1 = Some [Z_to_bv 8 (znth bs (l - 1 - k))]).
    { rewrite (bytes_at_read segs m S (zb bs) (l - 1 - k) 1 SRC) by (rewrite ?zb_length; lia).
      f_equal. unfold zb. rewrite skipn_map, firstn_map. unfold znth.
      destruct (Z.ltb_spec (l - 1 - k) 0); [lia|].
      destruct (skipn (Z.to_nat (l - 1 - k)) bs) as [|c rest] eqn:E.
      - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. cbn in E. lia.
      - cbn [firstn map]. f_equal. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat (l - 1 - k))), <- (nth_skipn _ bs 0 0%Z),
        E.
        reflexivity. }
    pose proof (proj1 (List.Forall_forall _ _) BYT) as BYT'.
    assert (CR : 0 <= znth bs (l - 1 - k) < 256).
    { unfold znth. destruct (Z.ltb_spec (l - 1 - k) 0); [zbl|]. apply BYT'. apply nth_In. lia. }
    pose proof (split_at_znth bs (l - 1 - k) ltac:(unfold zlength; lia)) as SPL.
    replace (l - 1 - k + 1) with (l - k) in SPL by lia.
    step.
    replace (Z_to_bv 64 (S + l + (-1 - k)) : word) with (wa (S + (l - 1 - k))) by (unfold wa; f_equal; lia).
    step.
    unfold zxb. rewrite (unsigned_lit8 _ CR).
    step. if_cases Hnl; zify_cond Hnl.
    - apply FD; [lia|].
      rewrite Hnl in SPL. rewrite SPL at 1. rewrite after_last_nl_found by exact NI.
      unfold zlength. rewrite length_firstn. lia.
    - step. step. step.
      if_cases Hend; zify_cond Hend.
      + replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - (k + 1)) : word) by (f_equal; lia).
        apply (IH (k + 1)).
        { clear - Hn. lia. }
        { clear - Hk Hend. lia. }
        { replace (Z.to_nat (l - (k + 1))) with (Z.to_nat (l - 1 - k)) by (clear - Hk; lia).
          rewrite SPL at 1. rewrite skipn_app. rewrite skipn_firstn_comm, Nat.sub_diag, firstn_O, length_firstn.
          replace (Z.to_nat (l - 1 - k) - Nat.min (Z.to_nat (l - 1 - k)) (length bs))%nat with 0%nat by (clear - Hk LEN; lia).
          cbn [skipn app]. intros [H|H]; [clear - H Hnl; lia| exact (NI H)]. }
      + replace (Z_to_bv 64 (-1 - k + -1) : word) with (Z_to_bv 64 (-1 - l) : word) by (f_equal; clear - Hend; lia).
        replace (Z_to_bv 64 (k + 1) : word) with (Z_to_bv 64 l : word) by (f_equal; exact Hend).
        apply NF.
        rewrite <- (app_nil_l bs). rewrite after_last_nl_app_nonl; [reflexivity|].
        rewrite SPL at 1. replace (Z.to_nat (l - 1 - k)) with 0%nat by (clear - Hend Hk; lia). cbn [firstn app].
        intros [H|H]; [clear - H Hnl; lia | exact (NI H)].
  Qed.
End Scan.

(** Line-buffered, the data fits and has no newline: the bytes go to the buffer (the walk from the entry). *)
Lemma fwx_lbf_nonl_g : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
  t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (tail : list byte)
    (cap : nat) (junk : list byte) (bs : list Z) (S l lo : Z),
  rw_cells segs m Fp (file_cells_w flags wend wpos wbase wfn bufp bufsize fd mode 10 tail) ->
  rw_cells segs m wpos [CB cap junk] -> Z.of_nat cap = wend - wpos ->
  bytes_at segs m S (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> zlength bs = l -> after_last_nl bs = 0 ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) -> (l < 2^62) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (wend <= lo \/ bv_unsigned sp <= wpos) -> (wend <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wend <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp \/ Fp + 232 <= S) ->
  xc_after segs XC m [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] (bv_unsigned sp + -64) lo wpos S l ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG S l -> rng RNG wpos (Z.of_nat cap) ->
  evtF segs RNG (fwx_ret_post_g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode 10 tail cap junk (zb bs) S l l lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s___fwritex + 0x0)) fc None m (seg_rom segs)).
Proof using ZCA ZHB ZOK. ltac2:(PinC.pin_clear [@ZCA; @ZHB; @ZOK]).
  intros until lo. intros FC DST CAPE SRC BYT LEN0 NONL -> -> -> WEND W0 FIT SHI LHI ST LO LO0 SPHI MI Fp0 SEPF SEPW1
    SEPW2
    SEPS1 SEPS2 SEPS3 XCA RSTK RFP RS RW.
  pose proof LEN0 as LEN. unfold zlength in LEN.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : Z.of_nat (length (zb bs)) = l) by (rewrite zb_length; exact LEN).
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + l)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold file_cells_w in FC.
  carve_frame 64%nat ST.
  do 13 step.
  if_cases Hw; zify_cond Hw. 1:{ exfalso. lia. }
  do 3 step.
  if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite ?land_W64 in Hr. rewrite ?Z.mod_small in Hr by lia. lia. }
  do 3 step.
  if_cases Hl; zify_cond Hl.
  1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. zbl. }
  step. if_cases Hz; zify_cond Hz.
  1:{ eapply evtF_mono.
      { eapply fwx_tail_g with (i := 0) (m0 := m) (src := zb bs);
          first [ exact FR | exact FC | exact DST | exact SRC | exact LSB | exact ST | exact MU | exact WM | exact MI
                | exact XCA | exact RSTK | exact RFP | exact RS | exact RW | rewrite zb_length; lia | zbl ]. }
      intros ms' P. rewrite Z.add_0_l in P. exact P. }
  do 4 step.
  replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
  eapply (scan_loop_g _ sp) with (bs := bs) (n := length bs);
    [ exact SRC | exact LEN0 | exact BYT | lia | lia | exact RS | | | lia | lia | ].
  3:{ rewrite Z.sub_0_r, <- LEN, Nat2Z.id, skipn_all. intros H; exact H. }
  2:{ intros k a3x Hk Hanl. exfalso. lia. }
  cbv beta. intros a3x _.
  step. step.
  eapply evtF_mono.
  { eapply fwx_tail_g with (i := 0) (m0 := m) (src := zb bs);
      first [ exact FR | exact FC | exact DST | exact SRC | exact LSB | exact ST | exact MU | exact WM | exact MI
            | exact XCA | exact RSTK | exact RFP | exact RS | exact RW | rewrite zb_length; lia | zbl ]. }
  intros ms' P. rewrite Z.add_0_l in P. exact P.
Qed.

(** Line-buffered, the data fits and its last newline ends at [i] > 0: the walk from the entry to the call of the
    FILE's write function for the first [i] bytes. *)
Definition fwx_nl_post_g (ra sp gp tp s0 s1 s2 s3 s4 s5 t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (Fp S l i wfn lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms1 => exists (j8 : list byte) (m1 : mem),
    ms1 = MS (mkR (Z_to_bv 64 (s___fwritex + 0xe8)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp)
            (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 i) (Z_to_bv 64 wfn) a4 a5 a6 a7 (Z_to_bv 64 S)
            (Z_to_bv 64 i) (Z_to_bv 64 (l - i)) (Z_to_bv 64 (S + l)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 wfn) fc None m1 (seg_rom segs)
    /\ rw_cells segs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 /\ wmono segs m m1 /\ mem_inv segs m1
    /\ stk segs m1 lo (bv_unsigned sp + -64).

Lemma fwx_lbf_nl_g : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
  t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (tail : list byte)
    (bs : list Z) (S l i lo : Z),
  rw_cells segs m Fp (file_cells_w flags wend wpos wbase wfn bufp bufsize fd mode 10 tail) ->
  bytes_at segs m S (zb bs) -> Forall (fun c => 0 <= c < 256) bs -> zlength bs = l -> after_last_nl bs = i -> 0 < i ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) -> (l < 2^62) ->
  (0 <= wfn < 2^64) -> (wfn mod 2 = 0) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (S + l <= lo \/ bv_unsigned sp <= S) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG S l ->
  evtF segs RNG (fwx_nl_post_g ra sp gp tp s0 s1 s2 s3 s4 s5 t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
               Fp S l i wfn lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s___fwritex + 0x0)) fc None m (seg_rom segs)).
Proof using ZCA ZOK. ltac2:(PinC.pin_clear [@ZCA; @ZOK]).
  intros until lo. intros FC SRC BYT LEN0 NL I0 -> -> -> WEND W0 FIT SHI LHI WFN WFE ST LO LO0 SPHI MI Fp0 SEPF SEPS2
    RSTK RFP RS.
  pose proof LEN0 as LEN. unfold zlength in LEN.
  pose proof (after_last_nl_range bs) as IR. rewrite LEN0, NL in IR.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : Z.of_nat (length (zb bs)) = l) by (rewrite zb_length; exact LEN).
  pose proof (munch_refl [(bv_unsigned sp + -64, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold file_cells_w in FC.
  carve_frame 64%nat ST.
  do 13 step.
  if_cases Hw; zify_cond Hw. 1:{ exfalso. lia. }
  do 3 step.
  if_cases Hr; zify_cond Hr. 2:{ exfalso. rewrite ?land_W64 in Hr. rewrite ?Z.mod_small in Hr by lia. lia. }
  do 3 step.
  if_cases Hl; zify_cond Hl.
  1:{ exfalso. clear - Hl. replace (bv_unsigned (sx32 (Z_to_bv 64 10))) with 10 in Hl by reflexivity. zbl. }
  step. if_cases Hz; zify_cond Hz.
  1:{ exfalso. lia. }
  do 4 step.
  replace (Z_to_bv 64 (-1) : word) with (Z_to_bv 64 (-1 - 0) : word) by reflexivity.
  eapply (scan_loop_g _ sp) with (bs := bs) (n := length bs);
    [ exact SRC | exact LEN0 | exact BYT | lia | lia | exact RS | | | lia | lia | ].
  3:{ rewrite Z.sub_0_r, <- LEN, Nat2Z.id, skipn_all. intros H; exact H. }
  1:{ intros a3x Hanl. exfalso. lia. }
  cbv beta. intros k a3x Hk Hanl.
  assert (EK : k = l - i) by lia. subst k.
  do 5 step. step.
  rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit (l - i)) by lia. rewrite ?(unsigned_lit l) by lia.
  replace (l - (l - i)) with i by lia.
  rewrite (ret_pc_even wfn) by (first [lia | exact WFE]).
  apply evtF_done. unfold fwx_nl_post_g. do 2 eexists.
  split; [cbv delta [mkR]; reflexivity|]. split; [exact FR|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|
    exact ST].
Qed.

(** After the write function: the bytes after the last newline go to the emptied buffer (the write function may have
    changed the FILE's [lbf]). *)
Lemma fwx_lbf_flushed_g : forall (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra sp s0v s1v s2v s3v s4v s5v : word) (j8 : list byte)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk : list byte) (bs : list Z) (S l i lo : Z),
  rw_cells segs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells segs m Fp (file_cells_w flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  rw_cells segs m wpos [CB cap junk] -> (l - i <= Z.of_nat cap) ->
  bytes_at segs m (S + i) (zb (skipn (Z.to_nat i) bs)) -> zlength bs = l -> (0 < i <= l) ->
  stk segs m lo (bv_unsigned sp + -64) -> (0 <= lo <= bv_unsigned sp - 64) -> (bv_unsigned sp < 2^63) ->
  mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (0 <= wpos) -> (wpos + Z.of_nat cap < 2^64) -> (wpos + Z.of_nat cap <= lo \/ bv_unsigned sp <= wpos) ->
  (wpos + Z.of_nat cap <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wpos + (l - i) <= S + i) -> (S + l <= lo \/ bv_unsigned sp <= S) ->
  (S + l <= Fp + 40 \/ Fp + 48 <= S + i) ->
  (0 <= S) -> (S + l < 2^64) -> (l < 2^62) ->
  xc_after segs XC m [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + (l - i))] (bv_unsigned sp + -64) lo wpos
    (S + i) (l - i) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG (S + i) (l - i) -> rng RNG wpos (Z.of_nat cap) ->
  evtF segs RNG (fwx_ret_post_g ra sp gp tp s0v s1v s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 F fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode lbf tail cap junk (zb (skipn (Z.to_nat i) bs)) (S + i)
               (l - i) l lo m)
      (MS (mkR (Z_to_bv 64 (s___fwritex + 0xe8)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 Fp)
            (Z_to_bv 64 l) (Z_to_bv 64 i) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 S) (Z_to_bv 64 i) (Z_to_bv 64 (l - i))
            (Z_to_bv 64 (S + l)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (ret_pc (Z_to_bv 64 (s___fwritex + 0xe8))) fc None m (seg_rom segs)).
Proof using ZCA ZHB ZOK. ltac2:(PinC.pin_clear [@ZCA; @ZHB; @ZOK]).
  intros until lo. intros FR FC DST CAP SRC LEN0 I0 ST LO0 SPHI MI Fp0 SEPF W0 WHI SEPW1 SEPW2 SEPS1 SEPS2 SEPS3 S0 SL
    LHI
    XCA RSTK RFP RS RW.
  pose proof LEN0 as LEN. unfold zlength in LEN.
  assert (LSB : Z.of_nat (length (zb (skipn (Z.to_nat i) bs))) = l - i) by (rewrite zb_length, length_skipn; lia).
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp + 40, Fp + 48); (wpos, wpos + (l - i))] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold file_cells_w in FC.
  ret_norm.
  step. if_cases Hn; zify_cond Hn. 1:{ exfalso. lia. }
  step. step. step.
  rewrite ?zbv_sub_wrap. rewrite ?(unsigned_lit (S + l)) by lia. rewrite ?(unsigned_lit (l - i)) by lia.
  replace (S + l - (l - i)) with (S + i) by lia.
  eapply evtF_mono.
  { eapply fwx_tail_g with (i := i) (m0 := m) (src := zb (skipn (Z.to_nat i) bs));
      first [ exact FR | exact FC | exact DST | exact SRC | exact LSB | exact ST | exact MU | exact WM | exact MI
            | exact XCA | exact RSTK | exact RFP | exact RS | exact RW | rewrite zb_length, length_skipn; lia | lia ]. }
  intros ms' P. replace (i + (l - i)) with l in P by lia. exact P.
Qed.
End GEN.

(** * fwrite (fwrite_unlocked is the same function): walks for each build with this code

    The plain, ASan and ASan+UBSan builds have the same fwrite code up to its three call targets.  The walks take a
    FILE that needs no lock (its lock field is -1) and one item ([nmemb] 1).  The first runs from the entry through
    __fwritex (the walks above; its __towrite call is a hypothesis at the footprint [RNG]) to the entry of the FILE's
    write function; the second from the write function's return to fwrite's return. *)
Definition fwrite_items (s___lockfile s___fwritex s___unlockfile : Z) : list item :=
  [IW 0xfc010113; IW 0x02113c23; IW 0x02813823; IW 0x02913423; IW 0x03213023; IW 0x01313c23; IW 0x01413823;
   IW 0x01513423; IW 0x00068993; IW 0x00060413; IW 0x00058493; IW 0x08c6a583; IW 0x02960933; IW 0x0405c463;
   IW 0x00050a13; IW 0x00098513; IJ 1 s___lockfile; IW 0x00050a93; IW 0x000a0513; IW 0x00090593; IW 0x00098613;
   IJ 1 s___fwritex; IW 0x00050a13; IW 0x000a8663; IW 0x00098513; IJ 1 s___unlockfile; IW 0x032a1463;
   IW 0x0014b513; IW 0xfff50513; IW 0x00857533; IW 0x01c0006f; IW 0x00090593; IW 0x00098613; IJ 1 s___fwritex;
   IW 0x00050a13; IW 0xff2500e3; IW 0x029a5533; IW 0x03813083; IW 0x03013403; IW 0x02813483; IW 0x02013903;
   IW 0x01813983; IW 0x01013a03; IW 0x00813a83; IW 0x04010113; IW 0x00008067].

Section GENW.
Context {rc : runConstT}.
Variable segs : list Segment.
Variables s_fwrite s___lockfile s___unlockfile : Z.
Variables s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek : Z.
Hypothesis ZCW : code_at segs s_fwrite (fill s_fwrite (fwrite_items s___lockfile s___fwritex s___unlockfile)).
Hypothesis ZOKW : items_okb s_fwrite 0 (fwrite_items s___lockfile s___fwritex s___unlockfile) = true.
Hypothesis ZCA : code_at segs s___fwritex (fill s___fwritex (__fwritex_items s___towrite c_256)).
Hypothesis ZOK : items_okb s___fwritex 0 (__fwritex_items s___towrite c_256) = true.
Variable RNG : footprint.
Hypothesis ZHT : zhb (zhyp 0 (towrite_zh_g segs s___towrite s___stdio_close s___stdio_seek RNG)).
Local Ltac zstep ::= pcnorm; first [ sstep8c ZCW ZOKW | zswap; sstep8c ZCW ZOKW ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCW.
Local Ltac StepF.step ::= pcnorm; first [ sstep8_1 ZCW ZOKW | zswap; sstep8_1 ZCW ZOKW ].
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments fwrite_items : simpl never.
Local Notation file_cells_w := (file_cells_w s___stdio_close s___stdio_seek).

(** At the entry of the FILE's write function: __fwritex jumps there with fwrite's return address. *)
Definition fwrite_mid_g (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (flags : word) (wfn bufp fd lbf : Z) (tail : list byte) (S l lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms1 => exists (t0 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mode : word) (j8 : list byte) (m1 : mem),
    ms1 = MS (mkR (Z_to_bv 64 (s_fwrite + 0x88)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 (Z_to_bv 64 wfn) t2
                  (Z_to_bv 64 1) (Z_to_bv 64 l) (Z_to_bv 64 Fp) (Z_to_bv 64 S) (Z_to_bv 64 l) a3 a4 a5 a6 a7
                  (Z_to_bv 64 l) (Z_to_bv 64 Fp) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 wfn) fc None m1 (seg_rom segs)
    /\ rw_cells segs m1 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ munch [(lo, bv_unsigned sp); (Fp, Fp + 232)] m m1 /\ wmono segs m m1 /\ mem_inv segs m1
    /\ stk segs m1 lo (bv_unsigned sp + -64)
    /\ rw_cells segs m1 Fp (file_cells_w flags bufp bufp bufp wfn bufp 0 fd mode lbf tail).

(** From the entry ([size] [l], [nmemb] 1) to the entry of the FILE's write function, with no write buffer yet
    ([wend] 0) or an empty one. *)
Lemma fwrite_head_g : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
  t5
      t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend e wfn bufp fd : Z) (mode : word) (lbf : Z) (tail : list byte) (S l lo : Z),
  rw_cells segs m Fp (file_cells_w flags wend e e wfn bufp 0 fd mode lbf tail) ->
  Z.land (bv_unsigned flags) 8 = 0 -> (wend = 0 \/ (wend = bufp /\ e = bufp)) ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 Fp ->
  (0 < bufp < 2^63) -> (0 < l < 2^63) -> (0 <= S < 2^64) -> (0 <= wfn < 2^64) -> (wfn mod 2 = 0) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 128) -> (0 <= lo) ->
  mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 ->
  evtF segs RNG (fwrite_mid_g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags wfn bufp fd lbf tail S l
    lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s_fwrite + 0x0)) fc None m (seg_rom segs)).
Proof using ZCA ZCW ZHT ZOK ZOKW. ltac2:(PinC.pin_clear [@ZCA; @ZCW; @ZHT; @ZOK; @ZOKW]).
  intros until lo. intros FC FL8 WEND -> -> -> -> BUFP L SR WFN WFE ST LO LO0 MI Fp0 SEPF RSTK RFP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(lo, bv_unsigned sp); (Fp, Fp + 232)] m) as MU.
  pose proof (wmono_refl segs m) as WM.
  unfold file_cells_w in FC.
  carve_frame 64%nat ST.
  do 14 step. if_lit.
  do 3 step.
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  rewrite !Z.mul_1_l. apply evtF_pc0'.
  destruct WEND as [-> | [-> ->]].
  - eapply evtF_mono.
    { eapply (fwx_nofit0_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK RNG ZHT)
        with (lo := lo);
        first [ exact FC | exact FL8 | reflexivity | exact WFE | exact MI | exact RFP
              | rewrite ESP; first [ exact ST | solve_rng | lia ] | lia ]. }
    cbv beta. intros ms1 (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode1 & m1 & -> & MU1 & WM1
      & MI1 & ST1 & FC1).
    rewrite ESP in MU1, ST1.
    pose proof (rw_cells_transport segs _ m0 m1 _ _ FR MU1 WM1 ltac:(cbn; lia)) as FR1.
    unfold fwrite_mid_g. do 13 eexists. exists m1.
    split; [cbv delta [mkR]; reflexivity|]. split; [exact FR1|].
    split. { apply (munch_trans _ m m0 m1); [exact MU | eapply munch_weaken; [| exact MU1]].
             unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM | exact WM1]|]. split; [exact MI1|]. split; [exact ST1| exact FC1].
  - eapply evtF_mono.
    { eapply (fwx_nofit_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK RNG) with (lo :=
      lo);
        first [ exact FC | reflexivity | exact WFE | exact MI | exact RFP
              | rewrite ESP; first [ exact ST | solve_rng | lia ] | lia ]. }
    cbv beta. intros ms1 (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1
      & ST1).
    rewrite ESP in MU1, ST1.
    pose proof (rw_cells_transport segs _ m0 m1 _ _ FR MU1 WM1 ltac:(cbn; lia)) as FR1.
    pose proof (rw_cells_transport segs _ m0 m1 _ _ FC MU1 WM1 ltac:(cbn; lia)) as FC1.
    unfold fwrite_mid_g. do 13 eexists. exists m1.
    split; [cbv delta [mkR]; reflexivity|]. split; [exact FR1|].
    split. { apply (munch_trans _ m m0 m1); [exact MU | eapply munch_weaken; [| exact MU1]].
             unfold sub_fp; cbn [outside]; intros; lia. }
    split; [eapply wmono_trans; [exact WM | exact WM1]|]. split; [exact MI1|]. split; [exact ST1| exact FC1].
Qed.

(** From the write function's return (all [l] bytes written) to fwrite's return: 1 item written. *)
Lemma fwrite_tail_g : forall (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra sp s0v s1v s2v s3v s4v s5v : word) (j8 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (l lo : Z),
  rw_cells segs m (bv_unsigned sp + -64) [CB 8 j8; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  stk segs m lo (bv_unsigned sp + -64) -> (0 <= lo <= bv_unsigned sp - 64) -> (bv_unsigned sp < 2^63) ->
  (0 < l < 2^63) -> mem_inv segs m -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF segs RNG (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0v s1v (Z_to_bv 64 1) a1' a2' a3' a4' a5' a6' a7' s2v s3v s4v s5v s6 s7 s8
                    s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc None m (seg_rom segs)
      /\ stk segs m lo (bv_unsigned sp))
    (MS (mkR (Z_to_bv 64 (s_fwrite + 0x88)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 1)
             (Z_to_bv 64 l) (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 l) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc (Z_to_bv 64 (s_fwrite + 0x88))) fc None m (seg_rom segs)).
Proof using ZCW ZOKW. ltac2:(PinC.pin_clear [@ZCW; @ZOKW]).
  intros until lo. intros FR ST LO SPHI L MI RSTK.
  ret_norm.
  step. step.
  if_cases Hq; zify_cond Hq. 2:{ exfalso. lia. }
  do 4 step. do 9 step.
  release_frame FR ST (bv_unsigned sp).
  apply evtF_done.
  replace (l <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.land (Z.land (Z.b2z false + -1) 18446744073709551615) 1) with 1.
  do 14 eexists. split; [cbv delta [mkR]; reflexivity | exact ST].
Qed.
End GENW.

(** For the plain and UBSan builds, whose walks take the footprint [allF].  [fwx_side] closes a side goal of a walk of
    __fwritex or fwrite: a hypothesis, the condition [xc_after] of the memcpy call (trivial: the walk's link passes
    [memcpy_zh_P], whose [XC] is [True]), or a range of [allF].
    [fwx_bounds] gives the ranges of the FILE and of the stack pointer; [fcells] is the build's [file_cells]. *)
Ltac fwx_side := first [ eassumption | exact (fun _ _ _ => I) | apply SymPlain.rng_allF; Lia.lia ].
Ltac fwx_bounds fcells sp FC :=
  pose proof (rw_cells_bound _ _ _ _ FC) as FB; cbn [cells_size fcells csize Nat.add] in FB;
  pose proof (bv_unsigned_in_range 64 sp) as RSP; unfold bv_modulus in RSP; cbn in RSP.

(** * __fwritex in the two ASan builds: [XC_a], the facts that the ASan memcpy needs, and the ASan statements *)
Section ZPORT.
Context {rc : runConstT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable s___fwritex : Z.
Variable s___towrite : Z.
Variable c_256 : Z.
Variable s___stdio_close : Z.
Variable s___stdio_seek : Z.
Variable s___stdout_write : Z.
Variable s___stdio_write : Z.
Variable s___stdout_FILE : Z.
Variable g___stack_chk_guard : Z.
Variable s___stack_chk_guard : Z.
Variable s_ofl_lock : Z.
Variables s__ZN11__sanitizer21common_flags_dont_useE_p100
  s__ZN6__asanL17kSuppressionTypesE s___asan_shadow_memory_dynamic_address : Z.
Hypothesis ZCA : code_at segs s___fwritex (fill s___fwritex (__fwritex_items s___towrite c_256)).
Hypothesis ZOK : items_okb s___fwritex 0 (__fwritex_items s___towrite c_256) = true.
Hypothesis ZRG_s___stdout_write : (img_lo <= s___stdout_write /\ s___stdout_write + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___stdio_write : (img_lo <= s___stdio_write /\ s___stdio_write + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___stdout_FILE : (img_lo <= s___stdout_FILE /\ s___stdout_FILE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s_ofl_lock : (img_lo <= s_ofl_lock /\ s_ofl_lock + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100 :
  (img_lo <= s__ZN11__sanitizer21common_flags_dont_useE_p100 /\
   s__ZN11__sanitizer21common_flags_dont_useE_p100 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s__ZN6__asanL17kSuppressionTypesE :
  (img_lo <= s__ZN6__asanL17kSuppressionTypesE /\
   s__ZN6__asanL17kSuppressionTypesE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address :
  (img_lo <= s___asan_shadow_memory_dynamic_address /\
   s___asan_shadow_memory_dynamic_address + 0x1000 <= img_hi)%Z.
Hypothesis ZAL_s___stdout_write : Z.eqb (s___stdout_write mod 2) 0 = true.
Hypothesis ZAL_s___stdio_write : Z.eqb (s___stdio_write mod 2) 0 = true.
(** The order of the guard, FILE and lock addresses and of the two bounds of ashsafe_cons_file around the
    FILE: one boolean, each build's link proves it by computation. *)
Hypothesis ZORD : ((g___stack_chk_guard + 8 <=? s___stdout_FILE) && (s___stdout_FILE + 232 <=? s___stack_chk_guard) &&
  (s___stack_chk_guard + 8 <=? s_ofl_lock) && (s__ZN6__asanL17kSuppressionTypesE <=? s___stdout_FILE) &&
  (s___stdout_FILE + 232 <=? s___asan_shadow_memory_dynamic_address))%Z = true.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Lemma ZORD_le : g___stack_chk_guard + 8 <= s___stdout_FILE /\ s___stdout_FILE + 232 <= s___stack_chk_guard /\
  s___stack_chk_guard + 8 <= s_ofl_lock /\ s__ZN6__asanL17kSuppressionTypesE <= s___stdout_FILE /\
  s___stdout_FILE + 232 <= s___asan_shadow_memory_dynamic_address.
Proof using ZIMG ZORD ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100 ZRG_s__ZN6__asanL17kSuppressionTypesE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stdio_write ZRG_s___stdout_FILE ZRG_s___stdout_write
  ZRG_s_ofl_lock. ltac2:(PinC.pin_clear [@ZIMG; @ZORD; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100;
  @ZRG_s__ZN6__asanL17kSuppressionTypesE; @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s___stdio_write;
  @ZRG_s___stdout_FILE; @ZRG_s___stdout_write; @ZRG_s_ofl_lock]). pose proof ZORD as O. repeat rewrite
  Bool.andb_true_iff in O. rewrite !Z.leb_le in O. tauto. Qed.
Variable ashenv : mem -> Prop.
Variable ashsafe : list (Z * Z) -> Prop.
Local Notation shclean := (printf_core_c.S_PRO.shclean segs).
Local Notation rclean := (printf_core_c.S_PRO.rclean segs).
Local Notation rng_aimg RNG := (rng RNG img_lo (img_hi - img_lo)).
Local Notation file_cells_w := (file_cells_w s___stdio_close s___stdio_seek).
Local Notation implAM := (implAMg segs).
(** Kit definitions and kit theorems of the build (Stdio_kit, Stdio_kitI, MonadF): Section Variables and Hypotheses with
    the build's statements; each link closes the theorems by exact of the build's theorem and the defining equation of
    memcpy_postv by reflexivity. *)
Variable appW : list (Z * Z) -> Prop.
Hypothesis appW_cons : forall a b W, (b <= KLOW \/ KHIGH <= a) -> appW W -> appW ((a, b) :: W).
Hypothesis appW_nil : appW [].
Hypothesis shclean_transport_app : forall W m m' lo hi RLO RHI,
  shclean m lo hi RLO RHI -> munch W m m' -> wmono segs m m' -> appW W -> lo < hi -> shclean m' lo hi RLO RHI.
Hypothesis rclean_transport : forall W m m' r,
  rclean m r -> munch W m m' -> wmono segs m m' -> appW W -> rclean m' r.
Hypothesis rclean_shclean : forall m r, rclean m r -> shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r).
Hypothesis rclean_lt : forall m r, rclean m r -> r_lo r < r_hi r.
Variable memcpy_postv : forall (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
  (F : bvmap 5 word) (fc : bv 32) (Dst Src N : Z) (src : list byte) (lo : Z) (m : word -> option byte),
  machine_state -> Prop.
Hypothesis memcpy_postv_eq : memcpy_postv =
  fun (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Dst Src N : Z) (src : list byte) (lo : Z) (m : word -> option byte) =>
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(q - 2240, q); (Dst, Dst + N)]%Z m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo q
    /\ rw_cells segs m' Dst [CB (Z.to_nat N) src]
    /\ bytes_at segs m' Src src.
Hypothesis implAM_bind : forall {St : Type} {A B} RNG (m : Monad.M St A) (f : A -> Monad.M St B) s Q1 Q ms,
  implAM RNG m s Q1 ms ->
  (forall a s' ms', Q1 a s' ms' -> implAM RNG (f a) s' Q ms') ->
  implAM RNG (mbind m f) s Q ms.
Hypothesis implAM_mono : forall {St : Type} {A} RNG (m : Monad.M St A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
  implAM RNG m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implAM RNG m s Q' ms.
Hypothesis implAM_upd : forall {St : Type} RNG (f : St -> St) (s : St) Q ms,
  evtF segs RNG (Q tt (f s)) ms -> implAM RNG (mupd f) s Q ms.
Hypothesis implAM_retb : forall {St : Type} {A B} RNG (a : A) (f : A -> Monad.M St B) (s : St) Q ms,
  implAM RNG (f a) s Q ms -> implAM RNG (mbind (mret a) f) s Q ms.
Hypothesis implAM_rdso : forall {St : Type} (get_so : St -> stdout_st) {A} RNG (f : stdout_st -> Monad.M St A) (s : St)
    Q ms,
  implAM RNG (f (get_so s)) s Q ms -> implAM RNG (mbind (rd_so get_so) f) s Q ms.
Hypothesis implAM_updso : forall {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St) {A} RNG
    (g : stdout_st -> stdout_st) (f : unit -> Monad.M St A) (s : St) Q ms,
  implAM RNG (f tt) (set_so (g (get_so s)) s) Q ms -> implAM RNG (mbind (upd_so get_so set_so g) f) s Q ms.
(** The stdout buffer: 0x20 bytes after the stdout lock in both ASan builds. *)
Local Notation BUF := (s_ofl_lock + 0x20).

(** The stdout FILE, its buffer and the stack guard over the image's addresses. *)
Definition ssp_cells_w (m : mem) (canary : word) : Prop :=
  rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)] /\ rw_cells segs m s___stack_chk_guard [C8
    canary].
Definition wfn_of_w (so : stdout_st) : Z := if so_first so then s___stdout_write else s___stdio_write.
Definition lbf_of_w (so : stdout_st) : Z := if so_lbf_nl so then 10 else 0xffffffff.
Definition stdout_cells_w (so : stdout_st) (flags mode : word) (tail : list byte) : list cell :=
  file_cells_w flags (BUF + 1024) (BUF + zlength (so_buf so)) BUF (wfn_of_w so) BUF 1024 1 mode (lbf_of_w so) tail.
Definition so_after_w (so : stdout_st) : stdout_st :=
  mkStdout true [] (if so_first so then false else so_lbf_nl so) false.
Definition RBstdout_w : region := mkRegion BUF (s_ofl_lock + 0x420) s_ofl_lock (s_ofl_lock + 0x440).

Section WfnPost.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Definition stdout_writefn_post_w (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (fc : bv 32) (flags mode : word) (tail : list byte) (l : Z) (lo : Z) (canary : word) (m : mem) (st : St)
      : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
        t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 144, bv_unsigned sp); (s___stdout_FILE, s___stdout_FILE + 232)] m m' /\ wmono segs m
        m'
      /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' s___stdout_FILE (stdout_cells_w (so_after_w (get_so st)) flags mode tail)
      /\ ssp_cells_w m' canary
      /\ st' = set_so (so_after_w (get_so st)) st.
End WfnPost.

(** The contract of the FILE's write function: the build's [stdout_writefn_spec]. *)
Definition writefn_zh : Prop :=
  forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
  (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
         (flags mode : word) (tail : list byte) (s : list Z) (S lo : Z) (canary : word),
    let so := get_so st in
    so_active so = true ->
    rw_cells segs m s___stdout_FILE (stdout_cells_w so flags mode tail) ->
    Z.land (bv_unsigned flags) 64 = 0 ->
    bytes_at segs m BUF (to_bytes (so_buf so)) -> (zlength (so_buf so) <= 1024) ->
    bytes_at segs m S (to_bytes s) ->
    a0 = Z_to_bv 64 s___stdout_FILE -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
    stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 144) -> (img_hi <= lo) ->
    ssp_cells_w m canary -> mem_inv segs m ->
    (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
    (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= s___stdout_FILE \/ s___stdout_FILE +
      232 <= S))) ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG S (zlength s) -> rng_aimg RNG ->
    (bv_unsigned sp < 2^47) -> (S + zlength s <= 2^47) ->
    implAM RNG (stdout_writefn get_so set_so s) st
          (stdout_writefn_post_w get_so set_so ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc flags mode tail
             (zlength s) lo canary m st)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (wfn_of_w so)) fc None m (seg_rom segs)).

(** Kit theorems of the ASan shadow and the memcpy call (Stdio_kit, Stdio_kitI): Hypotheses with the build's statements,
    which each link closes by exact of the build's theorem. *)
Hypothesis ashenv_transport : forall W m m', ashenv m -> munch W m m' -> wmono segs m m' -> ashsafe W ->
  ashenv m'.
Hypothesis ashsafe_cons_high : forall lo hi W, s__ZN11__sanitizer21common_flags_dont_useE_p100 <= lo ->
  ashsafe W -> ashsafe ((lo, hi) :: W).
Hypothesis ashsafe_cons_file : forall lo hi W, s__ZN6__asanL17kSuppressionTypesE <= lo -> hi <=
  s___asan_shadow_memory_dynamic_address -> ashsafe W -> ashsafe ((lo, hi) :: W).
Hypothesis ashsafe_nil : ashsafe [].
Hypothesis memcpy_callw : forall RNG (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z) ra gp tp t0 t1 t2 s0 s1
      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (q Dst Src N : Z) (src junk : list byte) (lo : Z),
    bytes_at segs m Src src -> length src = Z.to_nat N -> rw_cells segs m Dst [CB (Z.to_nat N) junk] ->
    (Src + N <= Dst \/ Dst + N <= Src)%Z -> (0 <= N < 2^64)%Z -> (0 <= Src < 2^64)%Z -> (0 <= Dst < 2^64)%Z ->
    mem_inv segs m ->
    (0 <= q < 2^64)%Z ->
    stk segs m lo q -> (lo <= q - 2240)%Z -> (KHIGH <= lo)%Z ->
    ashenv m ->
    shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= Src)%Z -> (Src + N <= SHI1)%Z ->
    shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= Dst)%Z -> (Dst + N <= SHI2)%Z ->
    (Src + N <= q - 2240 \/ q <= Src)%Z ->
    (Dst + N <= lo \/ q <= Dst)%Z ->
    (N <= 2^40)%Z ->
    rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG Src N -> rng RNG Dst N ->
    rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
    evtF segs RNG (memcpy_postv ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Dst Src N src lo m)
      (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Dst) (Z_to_bv 64 Src) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2
             s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 c_256) fc None m (seg_rom segs)).
(** The callee of the FILE's write function, with the ASan fact that its call needs. *)
Hypothesis ZHW : zhb (zhyp 0 (forall wpos l, BUF <= wpos -> 0 <= l ->
      ashsafe [(s___stdout_FILE + 40, s___stdout_FILE + 48); (wpos, wpos + l)])
  /\ zhyp 1 writefn_zh).
Definition ZH_ashsafe_stdout := proj1 ZHW.
Definition ZH_writefn := proj2 ZHW.
(** [ashsafe_cons_high] at the stack: the kit's bound lies in the image, below KHIGH. *)
Lemma ZH_ashsafe_high : forall lo hi W, KHIGH <= lo -> ashsafe W -> ashsafe ((lo, hi) :: W).
Proof using ZIMG ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100 ashsafe_cons_high. ltac2:(PinC.pin_clear [@ZIMG;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100; @ashsafe_cons_high]). intros lo hi W H. apply ashsafe_cons_high.
  pose proof ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100.
  pose proof ZIMG. unfold KHIGH in H. lia. Qed.
(** [ashsafe_cons_file] at the stdout FILE. *)
Lemma ZH_ashsafe_file : forall W, ashsafe W -> ashsafe ((s___stdout_FILE, s___stdout_FILE + 232) :: W).
Proof using ZIMG ZORD ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100 ZRG_s__ZN6__asanL17kSuppressionTypesE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stdio_write ZRG_s___stdout_FILE ZRG_s___stdout_write ZRG_s_ofl_lock
  ashsafe_cons_file. ltac2:(PinC.pin_clear [@ZIMG; @ZORD; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100;
  @ZRG_s__ZN6__asanL17kSuppressionTypesE; @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s___stdio_write;
  @ZRG_s___stdout_FILE; @ZRG_s___stdout_write; @ZRG_s_ofl_lock; @ashsafe_cons_file]). intros W SW. destruct ZORD_le as
  (_ & _ & _ & O4 & O5). apply ashsafe_cons_file; [lia | lia | exact SW].
Qed.

Definition XC_a (RNG : footprint) (m : mem) (q lo Dst Src N : Z) : Prop :=
  lo <= q - 2240 /\ KHIGH <= lo /\ N <= 2^40 /\ (Src + N <= q - 2240 \/ q <= Src) /\ ashenv m /\ rng_aimg RNG /\
  (exists SLO1 SHI1 RLO1 RHI1, shclean m SLO1 SHI1 RLO1 RHI1 /\ SLO1 <= Src /\ Src + N <= SHI1 /\
     rng RNG (shad RLO1) (shad RHI1 - shad RLO1)) /\
  (exists SLO2 SHI2 RLO2 RHI2, shclean m SLO2 SHI2 RLO2 RHI2 /\ SLO2 <= Dst /\ Dst + N <= SHI2 /\
     rng RNG (shad RLO2) (shad RHI2 - shad RLO2)).

Lemma memcpy_zh_a : forall RNG, memcpy_zh_g segs c_256 (XC_a RNG) RNG.
Proof using memcpy_callw memcpy_postv_eq. ltac2:(PinC.pin_clear [@memcpy_callw; @memcpy_postv_eq]).
  intros RNG lo ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m q Dst Src N
    src junk
    BA LEN DC SEP HN HS HD MI HQ ST LQ SEPD RL RS RD XCa.
  destruct XCa as (L1 & KH & N40 & SEPS & ENV & RIMG & (SLO1 & SHI1 & RLO1 & RHI1 & SH1 & A1 & B1 & RSH1)
    & (SLO2 & SHI2 & RLO2 & RHI2 & SH2 & A2 & B2 & RSH2)).
  eapply evtF_mono.
  { apply (memcpy_callw RNG SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5
    s6
      s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m q Dst Src N src junk lo); assumption. }
  intros ms' MPOST. rewrite memcpy_postv_eq in MPOST.
  destruct MPOST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU
    & WM & MI'
    & ST' & DC' & BA').
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [exact E|]. split; [eapply munch_weaken; [| exact MU]; unfold sub_fp; cbn [outside]; intros; lia|].
  split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact DC'| exact BA'].
Qed.

Lemma xc_after_a : forall RNG (m0 : mem) (spv lo Fp wpos S l SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z),
  KHIGH <= lo -> lo <= spv - 64 - 2240 -> l <= 2^40 -> (S + l <= lo \/ spv <= S) ->
  ashenv m0 -> ashsafe [(Fp + 40, Fp + 48); (wpos, wpos + l)] -> appW [(Fp + 40, Fp + 48); (wpos, wpos + l)] ->
  shclean m0 SLO1 SHI1 RLO1 RHI1 -> SLO1 <= S -> S + l <= SHI1 -> SLO1 < SHI1 ->
  shclean m0 SLO2 SHI2 RLO2 RHI2 -> SLO2 <= wpos -> wpos + l <= SHI2 -> SLO2 < SHI2 ->
  rng_aimg RNG -> rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  xc_after segs (XC_a RNG) m0 [(lo, spv); (Fp + 40, Fp + 48); (wpos, wpos + l)] (spv + -64) lo wpos S l.
Proof using ZIMG ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100 appW_cons ashenv_transport ashsafe_cons_high
  shclean_transport_app. ltac2:(PinC.pin_clear [@ZIMG; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100; @appW_cons;
  @ashenv_transport; @ashsafe_cons_high; @shclean_transport_app]).
  intros until RHI2. intros KH LOI L40 SEPS ENV SAFE APW SH1 S11 S12 S13 SH2 S21 S22 S23 RIMG RSH1 RSH2 m' MU WM.
  assert (APW' : appW [(lo, spv); (Fp + 40, Fp + 48); (wpos, wpos + l)])
    by (apply appW_cons; [right; cbn; lia| exact APW]).
  assert (SAFE' : ashsafe [(lo, spv); (Fp + 40, Fp + 48); (wpos, wpos + l)])
    by (apply ZH_ashsafe_high; [exact KH| exact SAFE]).
  unfold XC_a. split; [lia|]. split; [exact KH|]. split; [exact L40|]. split; [lia|].
  split; [exact (ashenv_transport _ _ _ ENV MU WM SAFE')|]. split; [exact RIMG|].
  split.
  - exists SLO1, SHI1, RLO1, RHI1. split; [exact (shclean_transport_app _ _ _ _ _ _ _ SH1 MU WM APW' S13)|].
    split; [exact S11|]. split; [exact S12| exact RSH1].
  - exists SLO2, SHI2, RLO2, RHI2. split; [exact (shclean_transport_app _ _ _ _ _ _ _ SH2 MU WM APW' S23)|].
    split; [exact S21|]. split; [exact S22| exact RSH2].
Qed.

Lemma fwx_fit_plain_w : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (Fp : Z) (flags : word) (wend wpos wbase wfn bufp bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte)
    (cap : nat) (junk src : list byte) (S l lo : Z) (SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2 : Z),
  rw_cells segs m Fp (file_cells_w flags wend wpos wbase wfn bufp bufsize fd mode lbf tail) ->
  rw_cells segs m wpos [CB cap junk] -> Z.of_nat cap = wend - wpos ->
  bytes_at segs m S src -> Z.of_nat (length src) = l ->
  a0 = Z_to_bv 64 S -> a1 = Z_to_bv 64 l -> a2 = Z_to_bv 64 Fp ->
  (0 < wend < 2^64) -> (0 <= wpos) -> (l <= wend - wpos) -> (S < 2^64) ->
  (2^31 <= lbf < 2^32) ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 64) -> (0 <= lo) -> (bv_unsigned sp < 2^63) ->
  mem_inv segs m ->
  (0 <= Fp) -> (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) ->
  (wend <= lo \/ bv_unsigned sp <= wpos) -> (wend <= Fp \/ Fp + 232 <= wpos) ->
  (S + l <= wpos \/ wend <= S) -> (S + l <= lo \/ bv_unsigned sp <= S) -> (S + l <= Fp \/ Fp + 232 <= S) ->
  (KHIGH <= lo) -> (lo <= bv_unsigned sp - 64 - 2240) -> (l <= 2^40) ->
  ashenv m -> ashsafe [(Fp + 40, Fp + 48); (wpos, wpos + l)] -> appW [(Fp + 40, Fp + 48); (wpos, wpos + l)] ->
  shclean m SLO1 SHI1 RLO1 RHI1 -> (SLO1 <= S) -> (S + l <= SHI1) -> (SLO1 < SHI1) ->
  shclean m SLO2 SHI2 RLO2 RHI2 -> (SLO2 <= wpos) -> (wpos + l <= SHI2) -> (SLO2 < SHI2) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG Fp 232 -> rng RNG S l -> rng RNG wpos (Z.of_nat cap) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF segs RNG (fwx_ret_post_g segs s___stdio_close s___stdio_seek ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
    fc
               Fp flags wend wpos wbase wfn bufp bufsize fd mode lbf tail cap junk src S l l lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (s___fwritex + 0x0)) fc None m (seg_rom segs)).
Proof using ZCA ZIMG ZOK ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100 appW_cons ashenv_transport
  ashsafe_cons_high memcpy_callw memcpy_postv_eq shclean_transport_app. ltac2:(PinC.pin_clear [@ZCA; @ZIMG; @ZOK;
  @ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100; @appW_cons; @ashenv_transport; @ashsafe_cons_high;
  @memcpy_callw; @memcpy_postv_eq; @shclean_transport_app]).
  intros until RHI2. intros FC DST CAPE SRC LEN E0 E1 E2 WEND W0 FIT SHI LBF ST LO LO0 SPHI MI Fp0 SEPF SEPW1 SEPW2
    SEPS1 SEPS2
    SEPS3 KH LOI L40 ENV SAFE APW SH1 S11 S12 S13 SH2 S21 S22 S23 RSTK RIMG RFP RS RW RSH1 RSH2.
  eapply (fwx_fit_plain_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK
    RNG (XC_a RNG) (memcpy_zh_a RNG)); try eassumption.
  exact (xc_after_a RNG m (bv_unsigned sp) lo Fp wpos S l SLO1 SHI1 RLO1 RHI1 SLO2 SHI2 RLO2 RHI2
    KH LOI L40 SEPS2 ENV SAFE APW SH1 S11 S12 S13 SH2 S21 S22 S23 RIMG RSH1 RSH2).
Qed.

(** ** The stdout sink of the ASan builds: each build's [fwritex_stdout_stmt], over the build's addresses *)
Section SinkW.
  Context {St : Type}.
  Variables (Fp B BS : Z) (RB : region) (SINK : mem -> St -> Prop) (TOPOK : Z -> Prop) (OUT : list Z -> M St unit).
  Definition SR_w : list (Z * Z) := [(Fp, Fp + 232); (B, B + BS)].
  Definition out_post_w (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (S : Z) (bs : list Z) (lo : Z) (canary : word) (m : mem) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch ((lo, bv_unsigned sp) :: SR_w) m m' /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ SINK m' st'
      /\ ssp_cells_w m' canary
      /\ bytes_at segs m' S (zb bs).
  Definition out_stmt_w : Prop :=
    forall RNG (rs : region) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
      t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (bs : list Z) (lo : Z) (canary : word),
      SINK m st ->
      bytes_at segs m (bv_unsigned a0) (zb bs) ->
      Forall (fun c => 0 <= c < 256) bs -> zlength bs < 2^31 ->
      a1 = Z_to_bv 64 (zlength bs) ->
      a2 = Z_to_bv 64 Fp ->
      stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - printf_core_c.S_PRO.OUT_DEPTH) -> (img_hi <= lo) ->
      (bv_unsigned sp < 2^47) -> TOPOK (bv_unsigned sp) ->
      ssp_cells_w m canary ->
      mem_inv segs m ->
      (Fp + 232 <= lo \/ bv_unsigned sp <= Fp) -> (B + BS <= lo \/ bv_unsigned sp <= B) ->
      (bv_unsigned a0 + zlength bs <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= Fp \/ Fp + 232 <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength bs <= B \/ B + BS <= bv_unsigned a0) ->
      (KHIGH <= lo) -> ashenv m ->
      rclean m rs -> printf_core_c.S_PRO.inreg rs (bv_unsigned a0) (zlength bs) -> rclean m RB ->
      printf_core_c.S_PRO.inreg RB B BS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a0) (zlength bs) -> rng RNG Fp 232 ->
      rng RNG B BS -> printf_core_c.S_PRO.rrng RNG rs -> printf_core_c.S_PRO.rrng RNG RB ->
      (bv_unsigned a0 + zlength bs <= 2^47) ->
      implAM RNG (OUT bs) st
            (out_post_w ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a0) bs lo canary m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (s___fwritex + 0x0)) fc None m (seg_rom segs)).
End SinkW.

Definition TOPOK_none_w (sp : Z) : Prop := True.

Section StdoutSinkW.
  Context {St : Type} (get_so : St -> stdout_st).
  Definition SINK_stdout_w (m : mem) (st : St) : Prop :=
    let so := get_so st in
    so_active so = true /\
    exists (flags mode : word) (tail bufbytes : list byte),
      rw_cells segs m s___stdout_FILE (stdout_cells_w so flags mode tail)
      /\ Z.land (bv_unsigned flags) 104 = 0
      /\ rw_cells segs m BUF [CB 1024 bufbytes]
      /\ firstn (length (so_buf so)) bufbytes = to_bytes (so_buf so)
      /\ zlength (so_buf so) <= 1024.
End StdoutSinkW.

Definition fwritex_stdout_stmt_w : Prop :=
  forall (St : Type) (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St),
    (forall s so, get_so (set_so so s) = so) -> (forall s so so', set_so so' (set_so so s) = set_so so' s) ->
    @out_stmt_w St s___stdout_FILE BUF 1024 RBstdout_w (SINK_stdout_w get_so) TOPOK_none_w (stdout_fwritex get_so
      set_so).

Lemma appW_stdout_w : forall wpos l, wpos + l <= s_ofl_lock + 0x420 ->
  appW [(s___stdout_FILE + 40, s___stdout_FILE + 48); (wpos, wpos + l)].
Proof using ZIMG ZRG_s___stdout_FILE ZRG_s_ofl_lock appW_cons appW_nil.
  ltac2:(PinC.pin_clear [@ZIMG; @ZRG_s___stdout_FILE; @ZRG_s_ofl_lock; @appW_cons; @appW_nil]).
  intros wpos l H. pose proof ZRG_s___stdout_FILE as ZF. pose proof ZRG_s_ofl_lock as ZL. pose proof ZIMG as ZI.
  apply appW_cons; [left; unfold KLOW; lia|]. apply appW_cons; [left; unfold KLOW; lia|]. apply appW_nil.
Qed.

Local Ltac xc_side := first [ eassumption | apply ZH_ashsafe_stdout; lia | apply appW_stdout_w; lia | lia ].

Theorem fwritex_stdout_w : fwritex_stdout_stmt_w.
Proof using ZAL_s___stdio_write ZAL_s___stdout_write ZCA ZHW ZIMG ZOK ZORD
  ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100 ZRG_s__ZN6__asanL17kSuppressionTypesE
  ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stdio_write ZRG_s___stdout_FILE ZRG_s___stdout_write ZRG_s_ofl_lock
  appW_cons appW_nil ashenv_transport ashsafe_cons_file ashsafe_cons_high ashsafe_nil implAM_bind implAM_mono
  implAM_rdso implAM_retb implAM_upd implAM_updso memcpy_callw memcpy_postv_eq rclean_lt rclean_shclean rclean_transport
  shclean_transport_app. ltac2:(PinC.pin_clear [@ZAL_s___stdio_write; @ZAL_s___stdout_write; @ZCA; @ZHW; @ZIMG; @ZOK;
  @ZORD; @ZRG_s__ZN11__sanitizer21common_flags_dont_useE_p100; @ZRG_s__ZN6__asanL17kSuppressionTypesE;
  @ZRG_s___asan_shadow_memory_dynamic_address; @ZRG_s___stdio_write; @ZRG_s___stdout_FILE; @ZRG_s___stdout_write;
  @ZRG_s_ofl_lock; @appW_cons; @appW_nil; @ashenv_transport; @ashsafe_cons_file; @ashsafe_cons_high; @ashsafe_nil;
  @implAM_bind; @implAM_mono; @implAM_rdso; @implAM_retb; @implAM_upd; @implAM_updso; @memcpy_callw; @memcpy_postv_eq;
  @rclean_lt; @rclean_shclean; @rclean_transport; @shclean_transport_app]).
  unfold fwritex_stdout_stmt_w, out_stmt_w. intros St get_so set_so GS SS. intros until canary.
  intros SINK SRC BYT BSL -> -> ST LO GLO SPHI TOP SSP MI SEPF SEPB SEPS1 SEPS2 SEPS3.
  intros KH ENV RS1 IN1 RB1 INB RSTK RIMG RSRC RFP RBUF RSH1 RSH2 S47.
  pose proof ZRG_s___stdout_write as ZW1. pose proof ZRG_s___stdio_write as ZW2.
  pose proof ZRG_s___stdout_FILE as ZF. pose proof ZRG_s_ofl_lock as ZL. pose proof ZIMG as ZI.
  pose proof (proj1 (Z.eqb_eq _ _) ZAL_s___stdout_write) as AW1.
  pose proof (proj1 (Z.eqb_eq _ _) ZAL_s___stdio_write) as AW2.
  destruct ZORD_le as (O1 & O2 & O3 & _).
  pose proof (rclean_shclean _ _ RS1) as SH1. pose proof (rclean_lt _ _ RS1) as LT1.
  unfold printf_core_c.S_PRO.inreg in IN1. destruct IN1 as [IN1a IN1b].
  pose proof (rclean_shclean _ _ RB1) as SH2. unfold RBstdout_w in SH2. cbn [r_lo r_hi r_rlo r_rhi] in SH2.
  unfold printf_core_c.S_PRO.rrng in RSH1, RSH2. unfold RBstdout_w in RSH2. cbn [r_lo r_hi r_rlo r_rhi] in RSH2.
  clear INB.
  destruct SINK as (ACT & flags & mode & tail & bufbytes & FC & FL104 & BUFC & BUFP & BUFL).
  unfold printf_core_c.S_PRO.OUT_DEPTH in LO.
  pose proof SSP as SSP0.
  destruct SSP as [GOT GUARD].
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  assert (LSB : length (zb bs) = length bs) by apply zb_length.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0.
  remember (get_so st) as so eqn:ESO.
  set (buf := so_buf so) in *. unfold stdout_cells_w in FC. change (so_buf so) with buf in FC.
  unfold P2.file_cells_w in FC.
  assert (LZ : 0 <= zlength buf) by (unfold zlength; lia).
  assert (LS : 0 <= zlength bs) by (unfold zlength; lia).
  pose proof (rw_cells_bound _ _ _ _ BUFC) as BB. cbn [cells_size csize Nat.add] in BB.
  assert (LBB : length bufbytes = 1024%nat) by (destruct BUFC as [[WF _] _]; cbn in WF; exact (proj1 WF)).
  assert (LTB : length (to_bytes buf) = length buf) by (unfold to_bytes; apply length_map).
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
  { apply Z.bits_inj'. intros j Hj. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.eq_dec j 6) as [->|NE].
    - pose proof (f_equal (fun z => Z.testbit z 6) FL104) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
      change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 104 6) with true in T. exact T.
    - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
      destruct (Z.eqb_spec 6 j); [lia|]. apply Bool.andb_false_r. }
  assert (BUFB : bytes_at segs m BUF (to_bytes buf)).
  { eapply CB_prefix_bytes_at_g; [exact BUFC|]. rewrite LTB. exact BUFP. }
  assert (WFN : 0 <= wfn_of_w so < 2^64 /\ wfn_of_w so mod 2 = 0) by (unfold wfn_of_w; destruct (so_first so); lia).
  unfold zlength in *.
  unfold stdout_fwritex, stdout_towrite.
  apply (implAM_updso get_so set_so). rewrite <- ESO, ACT.
  apply (implAM_rdso get_so). rewrite GS.
  set (st1 := set_so so st).
  assert (ESO1 : get_so st1 = so) by (unfold st1; apply GS).
  change (so_buf so) with buf. unfold STDOUT_BUFSIZ. cbv beta. unfold zlength.
  destruct (1024 - Z.of_nat (length buf) <? Z.of_nat (length bs)) eqn:CMP.
  - (* the data does not fit: the write function writes it all *)
    pose proof (proj1 (Z.ltb_lt _ _) CMP) as CMP'.
    eapply (implAM_evt segs).
    { eapply (fwx_nofit_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK RNG) with (lo :=
      lo);
        [ exact FC | exact EA0 | reflexivity | reflexivity | lia | lia | lia | lia | exact (proj1 WFN) | exact (proj2
          WFN)
        | exact ST | lia | lia | exact MI | lia | exact RSTK | exact RFP ]. }
    cbv beta. intros ms1 PO.
    destruct PO as (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MU1 & WM1 & MI1 & ST1).
    transport_after_call segs m m1 MU1 WM1.
    replace (Z_to_bv 64 (wfn_of_w so) : word) with (Z_to_bv 64 (wfn_of_w (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    eapply implAM_mono.
    { eapply (ZH_writefn St get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode)
        (tail := tail) (canary := canary);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells_w; rewrite ESO1; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | rewrite <- zb_to_bytes; exact SRC
        | reflexivity | reflexivity | reflexivity
        | exact ST1 | lia | exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | lia | unfold zlength; lia
        | right; unfold zlength; split; lia
        | solve_rng | exact RSRC | exact RIMG
        | exact SPHI | unfold zlength in *; lia ]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2
      & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    rewrite ESO1 in FC2 |- *.
    pose proof (rw_cells_transport segs _ m1 m2 _ _ BUFC MU2 WM2 ltac:(cbn; lia)) as BUF2.
    pose proof (bytes_at_transport segs _ m1 m2 _ _ SRC MU2 ltac:(cbn; rewrite LSB; lia)) as SRC2.
    unfold out_post_w, SR_w. do 16 eexists. split; [cbv delta [mkR]; reflexivity|].
    split. { apply (munch_trans _ m m1 m2).
             - exact (munch_in1 _ _ _ _ _ _ _ _ (Z.le_refl _) (Z.le_refl _) MU1).
             - eapply munch_in2; [| | exact MU2]; lia. }
    split; [eapply wmono_trans; [exact WM1 | exact WM2] |]. split; [exact MI2|]. split; [exact ST2|].
    split.
    { unfold SINK_stdout_w. rewrite GS. split; [reflexivity|].
      exists flags, mode, tail, bufbytes.
      split; [exact FC2|]. split; [exact FL104|]. split; [exact BUF2|]. split; [reflexivity|]. unfold zlength; cbn; lia.
        }
    split; [exact SSP2 | exact SRC2].
  - pose proof (proj1 (Z.ltb_ge _ _) CMP) as CMP'.
    pose proof BUFC as BUF0.
    apply (rw_cells_split_CB segs _ _ [] 1024 bufbytes [] [length buf; 1024 - length buf]%nat) in BUFC; [| cbn; lia].
    cbn [mk_CB_cells app] in BUFC. rewrite BUFP in BUFC.
    apply (proj1 (rw_cells_app segs _ _ [_] _)) in BUFC. destruct BUFC as [BUFa BUFb].
    cbn [cells_size csize Nat.add] in BUFb. rewrite Nat.add_0_r in BUFb.
    rewrite firstn_all2 in BUFb by (rewrite length_skipn; lia).
    destruct (so_lbf_nl so) eqn:LBF.
    2: {
      (* not line-buffered: the bytes go to the buffer *)
      replace (lbf_of_w so) with 0xffffffff in FC by (unfold lbf_of_w; rewrite LBF; reflexivity).
      apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      eapply evtF_mono.
      { eapply (fwx_fit_plain_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK RNG (XC_a RNG)
          (memcpy_zh_a RNG)) with (lo := lo) (cap := (1024 - length buf)%nat) (src := zb bs) (S := S)
          (Fp := s___stdout_FILE) (wend := BUF + 1024) (wpos := BUF + Z.of_nat (length buf))
          (junk := skipn (length buf) bufbytes);
          [ exact FC | exact BUFb | lia | exact SRC | rewrite LSB; reflexivity | exact EA0 | reflexivity | reflexivity
          | lia | lia | lia | lia | lia | exact ST | lia | lia | lia | exact MI | lia | exact SEPF | lia | lia | lia
          | exact SEPS1 | exact SEPS2
          | eapply (xc_after_a RNG m (bv_unsigned sp) lo s___stdout_FILE (BUF + Z.of_nat (length buf)) S
              (Z.of_nat (length bs)) (r_lo rs) (r_hi rs) (r_rlo rs) (r_rhi rs) BUF (s_ofl_lock + 0x420) s_ofl_lock
              (s_ofl_lock + 0x440)); xc_side
          | exact RSTK | exact RFP | exact RSRC | solve_rng ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
        & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post_w, SR_w. do 16 eexists.
      split. { cbv delta [mkR]; reflexivity. }
      split. { eapply munch_in3; [| | exact MU2]; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : rw_cells segs m2 g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)]).
      { eapply (rw_cells_transport segs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells segs m2 s___stack_chk_guard [C8 canary]).
      { eapply (rw_cells_transport segs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells segs m2 BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport segs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { unfold SINK_stdout_w. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split.
        { unfold stdout_cells_w, lbf_of_w, zlength. cbn [so_buf so_lbf_nl]. change (so_buf so) with buf.
          rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells segs m2 BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs);
              CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++
                [])).
          { cbn [app]. apply (proj2 (rw_cells_app segs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia.
          exact J. }
        split.
        { change (so_buf so) with buf.
          rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
    pose proof (after_last_nl_range bs) as IR. unfold zlength in IR.
    replace (lbf_of_w so) with 10 in FC by (unfold lbf_of_w; rewrite LBF; reflexivity).
    destruct (0 <? after_last_nl bs) eqn:CI.
    2: {
      (* line-buffered, no newline: the bytes go to the buffer *)
      pose proof (proj1 (Z.ltb_ge _ _) CI) as CI'.
      assert (NL0 : after_last_nl bs = 0) by lia.
      apply implAM_retb. apply implAM_upd. cbv beta. rewrite ESO1. unfold st1. rewrite SS.
      rewrite NL0. change (skipn (Z.to_nat 0) bs) with bs.
      eapply evtF_mono.
      { eapply (fwx_lbf_nonl_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK RNG (XC_a RNG)
          (memcpy_zh_a RNG)) with (lo := lo) (cap := (1024 - length buf)%nat) (bs := bs) (S := S)
          (l := Z.of_nat (length bs)) (Fp := s___stdout_FILE) (wend := BUF + 1024) (wpos := BUF + Z.of_nat (length buf))
          (junk := skipn (length buf) bufbytes);
          [ exact FC | exact BUFb | lia | exact SRC | exact BYT | reflexivity | exact NL0 | exact EA0 | reflexivity
          | reflexivity | lia | lia | lia | lia | lia | exact ST | lia | lia | lia | exact MI | lia | exact SEPF | lia |
            lia
          | lia | exact SEPS1 | exact SEPS2
          | eapply (xc_after_a RNG m (bv_unsigned sp) lo s___stdout_FILE (BUF + Z.of_nat (length buf)) S
              (Z.of_nat (length bs)) (r_lo rs) (r_hi rs) (r_rlo rs) (r_rhi rs) BUF (s_ofl_lock + 0x420) s_ofl_lock
              (s_ofl_lock + 0x440)); xc_side
          | exact RSTK | exact RFP | exact RSRC | solve_rng ]. }
      cbv beta. intros ms' PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3'' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
        & WM2 & MI2 & ST2 & FC2 & DST2 & SRC2).
      unfold out_post_w, SR_w. do 16 eexists.
      split. { cbv delta [mkR]; reflexivity. }
      split. { eapply munch_in3; [| | exact MU2]; lia. }
      split; [exact WM2|]. split; [exact MI2|]. split; [exact ST2|].
      assert (GOT2 : rw_cells segs m2 g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)]).
      { eapply (rw_cells_transport segs _ m m2); [exact GOT | exact MU2 | exact WM2 | cbn; lia]. }
      assert (GUARD2 : rw_cells segs m2 s___stack_chk_guard [C8 canary]).
      { eapply (rw_cells_transport segs _ m m2); [exact GUARD | exact MU2 | exact WM2 | cbn; lia]. }
      assert (BUFa2 : rw_cells segs m2 BUF [CB (length buf) (to_bytes buf)]).
      { eapply (rw_cells_transport segs _ m m2); [exact BUFa | exact MU2 | exact WM2 | cbn; lia]. }
      split.
      { unfold SINK_stdout_w. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first]. split; [exact ACT|].
        exists flags, mode, tail, (to_bytes buf ++ zb bs ++ skipn (length (zb bs)) (skipn (length buf) bufbytes)).
        split.
        { unfold stdout_cells_w, lbf_of_w, zlength. cbn [so_buf so_lbf_nl]. change (so_buf so) with buf.
          rewrite length_app, Nat2Z.inj_add, Z.add_assoc, LBF. exact FC2. }
        split; [exact FL104|].
        split.
        { assert (J : rw_cells segs m2 BUF ([] ++ [CB (length buf) (to_bytes buf); CB (length (zb bs)) (zb bs);
              CB (1024 - length buf - length (zb bs))%nat (skipn (length (zb bs)) (skipn (length buf) bufbytes))] ++
                [])).
          { cbn [app]. apply (proj2 (rw_cells_app segs _ _ [_] _)); split; [exact BUFa2|].
            cbn [cells_size csize]. rewrite Nat.add_0_r. exact DST2. }
          apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
          rewrite LSB in J |- *.
          replace (length buf + (length bs + (1024 - length buf - length bs + 0)))%nat with 1024%nat in J by lia.
          exact J. }
        split.
        { change (so_buf so) with buf.
          rewrite length_app, app_assoc, firstn_app, length_app, LTB, LSB, Nat.sub_diag, firstn_O, app_nil_r.
          rewrite firstn_all2 by (rewrite length_app, LTB, LSB; lia). unfold to_bytes, zb. rewrite map_app. reflexivity. }
        change (so_buf so) with buf. unfold zlength. rewrite length_app. lia. }
      split; [split; [exact GOT2 | exact GUARD2] | exact SRC2]. }
    (* line-buffered, last newline at i > 0: the write function writes the first i bytes, the rest go to the
       emptied buffer *)
    pose proof (proj1 (Z.ltb_lt _ _) CI) as CI'.
    set (i := after_last_nl bs) in *.
    eapply (implAM_evt segs).
    { eapply (fwx_lbf_nl_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK RNG)
        with (lo := lo) (bs := bs) (S := S) (l := Z.of_nat (length bs)) (i := i) (Fp := s___stdout_FILE)
             (wend := BUF + 1024) (wpos := BUF + Z.of_nat (length buf));
        [ exact FC | exact SRC | exact BYT | reflexivity | reflexivity | exact CI' | exact EA0 | reflexivity |
          reflexivity
        | lia | lia | lia | lia | lia | exact (proj1 WFN) | exact (proj2 WFN) | exact ST | lia | lia | lia | exact MI |
          lia | lia | lia
        | exact RSTK | exact RFP | exact RSRC ]. }
    cbv beta. intros ms1 (j8 & m1 & -> & FR1 & MU1 & WM1 & MI1 & ST1).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
    transport_after_call segs m m1 MU1 WM1.
    assert (LFI : zlength (firstn (Z.to_nat i) bs) = i).
    { unfold zlength. rewrite length_firstn. lia. }
    replace (Z_to_bv 64 (wfn_of_w so) : word) with (Z_to_bv 64 (wfn_of_w (get_so st1)) : word)
      by (rewrite ESO1; reflexivity).
    assert (SRCa : bytes_at segs m1 S (to_bytes (firstn (Z.to_nat i) bs))).
    { rewrite <- zb_to_bytes. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in SRC.
      exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) SRC)). }
    eapply implAM_bind.
    { eapply (ZH_writefn St get_so set_so GS SS RNG) with (lo := lo) (S := S) (flags := flags) (mode := mode)
        (tail := tail) (canary := canary) (s := firstn (Z.to_nat i) bs);
        [ rewrite ESO1; exact ACT
        | unfold stdout_cells_w, lbf_of_w; rewrite ESO1, LBF; exact FC
        | exact FL64
        | rewrite ESO1; exact BUFB
        | rewrite ESO1; unfold zlength; exact BUFL
        | exact SRCa
        | reflexivity | reflexivity | rewrite LFI; reflexivity
        | rewrite ESP; exact ST1 | rewrite ESP; lia | exact GLO
        | split; [exact GOT | exact GUARD] | exact MI1
        | lia | lia
        | right; rewrite ESP; split; lia
        | rewrite ESP; solve_rng
        | eapply rng_sub; [exact RSRC | lia | lia]
        | exact RIMG
        | rewrite ESP; lia | lia ]. }
    cbv beta. intros [] st2 ms2 PO2.
    destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
      & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
    rewrite ESP in MU2, ST2. rewrite ESO1 in FC2 |- *.
    apply implAM_upd. cbv beta. rewrite GS. unfold st1. rewrite !SS.
    rewrite LFI.
    assert (FR2 : rw_cells segs m2 (bv_unsigned sp + -64) [CB 8 j8; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (rw_cells_transport segs _ m1 m2); [exact FR1 | exact MU2 | exact WM2 | cbn; lia]. }
    assert (BUF2 : rw_cells segs m2 BUF [CB 1024 bufbytes]).
    { eapply (rw_cells_transport segs _ m1 m2); [exact BUF0 | exact MU2 | exact WM2 | cbn; lia]. }
    assert (SRC2 : bytes_at segs m2 S (zb bs)).
    { eapply (bytes_at_transport segs _ m1 m2); [exact SRC | exact MU2 | cbn; rewrite LSB; lia]. }
    assert (SRCk : bytes_at segs m2 (S + i) (zb (skipn (Z.to_nat i) bs))).
    { pose proof SRC2 as X. rewrite <- (firstn_skipn (Z.to_nat i) bs), zb_app in X.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X]. rewrite zb_length, length_firstn in X.
      replace (S + i) with (S + Z.of_nat (Nat.min (Z.to_nat i) (length bs))) by lia. exact X. }
    clear FR1 BUF0 SRC SRCa BUFa BUFb BUFB FC.
    assert (KH1 : KHIGH <= bv_unsigned sp + -64) by lia.
    assert (ENV1 : ashenv m1).
    { eapply ashenv_transport; [exact ENV | exact MU1 | exact WM1 | apply ZH_ashsafe_high; [exact KH1 | exact
      ashsafe_nil]]. }
    assert (ENV2 : ashenv m2).
    { eapply ashenv_transport; [exact ENV1 | exact MU2 | exact WM2 |].
      apply ZH_ashsafe_high; [lia | apply ZH_ashsafe_file; exact ashsafe_nil]. }
    assert (AW1' : appW [(bv_unsigned sp + -64, bv_unsigned sp)]) by (apply appW_cons; [right; exact KH1 | apply
      appW_nil]).
    assert (AW2' : appW [(bv_unsigned sp + -64 - 144, bv_unsigned sp + -64); (s___stdout_FILE, s___stdout_FILE + 232)]).
    { apply appW_cons; [right; lia|]. apply appW_cons; [left; unfold KLOW; lia | apply appW_nil]. }
    pose proof (rclean_transport _ _ _ _ (rclean_transport _ _ _ _ RS1 MU1 WM1 AW1') MU2 WM2 AW2') as RS1b.
    pose proof (rclean_shclean _ _ RS1b) as SH1b.
    pose proof (rclean_transport _ _ _ _ (rclean_transport _ _ _ _ RB1 MU1 WM1 AW1') MU2 WM2 AW2') as RB1b.
    pose proof (rclean_shclean _ _ RB1b) as SH2b. unfold RBstdout_w in SH2b. cbn [r_lo r_hi r_rlo r_rhi] in SH2b.
    unfold stdout_cells_w in FC2. cbn [so_after_w so_buf zlength length Z.of_nat] in FC2. rewrite Z.add_0_r in FC2.
    eapply evtF_mono.
    { eapply (fwx_lbf_flushed_g segs s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek ZCA ZOK RNG (XC_a RNG)
        (memcpy_zh_a RNG)) with (lo := lo) (cap := 1024%nat) (bs := bs) (S := S) (l := Z.of_nat (length bs)) (i := i)
        (m := m2) (Fp := s___stdout_FILE) (wpos := BUF) (junk := bufbytes);
        [ exact FR2 | exact FC2 | exact BUF2 | lia | exact SRCk | reflexivity | lia | exact ST2 | lia | lia | exact MI2
        | lia | exact SEPF | lia | lia | lia | lia | lia | exact SEPS1 | lia | lia | lia | lia
        | eapply (xc_after_a RNG m2 (bv_unsigned sp) lo s___stdout_FILE BUF (S + i) (Z.of_nat (length bs) - i)
            (r_lo rs) (r_hi rs) (r_rlo rs) (r_rhi rs) BUF (s_ofl_lock + 0x420) s_ofl_lock (s_ofl_lock + 0x440)); xc_side
        | exact RSTK | exact RFP | eapply rng_sub; [exact RSRC | lia | lia] | exact RBUF ]. }
    cbv beta. intros ms' PO.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m3
      & -> & MU3 & WM3 & MI3 & ST3 & FC3 & DST3 & SRC3).
    unfold out_post_w, SR_w. do 16 eexists.
    split. { cbv delta [mkR]; reflexivity. }
    split. { apply (munch_trans _ m m1 m3).
             - eapply munch_in1; [| | exact MU1]; lia.
             - apply (munch_trans _ m1 m2 m3).
               + eapply munch_in2; [| | exact MU2]; lia.
               + eapply munch_in3; [| | exact MU3]; lia. }
    split. { eapply wmono_trans; [exact WM1 | eapply wmono_trans; [exact WM2 | exact WM3]]. }
    split; [exact MI3|]. split; [exact ST3|].
    assert (SRC3f : bytes_at segs m3 S (zb bs)).
    { eapply (bytes_at_transport segs _ m2 m3); [exact SRC2 | exact MU3 | cbn; rewrite LSB; lia]. }
    destruct SSP2 as [GOT2 GUARD2].
    assert (GOT3 : rw_cells segs m3 g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)]).
    { eapply (rw_cells_transport segs _ m2 m3); [exact GOT2 | exact MU3 | exact WM3 | cbn; lia]. }
    assert (GUARD3 : rw_cells segs m3 s___stack_chk_guard [C8 canary]).
    { eapply (rw_cells_transport segs _ m2 m3); [exact GUARD2 | exact MU3 | exact WM3 | cbn; lia]. }
    split.
    { unfold SINK_stdout_w. rewrite GS. cbn [so_active so_buf so_lbf_nl so_first so_after_w app]. split; [reflexivity|].
      exists flags, mode, tail, (zb (skipn (Z.to_nat i) bs) ++ skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes).
      split.
      { unfold stdout_cells_w, zlength. cbn [so_buf]. rewrite length_skipn.
        replace (BUF + Z.of_nat (length bs - Z.to_nat i)) with (BUF + (Z.of_nat (length bs) - i)) by lia. exact FC3. }
      split; [exact FL104|].
      split.
      { assert (J : rw_cells segs m3 BUF ([] ++ [CB (length (zb (skipn (Z.to_nat i) bs))) (zb (skipn (Z.to_nat i) bs));
            CB (1024 - length (zb (skipn (Z.to_nat i) bs)))%nat (skipn (length (zb (skipn (Z.to_nat i) bs))) bufbytes)]
            ++ [])) by exact DST3.
        apply rw_cells_merge in J. cbn [cells_size cells_bytes csize cbytes app Nat.add] in J. rewrite app_nil_r in J.
        replace (length (zb (skipn (Z.to_nat i) bs)) + (1024 - length (zb (skipn (Z.to_nat i) bs)) + 0))%nat
          with 1024%nat in J by (rewrite zb_length, length_skipn; lia).
        exact J. }
      split.
      { rewrite <- (zb_length (skipn (Z.to_nat i) bs)), firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all.
        reflexivity. }
      unfold zlength. rewrite length_skipn. lia. }
    split; [split; [exact GOT3 | exact GUARD3] | exact SRC3f].
Qed.
End ZPORT.

(** * fwrite to the stderr FILE in the two ASan builds: each build's [fwrite_diag_stmt], over its addresses *)
Section ZPORTW.
Context {rc : runConstT}.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variables s_fwrite s___lockfile s___unlockfile : Z.
Variables s___fwritex s___towrite c_256 s___stdio_close s___stdio_seek : Z.
Variables s___stdio_write s___stderr_FILE g___stack_chk_guard s___stack_chk_guard s_ofl_lock : Z.
Hypothesis ZCW : code_at segs s_fwrite (fill s_fwrite (fwrite_items s___lockfile s___fwritex s___unlockfile)).
Hypothesis ZOKW : items_okb s_fwrite 0 (fwrite_items s___lockfile s___fwritex s___unlockfile) = true.
Hypothesis ZCA : code_at segs s___fwritex (fill s___fwritex (__fwritex_items s___towrite c_256)).
Hypothesis ZOK : items_okb s___fwritex 0 (__fwritex_items s___towrite c_256) = true.
Hypothesis ZRG_s___stdio_write : (img_lo <= s___stdio_write /\ s___stdio_write + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s___stderr_FILE : (img_lo <= s___stderr_FILE /\ s___stderr_FILE + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_s_ofl_lock : (img_lo <= s_ofl_lock /\ s_ofl_lock + 0x1000 <= img_hi)%Z.
Hypothesis ZAL_s___stdio_write : Z.eqb (s___stdio_write mod 2) 0 = true.
(** The order of the guard, FILE and lock addresses: one boolean, each build's link proves it by computation. *)
Hypothesis ZORD : ((g___stack_chk_guard + 8 <=? s___stderr_FILE) && (s___stderr_FILE + 232 <=? s___stack_chk_guard) &&
  (s___stack_chk_guard + 8 <=? s_ofl_lock))%Z = true.
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Local Notation rng_aimg RNG := (rng RNG img_lo (img_hi - img_lo)).
Local Notation file_cells_w := (file_cells_w s___stdio_close s___stdio_seek).
Local Notation ssp_cells_w := (ssp_cells_w segs g___stack_chk_guard s___stack_chk_guard).
Local Notation implAM := (implAMg segs).
(** The kit theorem of the build that this section uses (MonadF): a Hypothesis with the build's statement, which each
    link closes by exact of the build's theorem. *)
Hypothesis implAM_post_evt : forall {St : Type} {A} RNG (c : Monad.M St A) s
    (Q Q' : A -> St -> machine_state -> Prop) ms,
  implAM RNG c s Q ms -> (forall a s' ms', Q a s' ms' -> evtF segs RNG (Q' a s') ms') -> implAM RNG c s Q' ms.
(** The stderr buffer: 0x18 bytes after the stdout lock in both ASan builds. *)
Local Notation EBUF := (s_ofl_lock + 0x18).

(** The callee __stdio_write: the build's [stdio_write_spec]. *)
Definition stdio_write_post_w {St : Type} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z)
    (tail : list byte) (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
  fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' Fp (file_cells_w flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
    /\ ssp_cells_w m' canary
    /\ st' = st.

Definition stdio_write_zh : Prop :=
  forall (St : Type) RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
         t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
         (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
         (buf s : list Z) (S lo : Z) (canary : word),
    rw_cells segs m Fp (file_cells_w flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
    bytes_at segs m B (to_bytes buf) ->
    bytes_at segs m S (to_bytes s) ->
    a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
    (fd = 1 \/ fd = 2) ->
    stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 112) -> (img_hi <= lo) ->
    ssp_cells_w m canary -> mem_inv segs m ->
    (0 <= Fp) -> (Fp + 232 <= lo) ->
    (Fp + 232 <= g___stack_chk_guard \/ g___stack_chk_guard + 8 <= Fp) ->
    (Fp + 232 <= s___stack_chk_guard \/ s___stack_chk_guard + 8 <= Fp) ->
    (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
    (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
    (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
    (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG B (zlength buf) -> rng RNG S (zlength s) ->
    rng_aimg RNG ->
    (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->
    implAM RNG (stdio_write (St:=St) fd buf s) st
          (stdio_write_post_w ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf
             tail (zlength s) lo canary m st)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 s___stdio_write) fc None m (seg_rom segs)).
Hypothesis ZHS : zhb (zhyp 0 stdio_write_zh).

Definition stderr_wfile0_w (m : mem) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells segs m s___stderr_FILE (file_cells_w flags wend e e s___stdio_write EBUF 0 2 mode 0xffffffff tail)
    /\ Z.land (bv_unsigned flags) 40 = 0
    /\ (wend = 0 \/ (wend = EBUF /\ e = EBUF))
    /\ 0 <= e < 2^63.

Section FwriteW.
  Context {St : Type}.
  Definition fwrite_diag_post_w (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (fc : bv 32) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                    t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(lo, bv_unsigned sp); (s___stderr_FILE, s___stderr_FILE + 232)] m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ stderr_wfile0_w m'
      /\ ssp_cells_w m' canary
      /\ st' = st.

  Definition fwrite_diag_stmt_w : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (lo : Z) (canary : word) (s : list Z),
      (forall RNG', towrite_zh_g segs s___towrite s___stdio_close s___stdio_seek RNG') ->
      stderr_wfile0_w m ->
      bytes_at segs m (bv_unsigned a0) (zb s) -> Forall (fun c => 0 <= c < 256) s -> 0 < zlength s < 2^31 ->
      a1 = Z_to_bv 64 (zlength s) -> a2 = Z_to_bv 64 1 -> a3 = Z_to_bv 64 s___stderr_FILE ->
      stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 240) -> (img_hi <= lo) ->
      (bv_unsigned a0 + zlength s <= lo \/ bv_unsigned sp <= bv_unsigned a0) ->
      (bv_unsigned a0 + zlength s <= s___stderr_FILE \/ s___stderr_FILE + 232 <= bv_unsigned a0) ->
      ssp_cells_w m canary -> mem_inv segs m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG (bv_unsigned a0) (zlength s) ->
      (bv_unsigned sp < 2^47) -> (bv_unsigned a0 + zlength s <= 2^47) ->
      implAM RNG (stderr_fwrite s : M St unit) st
            (fwrite_diag_post_w ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 s_fwrite) fc None m (seg_rom segs)).
End FwriteW.

Theorem fwrite_diag_w {St : Type} : @fwrite_diag_stmt_w St.
Proof using ZAL_s___stdio_write ZCA ZCW ZHS ZIMG ZOK ZOKW ZORD ZRG_s___stderr_FILE ZRG_s___stdio_write ZRG_s_ofl_lock
  implAM_post_evt. ltac2:(PinC.pin_clear [@ZAL_s___stdio_write; @ZCA; @ZCW; @ZHS; @ZIMG; @ZOK; @ZOKW; @ZORD;
  @ZRG_s___stderr_FILE; @ZRG_s___stdio_write; @ZRG_s_ofl_lock; @implAM_post_evt]).
  unfold fwrite_diag_stmt_w. intros until s. intros TW W0 SRC BYT LS -> -> -> ST LO GLO SEPS1 SEPS2 SSP MI RSTK RIMG
    RSRC SP47 S47.
  destruct W0 as (flags & mode & e & wend & tail & FC & FL40 & WEND & HE).
  pose proof (land8_of_land40 _ FL40) as FL8.
  pose proof ZRG_s___stdio_write as ZW. pose proof ZRG_s___stderr_FILE as ZE. pose proof ZRG_s_ofl_lock as ZL.
  pose proof ZIMG as ZI. pose proof (proj1 (Z.eqb_eq _ _) ZAL_s___stdio_write) as AW.
  destruct (andb_prop _ _ ZORD) as [O12 O3]. destruct (andb_prop _ _ O12) as [O1 O2]. clear O12.
  apply Z.leb_le in O1. apply Z.leb_le in O2. apply Z.leb_le in O3.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (bv_unsigned_in_range 64 a0) as RA0. unfold bv_modulus in RA0. cbn in RA0.
  pose proof (bytes_at_bound _ _ _ _ SRC) as BS. rewrite zb_length in BS.
  set (S := bv_unsigned a0) in *.
  assert (EA0 : a0 = Z_to_bv 64 S) by (subst S; symmetry; apply Z_to_bv_bv_unsigned).
  assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64) by (apply unsigned_lit; lia).
  unfold zlength in *.
  unfold stderr_fwrite. unfold zlength.
  replace (0 <? Z.of_nat (length s)) with true by (symmetry; apply Z.ltb_lt; lia).
  eapply (implAM_evt segs).
  { apply evtF_pc0'.
    eapply (fwrite_head_g segs s_fwrite s___lockfile s___unlockfile s___fwritex s___towrite c_256 s___stdio_close
      s___stdio_seek ZCW ZOKW ZCA ZOK RNG (TW RNG)) with (lo := lo) (S := S) (l := Z.of_nat (length s));
      first [ exact FC | exact FL8 | exact WEND | exact EA0 | reflexivity | exact ST | exact MI | exact RSTK | lia
            | eapply rng_sub; [exact RIMG | lia | lia] ]. }
  cbv beta. intros ms1 (t0' & t2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mode1 & j8 & m1 & -> & FR1
    & MU1 & WM1 & MI1 & ST1 & FC1).
  pose proof (bytes_at_transport segs _ m m1 _ _ SRC MU1 ltac:(cbn; rewrite zb_length; lia)) as SRC1.
  destruct SSP as [GOT GUARD].
  pose proof (rw_cells_transport segs _ m m1 _ _ GOT MU1 WM1 ltac:(cbn; lia)) as GOT1.
  pose proof (rw_cells_transport segs _ m m1 _ _ GUARD MU1 WM1 ltac:(cbn; lia)) as GUARD1.
  assert (FC1' : rw_cells segs m1 s___stderr_FILE (file_cells_w flags EBUF (EBUF + zlength (@nil Z)) EBUF
    s___stdio_write EBUF 0 2 mode1 0xffffffff tail)).
  { unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r. exact FC1. }
  clear FC1 GOT GUARD SRC FC.
  eapply implAM_post_evt.
  { eapply (ZHS St RNG) with (lo := lo) (S := S) (canary := canary) (buf := []) (fd := 2);
      first [ exact FC1' | apply bytes_at_nil; lia | exact SRC1 | reflexivity | right; reflexivity
            | left; reflexivity | rewrite ESP; exact ST1 | exact GLO | split; [exact GOT1 | exact GUARD1]
            | exact MI1 | exact RIMG | exact RSRC | rewrite ESP; solve_rng
            | right; rewrite ESP; split; lia
            | eapply rng_sub; [exact RIMG | unfold zlength; cbn [length Z.of_nat]; lia
                                          | unfold zlength; cbn [length Z.of_nat]; lia]
            | rewrite ?ESP; unfold zlength; cbn [length Z.of_nat]; lia ]. }
  cbv beta. intros [] st2 ms2 PO2.
  destruct PO2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2
    & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
  rewrite ESP in MU2, ST2.
  pose proof (rw_cells_transport segs _ m1 m2 _ _ FR1 MU2 WM2 ltac:(cbn; lia)) as FR2.
  eapply evtF_mono.
  { eapply (fwrite_tail_g segs s_fwrite s___lockfile s___unlockfile s___fwritex ZCW ZOKW RNG) with (lo := lo);
      first [ exact FR2 | exact ST2 | exact MI2 | exact RSTK | lia ]. }
  cbv beta. intros ms' (t0x & t1x & t2x & a1x & a2x & a3x & a4x & a5x & a6x & a7x & t3x & t4x & t5x & t6x & -> & ST3).
  unfold fwrite_diag_post_w. do 14 eexists. exists m2.
  split; [cbv delta [mkR]; reflexivity|].
  split. { apply (munch_trans _ m m1 m2); [exact MU1 | eapply munch_weaken; [| exact MU2]].
           unfold sub_fp; cbn [outside]; intros; lia. }
  split; [eapply wmono_trans; [exact WM1 | exact WM2]|]. split; [exact MI2|]. split; [exact ST3|].
  split.
  { exists flags, mode1, EBUF, EBUF, tail. split; [| split; [exact FL40 | split; [right; split; reflexivity | lia]]].
    rewrite Z.add_0_r in FC2. exact FC2. }
  split; [exact SSP2 | reflexivity].
Qed.
End ZPORTW.
