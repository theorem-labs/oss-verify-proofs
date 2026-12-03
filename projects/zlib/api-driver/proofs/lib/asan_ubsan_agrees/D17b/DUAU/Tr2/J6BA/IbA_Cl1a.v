(*                      (helper of          , claim                         ;             loan       ; the ASan owner's
          ): AU SPEED CARRY of the placed ASan A08-kit speed edition (         ) onto          's AU port, PROOF ONLY,
   statements SAME (                 ): the ASan text-local tactic blocks word for word, the zify flag #[local], and
   every symexF walk opened (symexF_open + the six sfo_*_o openers) with ONE side goal per sentence through dU1 / dstg
   (the AU walk's own sweep). *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                 (md5         ) with the patch list                           (2 patches). CODELENS' decode RE-WALKED on the both image (B:L123428 .. L123523): the code entry is read as two halfwords (NEW lemmas cl_read_lo16, cl_reasm, cl_bits_of; NEW hypothesis TABr: the entries' range) behind five UBSan checks; hold x25, bits x21 (zero-extended copy x18), have x24, the shadow addresses of lencode / lenbits in x30 / x31, lencode / lenbits from frames 464 / 440; decoded = + 0xf60 with here in x12, here >> 8 in x22, here.bits in x20; the PULL's head = + 0xe90. Every statement is RE-STATED. The header's offsets and register names are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                CODELENS' decode on the dsl ASan image.
   The body +0xd64: lencode's and lenbits' shadow bytes through the arm temps FA + 344 / 336, lencode through frame 424,
   lenbits through frame 408, BITS(lenbits) as `sllw -1; not; and hold` (J6BP/IbA_Cl0p's image-free mask lemmas), the
   entry's here.bits byte (its shadow byte first); here.bits <= bits: decoded (+0xeb0, a1 = the entry's address, s3 =
   here.bits). Else the PULL (+0xdc4: s4 = bits; the head +0xdc8): the byte at next (its shadow byte), the two shadow
   bytes again, lencode / lenbits again, hold += byte << s4, the entry again; s4 / bits += 8; short again: the head;
   else s4 = S + 144 again (+0xeac) and decoded. have = 0 calls in() (+0xdd8; return +0xddc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_Cl0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*           A08 speed (    (1) text-local lia; every Section lemma has Proof using, About SAME as the base edition):
   lia first over the goal-relevant facts only (LiaTuning's UNGUARDED prune, rv4_ids false), the whole-context lia
   after it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
(*           A08 speed (     step 2,     (2)): the context's case splits (disjunctions, <> facts, conjunctions
   holding one) are hidden in `id` before a walk, so lia runs without them; dstg retries a closer with ONE of them
   shown, then with all shown. Proof only (change, no new terms). *)
Local Ltac has_dn P :=
  lazymatch P with
  | _ \/ _ => idtac
  | ~ _ => idtac
  | ?A /\ ?B => first [ has_dn A | has_dn B ]
  end.
Local Ltac dhide := repeat match goal with H : ?P |- _ => has_dn P; change (id P) in H end.
Local Ltac dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac dstg tac :=
  first [ solve [ tac ]
        | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
        | solve [ dshow; tac ] ].
(** BOTH (b3), NEW: a code table entry's LOW HALFWORD, and the entry out of its two halfwords. The both inflateBack
    reads an entry as two halfwords (`lhu 2 ; lhu 0 ; sll 16 ; or`); image-free (the high halfword is
    J6S/InflMem.ctab_read_val) *)
Lemma cl_read_lo16 : forall (segs : list Segment) m A n f i a,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells segs m A 4 4 n f -> 0 <= i < n -> a = A + 4 * i ->
  exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn segs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) 2 = Some bs /\ bytes_le_to_Z bs = (f i) mod 65536.
Proof.
  intros segs m A n f i a Hc Hi ->. pose proof (Hc i Hi) as Hc1. unfold cell in Hc1.
  exists (firstn 2 (Z_to_le_bytes 4 (f i))). split.
  - exact (rdn_firstn segs m 4 (zw (A + 4 * i)) _ 2 Hc1 ltac:(lia)).
  - rewrite firstn_Z_to_le_bytes by lia. rewrite bytes_le_to_Z_of_Z.
    change (2 ^ (8 * Z.of_nat 2)) with 65536. reflexivity.
Qed.

Lemma cl_reasm : forall t, 0 <= t < 2 ^ 32 -> Z.lor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t * 2 ^ 16) (t mod 65536) = t.
Proof.
  intros t Ht.
  assert (E : Z.lor (code_val t * 2 ^ 16) (t mod 65536) = code_val t * 2 ^ 16 + t mod 65536).
  { symmetry. apply Z.add_nocarry_lor. apply Z.bits_inj'. intros k Hk.
    rewrite Z.land_spec, Z.bits_0. change 65536 with (2 ^ 16).
    destruct (Z.ltb_spec k 16) as [L|G].
    - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia. apply Bool.andb_false_r. }
  rewrite E, code_val_eq. change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296 in Ht.
  Z.to_euclidean_division_equations. lia.
Qed.

Lemma cl_bits_of : forall t, (t / 2 ^ 8) mod 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t.
Proof. intros t. rewrite code_bits_eq. reflexivity. Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
(* symexF's fast path for the TABLE walks: try only the rng facts whose base occurs in the address; symex's raw
   BITSv form (zaluw) is left for the walk's idx pass and its second symexF_acc *)
(*           A08 speed (    (2)): E1/SymEx2F.symexF_acc_div, text-local. Fast form first: only an rng fact whose base
   P occurs in the shadow address X / 2 ^ 3 + c, and its division side goal over the goal-relevant facts (LiaTuning's
   unguarded prune) before the whole context; then the original tactic word for word (acc_div_orig). *)
Local Ltac acc_div_orig :=
  lazymatch goal with
  | |- acc_in ?RNG (_, ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  end.
Local Ltac acc_div_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + _), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          lazymatch X with context [P] => idtac end;
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia
            | first [ solve [ prune_rel_ug; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ] ]
      end
  end.
Local Ltac symexF_acc_div ::= first [ acc_div_fast | acc_div_orig ].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of _), _) => rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; symexF_acc_div
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (_, ?n) =>
              match goal with
              | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (_, ?n) =>
              match goal with
              | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
(* symexF: name the address term, so that unification does not unfold BITSv inside it *)
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?lo ?len |- _ => apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.

(* the code points (BOTH): decoded, the PULL's head (have is tested there), in()'s return *)
Definition cl_C : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0xf60)).
Definition cl_P : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0xe90)).
Definition cl_R : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0xea4)).
Definition clC_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [cl_C] [].
Definition clP_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [cl_P] [].
Definition clPC_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [cl_P; cl_C] [].

(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
(*           A08 speed (     per-goal sentences): the six sfo_* side assertions OPENED only (the same tactics as
   sfo_* without their closers), then ONE side goal per sentence (`1: dU1 ...`): acc goals by symexF_acc, the others
   by sfo_*'s closers (symex_auto; sfo_sok's two lia splits; sfo_fb's intros branch), then the walk's own sweep
   tactic, each through dstg (hidden first, then one fact shown, then all shown). *)
Local Ltac sfo_sc_o := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_pins_o := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_vb_o := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_fb_o := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_o := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_acc_o := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac dU1 tac :=
  lazymatch goal with
  | |- exists (_ : bvmap 5 word), _ => idtac
  | |- acc_in _ _ => dstg ltac:(first [ solve [ symexF_acc ] | solve [ tac ] ])
  | |- _ => dstg ltac:(first [ solve [ symex_auto ]
                            | solve [ try (split; [lia|]); try (split; [lia|]); symex_auto ]
                            | solve [ intros; symex_cbn; solve [ auto | split; auto | lia ] ]
                            | solve [ tac ] ])
  end.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Section Dec.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits lb FN : Z) (codes : Z -> Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H24 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  (* BOTH (b3): lencode's and lenbits' shadow addresses are in t5 / t6 at the loop's head (IbA_Tab6a.tab_t_ok
     leaves them there; in()'s return leg reloads them from frames 272 / 264) *)
  Hypothesis H30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880).
  Hypothesis H31 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 136) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlb : 1 <= lb <= 7.
  Hypothesis DS : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA FN.
  Hypothesis HFN : 504 <= FN.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C464 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 464) 8 (S + 120).
  Hypothesis C440 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 440) 8 (S + 136).
  Hypothesis Clc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 120) 8 (S + 1384).
  Hypothesis Clb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 136) 4 lb.
  Hypothesis TAB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 1384) 4 4 1444 codes.
  (* BOTH (b3): the entry is read as two halfwords and put together again: the entries' range *)
  Hypothesis TABr : forall i, 0 <= i < 1444 -> 0 <= codes i < 2 ^ 32.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre h :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H24;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 120) ltac:(lia)) as R104; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (S + 136) ltac:(lia)) as R120;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R104, R120; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R104, R120;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.BITSv_bound h lb ltac:(lia)) as Bi;
    assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia);
    assert (B128 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv h lb < 128) by (change 128 with (2 ^ 7); lia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv h lb * 2 ^ 2 + (S + 1384)) ltac:(lia)) as RE;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv h lb * 2 ^ 2 + (S + 1384) + 3) ltac:(lia)) as RE3;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RE, RE3; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RE, RE3;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_bits_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv h lb))) as Rb;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.code_val_range (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv h lb))) as Rv;
    pose proof (TABr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv h lb) ltac:(lia)) as Ce;
    pose proof (Z.mod_pos_bound (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv h lb)) 65536 ltac:(lia)) as Rl.

  (* the decode's side goals: the two halves of the entry; the UBSan pointer checks; the entry put together *)
  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val _ =>
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.ctab_read_val OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _) 2 = Some bs /\ bytes_le_to_Z bs = _ mod 65536 =>
        apply (cl_read_lo16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    | |- Z.lxor (if _ <? _ then 1 else 0) (if _ <? _ then 1 else 0) <> 0 =>
        rewrite ?Z.mod_small by lia;
        match goal with |- Z.lxor (if ?a <? ?b then 1 else 0) (if ?c <? ?d then 1 else 0) <> 0 =>
          destruct (Z.ltb_spec a b), (Z.ltb_spec c d); vm_compute; lia end
    | |- context [Z.lor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val ?c * 2 ^ 16) (?c mod 65536)] =>
        rewrite (cl_reasm c) by lia; rewrite ?cl_bits_of; rewrite ?Z.mod_small by lia; lia
    end.

  Local Ltac idx := rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_Cl0p.ib_idx0_probe, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_Cl0p.ib_idx0_probe' by (first [lia | nia]).

  (** here.bits <= bits: decoded (a2 = here, s6 = here >> 8, s4 = here.bits, s2 = bits) *)
  Local Ltac swW1 := dU1 ltac:(try idx; try symexF_acc; try cl_side; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd); try sh_rd; try sh_sep; try side).   (*           AU carry: walk W1's own sweep, one side goal *)
  Lemma cl_dec_hit : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 64 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)) <= bits ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb) / 2 ^ 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 20; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using C440 C464 Clb Clc FpF FpS FpSs H24 H30 H31 H9 HFA HS HSa Hlb TAB TABr Zs.
    intros H26 H18 Hh Hb Hcb. pre hold. unfold tab_L, cl_C.
    dhide. symexF_open s6a_segs clC_C 60%nat [false; true; true; true; true; false; false; true]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (30, EVar 34%nat);
       (31, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 8); (40%nat, 65536); (41%nat, 64); (42%nat, 65536)]
      NoRegions [FA; hold; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136; lb;
                 code_val (codes (BITSv hold lb)); bits; codes (BITSv hold lb) mod 65536] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xde4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1. 1: swW1.
    1: swW1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDH" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-CDH" T end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G12-CDH" G end; fail]|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; first [rewrite (cl_reasm _) by lia; reflexivity | match goal with |- ?G => idtac "G22-CDH" G end; fail]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-CDH" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-CDH" G end; fail]|].
    fr_done Hfr.
  Qed.

  (** here.bits > bits: to the PULL's head with s2 = bits and s4 = here.bits *)
  Local Ltac swW2 := dU1 ltac:(try idx; try symexF_acc; try cl_side; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd); try sh_rd; try sh_sep; try side).   (*           AU carry: walk W2's own sweep, one side goal *)
  Lemma cl_dec_short : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 64 ->
    bits < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_P) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold lb)))
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 20; 22]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using C440 C464 Clb Clc FpF FpS FpSs H24 H30 H31 H9 HFA HS HSa Hlb TAB TABr Zs.
    intros H26 H18 Hh Hb Hcb. pre hold. unfold tab_L, cl_P.
    dhide. symexF_open s6a_segs clP_C 60%nat [false; true; true; true; true; false; false; false]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (30, EVar 34%nat);
       (31, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 8); (40%nat, 65536); (41%nat, 64); (42%nat, 65536)]
      NoRegions [FA; hold; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136; lb;
                 code_val (codes (BITSv hold lb)); bits; codes (BITSv hold lb) mod 65536] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xde4))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2. 1: swW2.
    1: swW2.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDS" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-CDS" T end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-CDS" G end; fail]|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-CDS" G end; fail]|].
    fr_done Hfr.
  Qed.

  (** the PULL: one byte b at next x (an input range [P, P + L) with shz shadow), hold += b << bits, the entry again *)
  Section Pull.
  Variables (NF x b P L have : Z).
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32).
  (* BOTH (b3): t3 = 2, the bound of the UBSan check of next + 1 *)
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  (* BOTH (b3): the UBSan check `bgeu next + 1,2`: next is not null *)
  Hypothesis Hx0 : 0 < x.
  Hypothesis AmP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng P L.
  Hypothesis AmN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng NF 64.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis DNF : NF + 64 <= FA \/ FA + FN <= NF.
  Hypothesis Zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M P L.
  Hypothesis Cnx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 32) 8 x.
  Hypothesis Cb : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M x 1 b.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None.
  Hypothesis FpN : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (NF + 32) 8.
  Hypothesis FpNs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ((NF + 32) / 2 ^ 3 + 2147450880) 1.
  Hypothesis FpP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG P L.
  Hypothesis FpPs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre2 hold bits :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.shadow_of_range x ltac:(clear - HP Hx HPL; lia)) as Rx; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in Rx; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 6 ltac:(lia) ltac:(lia)) as P6;
    assert (BB : 0 <= b * 2 ^ bits < 2 ^ 14) by (clear - Hbb P0 P6; nia);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.shadow_apart_or NF 64 S 7176 x) as _.

  Local Ltac swW3 Rq := dU1 ltac:(try exact Rq; try (rewrite ?zalu_sll_small by lia; idx); try symexF_acc; try cl_side; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd); try sh_rd; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_sep); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_sep; try side).   (*           AU carry: walk W3's own sweep, one side goal *)
  Local Ltac swW4 Rq := dU1 ltac:(try exact Rq; try (rewrite ?zalu_sll_small by lia; idx); try symexF_acc; try cl_side; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd); try sh_rd; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_sep); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_sep; try side).   (*           AU carry: walk W4's own sweep, one side goal *)
  Lemma cl_pull_more : forall hd bt,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bt -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw have ->
    0 <= hd < 2 ^ bt -> 0 <= bt <= 6 -> 0 < have < 2 ^ 31 ->
    bt + 8 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_P) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cl_P) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (b * 2 ^ bt + hd) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bt + 8)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (have - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits (codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (b * 2 ^ bt + hd) lb)))
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 18; 20; 21; 22; 24; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using AmN AmP AmS C440 C464 Cb Clb Clc Cnx DNF DNS DPN DS FpF FpN FpP FpPs FpS FpSs H23 H24 H28 H30 H31 H9 HFA HFN HL HNF HP HPL HS HSa Hbb Hlb Hx Hx0 TAB TABr WN Zp Zs.
    intros hd bt H26 H18 H20 H21 Hh Hb Hhv Hcb. pre (b * 2 ^ bt + hd). pre2 hd bt. unfold cl_P.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs clPC_C 90%nat [true; true; true; false; false; true; true; true; true; false; false; false]
        [RVal (EVar 42%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (24, EVar 44%nat); (17, EVar 45%nat); (28, ELit 2); (30, EVar 34%nat); (31, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; have; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xe90))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk. 1: swW3 Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM0" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-PM0" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-PM0" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-PM0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-PM0" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-PM0" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-PM0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      dhide. symexF_open s6a_segs clPC_C 90%nat [true; true; true; true; true; false; true; true; true; true; false; false; false]
        [RVal (EVar 42%nat); RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 43%nat);
         RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 40%nat); RVal (EVar 46%nat)]
        [(9, EVar 32%nat); (23, ELit 2147450880); (25, EVar 33%nat); (21, EVar 41%nat); (18, EVar 41%nat);
         (24, EVar 44%nat); (17, EVar 45%nat); (28, ELit 2); (30, EVar 34%nat); (31, EVar 35%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 65536); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 65536); (47%nat, 8)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_val (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; have; NF + 32;
                   codes (BITSv (b * 2 ^ bt + hd) lb) mod 65536; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0xe90))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk. 1: swW4 Rk.
      1: swW4 Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-PM1" T end; fail]|].
      split; [symex_reg HR (25%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia | match goal with |- ?G => idtac "G25-PM1" G end; fail]|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G21-PM1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [f_equal; rewrite ?Z.mod_small by lia; lia | match goal with |- ?G => idtac "G18-PM1" G end; fail]|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [f_equal; rewrite ?szwrap32_small by lia; lia | match goal with |- ?G => idtac "G24-PM1" G end; fail]|].
      split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [rewrite ?zalu_sll_small by nia; idx; rewrite (cl_reasm _) by lia; rewrite cl_bits_of; reflexivity | match goal with |- ?G => idtac "G20-PM1" G end; fail]|].
      fr_done Hfr.
  Qed.
  End Pull.
End Dec.
End FXG.
