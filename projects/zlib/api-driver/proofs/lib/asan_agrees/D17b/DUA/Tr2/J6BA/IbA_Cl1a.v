(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                CODELENS' decode on the dsl ASan image.
   The body +0xd64: lencode's and lenbits' shadow bytes through the arm temps FA + 344 / 336, lencode through frame 424,
   lenbits through frame 408, BITS(lenbits) as `sllw -1; not; and hold` (J6BP/IbA_Cl0p's image-free mask lemmas), the
   entry's here.bits byte (its shadow byte first); here.bits <= bits: decoded (+0xeb0, a1 = the entry's address, s3 =
   here.bits). Else the PULL (+0xdc4: s4 = bits; the head +0xdc8): the byte at next (its shadow byte), the two shadow
   bytes again, lencode / lenbits again, hold += byte << s4, the entry again; s4 / bits += 8; short again: the head;
   else s4 = S + 144 again (+0xeac) and decoded. have = 0 calls in() (+0xdd8; return +0xddc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_Cl0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*           A08 speed (    (1) text-local lia; every Section lemma has Proof using, About SAME as the base edition):
   lia first over the goal-relevant facts only (LiaTuning's UNGUARDED prune, rv4_ids false), the whole-context lia
   after it. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ => Ltac2.Std.clear
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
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
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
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
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
(* symexF: name the address term, so that unification does not unfold BITSv inside it *)
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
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

(* the code points: decoded, the PULL's head, in()'s return *)
Definition cl_C : Z := (addr! (AddrA.f_inflateBack + 0xeb8)).
Definition cl_P : Z := (addr! (AddrA.f_inflateBack + 0xdd0)).
Definition cl_R : Z := (addr! (AddrA.f_inflateBack + 0xde4)).
Definition clC_C : cfg := CFG [] [] [] [cl_C] [].
Definition clP_C : cfg := CFG [] [] [] [cl_P] [].
Definition clPC_C : cfg := CFG [] [] [] [cl_P; cl_C] [].

Section Dec.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits lb FN : Z) (codes : Z -> Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hlb : 1 <= lb <= 7.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C344 : cell s6a_segs M (FA + 344) 8 ((S + 120) / 2 ^ 3 + 2147450880).
  Hypothesis C336 : cell s6a_segs M (FA + 336) 8 ((S + 136) / 2 ^ 3 + 2147450880).
  Hypothesis C424 : cell s6a_segs M (FA + 424) 8 (S + 120).
  Hypothesis C408 : cell s6a_segs M (FA + 408) 8 (S + 136).
  Hypothesis Clc : cell s6a_segs M (S + 120) 8 (S + 1384).
  Hypothesis Clb : cell s6a_segs M (S + 136) 4 lb.
  Hypothesis TAB : cells s6a_segs M (S + 1384) 4 4 1444 codes.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre h :=
    dhide; unfold SHB in H24;
    pose proof (shadow_of_range (S + 120) ltac:(lia)) as R104; pose proof (shadow_of_range (S + 136) ltac:(lia)) as R120;
    rewrite shadow_of_div in R104, R120; unfold SHB in R104, R120;
    pose proof (BITSv_bound h lb ltac:(lia)) as Bi;
    assert (Bi7 : 2 ^ lb <= 2 ^ 7) by (apply Z.pow_le_mono_r; lia);
    assert (B128 : 0 <= BITSv h lb < 128) by (change 128 with (2 ^ 7); lia);
    pose proof (shadow_of_range (S + 1384 + BITSv h lb * 2 ^ 2 + 1) ltac:(lia)) as RE;
    rewrite shadow_of_div in RE; unfold SHB in RE;
    pose proof (code_bits_range (codes (BITSv h lb))) as Rb.

  Local Ltac cl_side :=
    lazymatch goal with
    | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
        apply (ctab_read_bits s6a_segs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
    end.

  Local Ltac idx := rewrite ?ib_idx0_probe, ?ib_idx0_probe' by (first [lia | nia]).

  (** here.bits <= bits: decoded *)
  Local Ltac sw1 := dU1 ltac:(try idx; try symexF_acc; try cl_side; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd); try sh_rd; try sh_sep; try side).   (*           A08 speed: one side goal by the walk's sweep *)
  Lemma cl_dec_hit : getr R 27 = zw hold -> getr R 18 = zw bits -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 64 ->
    code_bits (codes (BITSv hold lb)) <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_L) M s6a_rom) (mkst R' (zw cl_C) M s6a_rom)
      /\ getr R' 11 = zw (S + 1384 + 4 * BITSv hold lb) /\ getr R' 24 = zw (code_bits (codes (BITSv hold lb)))
      /\ (forall q, reg_in q [10; 11; 12; 24]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S hold bits lb codes H9 H24 HFA HS HSa Hlb Zs C344 C336 C424 C408 Clc Clb TAB RNG FpF FpS FpSs.
    intros H26 H18 Hh Hb Hcb. pre hold. unfold tab_L, cl_C.
    dhide. symexF_open s6a_segs clC_C 40%nat [true; false; false; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 8); (40%nat, 256); (41%nat, 64)]
      NoRegions [FA; hold; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136; lb;
                 code_bits (codes (BITSv hold lb)); bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0xd6c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1.
    1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1.
    1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1.
    1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1.
    1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1.
    1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1.
    1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1. 1: sw1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDH" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-CDH" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; idx; f_equal; lia|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** here.bits > bits: to the PULL's head with s4 = bits *)
  Local Ltac sw2 := dU1 ltac:(try idx; try symexF_acc; try cl_side; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd); try sh_rd; try sh_sep; try side).   (*           A08 speed: one side goal by the walk's sweep *)
  Lemma cl_dec_short : getr R 27 = zw hold -> getr R 18 = zw bits -> 0 <= hold < 2 ^ 64 -> 0 <= bits < 64 ->
    bits < code_bits (codes (BITSv hold lb)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw tab_L) M s6a_rom) (mkst R' (zw cl_P) M s6a_rom)
      /\ getr R' 22 = zw bits /\ getr R' 24 = zw (code_bits (codes (BITSv hold lb)))
      /\ (forall q, reg_in q [10; 11; 12; 24; 22]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S hold bits lb codes H9 H24 HFA HS HSa Hlb Zs C344 C336 C424 C408 Clc Clb TAB RNG FpF FpS FpSs.
    intros H26 H18 Hh Hb Hcb. pre hold. unfold tab_L, cl_P.
    dhide. symexF_open s6a_segs clP_C 40%nat [true; false; false; false]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 41%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 8); (40%nat, 256); (41%nat, 64)]
      NoRegions [FA; hold; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136; lb;
                 code_bits (codes (BITSv hold lb)); bits] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0xd6c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2.
    1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2.
    1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2.
    1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2.
    1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2.
    1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2.
    1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2. 1: sw2.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-CDS" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-CDS" T end; fail]|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** the PULL: one byte b at next x (an input range [P, P + L) with shz shadow), hold += b << bits, the entry again *)
  Section Pull.
  Variables (NF x b P L have : Z).
  Hypothesis H23 : getr R 23 = zw (NF + 32).
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis AmN : LayoutA.amem_rng NF 64.
  Hypothesis DPN : P + L <= NF + 32 \/ NF + 40 <= P.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis DNF : NF + 64 <= FA \/ FA + FN <= NF.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cnx : cell s6a_segs M (NF + 32) 8 x.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None.
  Hypothesis FpN : rng RNG (NF + 32) 8.
  Hypothesis FpNs : rng RNG ((NF + 32) / 2 ^ 3 + 2147450880) 1.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre2 hold bits :=
    dhide; pose proof (shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx; unfold SHB in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 6 ltac:(lia) ltac:(lia)) as P6;
    assert (BB : 0 <= b * 2 ^ bits < 2 ^ 14) by nia;
    pose proof (LayoutA.shadow_apart_or NF 64 S 7176 x) as _.

  Local Ltac byte_run pc0 dirs0 dirs1 rd0 pins0 :=
    idtac.

  Local Ltac sw3 Rq := dU1 ltac:(try exact Rq; try (rewrite ?zalu_sll_small by lia; idx); try symexF_acc; try cl_side; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_rd); try sh_rd; try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end; sh_sep); try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] => replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end; sh_sep); try sh_sep; try side).   (*           A08 speed: one side goal by the walk's sweep *)
  Lemma cl_pull_more : forall hd bt,
    getr R 27 = zw hd -> getr R 18 = zw bt -> getr R 22 = zw bt -> getr R 21 = zw have ->
    0 <= hd < 2 ^ bt -> 0 <= bt <= 6 -> 0 < have < 2 ^ 31 ->
    bt + 8 < code_bits (codes (BITSv (b * 2 ^ bt + hd) lb)) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_P) M s6a_rom)
                  (mkst R' (zw cl_P) (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) s6a_rom)
      /\ getr R' 27 = zw (b * 2 ^ bt + hd) /\ getr R' 18 = zw (bt + 8) /\ getr R' 22 = zw (bt + 8)
      /\ getr R' 21 = zw (have - 1) /\ getr R' 24 = zw (code_bits (codes (BITSv (b * 2 ^ bt + hd) lb)))
      /\ (forall q, reg_in q [10; 11; 12; 18; 24; 22; 21; 27]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S lb FN codes H9 H24 HFA HS HSa Hlb DS AmS HFN Zs C344 C336 C424 C408 Clc Clb TAB RNG FpF FpS FpSs NF x b P L have H23 HNF Hbb HP HL HPL Hx AmP AmN DPN DNS DNF Zp Cnx Cb WN FpN FpP FpPs.
    intros hd bt H26 H18 H20 H21 Hh Hb Hhv Hcb. pre (b * 2 ^ bt + hd). pre2 hd bt. unfold cl_P.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - dhide. symexF_open s6a_segs clPC_C 60%nat [true; false; true; false; false; true]
        [RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 35%nat);
         RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0);
         RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 41%nat); (22, EVar 41%nat);
         (21, EVar 44%nat); (23, EVar 45%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 256); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_bits (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; have; NF + 32] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0xdd0))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM0" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-PM0" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-PM0" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G19-PM0" G end; fail]|].
      fr_done Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      dhide. symexF_open s6a_segs clPC_C 60%nat [true; true; true; true; false; false; true]
        [RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 35%nat);
         RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0);
         RVal (EVar 40%nat)]
        [(9, EVar 32%nat); (25, ELit 2147450880); (27, EVar 33%nat); (18, EVar 41%nat); (22, EVar 41%nat);
         (21, EVar 44%nat); (23, EVar 45%nat)]
        [(32%nat, 2^59); (33%nat, 2^6); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48); (38%nat, 2^48);
         (39%nat, 8); (40%nat, 256); (41%nat, 7); (42%nat, 2^47); (43%nat, 256); (44%nat, 2^31); (45%nat, 2^48);
         (46%nat, 8)]
        NoRegions [FA; hd; (S + 120) / 2 ^ 3 + 2147450880; (S + 136) / 2 ^ 3 + 2147450880; S + 120; S + 1384; S + 136;
                   lb; code_bits (codes (BITSv (b * 2 ^ bt + hd) lb)); bt; x; b; have; NF + 32; k] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflateBack + 0xdd0))) M s6a_rom) R' HR Hfr Hms.
      6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      1: sw3 Rk. 1: sw3 Rk. 1: sw3 Rk.
      all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-PM1" G end.
      dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-PM1" T end; fail]|].
      split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [f_equal; rewrite ?zalu_sll_small by nia; lia
                                                               | match goal with |- ?G => idtac "G26-PM1" G end; fail]|].
      split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
      split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G19-PM1" G end; fail]|].
      fr_done Hfr.
  Qed.
  End Pull.
End Dec.
End FXG.
