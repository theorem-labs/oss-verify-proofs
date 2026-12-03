(* ZIB_A, arm group TABLE (       ,           ): CODELENS' repeat 16's finisher, the check and the fill on the dsl ASan
   image (IbA_Cl6a has 17 / 18's finishers; the comment there maps the code). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab2a IbA_Cl2a IbA_Cl4a IbA_Cl6a.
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
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

Section S16.
  (* zlib 1.4 (                       ): from +0x10ac: have's shadow byte through s3, have through frame 384,
     DROPBITS(here.bits), s4 = nlen's shadow address from frame 32, have <> 0, lens[have - 1] (lens from frame 440, its
     shadow byte), s8 = &codes from frame 80, copy = 3 + BITS(2), to the check +0x1134 (1.3.1 reloaded in_desc too) *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FN hold bits hb hv : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H19 : getr R 24 = zw hb.
  Hypothesis H22 : getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H18 : getr R 18 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hhb : 0 <= hb <= 7.
  Hypothesis Hb : hb + 2 <= bits < 64.
  Hypothesis Hhv : 0 <= hv <= 316.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Chv : cell s6a_segs M (S + 156) 4 hv.
  Hypothesis C384 : cell s6a_segs M (FA + 384) 8 (S + 156).
  Hypothesis C32 : cell s6a_segs M (FA + 32) 8 ((S + 148) / 2 ^ 3 + 2147450880).
  Hypothesis C440 : cell s6a_segs M (FA + 440) 8 (S + 168).
  Hypothesis C80 : cell s6a_segs M (FA + 80) 8 (S + 1384).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    dhide; unfold SHB in H24;
    pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140; rewrite shadow_of_div in R140; unfold SHB in R140;
    pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132; rewrite shadow_of_div in R132; unfold SHB in R132;
    pose proof (Z.div_pos hold (2 ^ hb) ltac:(lia) ltac:(apply Z.pow_pos_nonneg; lia)) as Dp;
    pose proof (Z.div_le_upper_bound hold (2 ^ hb) hold ltac:(apply Z.pow_pos_nonneg; lia)
                  ltac:(pose proof (Z.pow_pos_nonneg 2 hb ltac:(lia) ltac:(lia)); nia)) as Du.

  (** have <> 0: len = lens[have - 1], copy = 3 + BITS(2), on to the check *)
  Lemma r16_fin : forall len, 0 < hv -> 0 <= len < 65536 ->
    cell s6a_segs M (S + 168 + (hv - 1) * 2 ^ 1) 2 len ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r16_D) M s6a_rom) (mkst R' (zw cl_K) M s6a_rom)
      /\ getr R' 11 = zw len /\ getr R' 12 = zw (hold / 2 ^ hb mod 2 ^ 2 + 3) /\ getr R' 27 = zw (hold / 2 ^ hb / 2 ^ 2)
      /\ getr R' 18 = zw (bits - hb - 2) /\ getr R' 24 = zw (S + 1384)
      /\ getr R' 20 = zw ((S + 148) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [10; 11; 12; 18; 24; 20; 27]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S hold bits hb hv H9 H19 H22 H24 H26 H18 HFA HS HSa Hh Hhb Hb Hhv Zs Chv C384 C32 C440 C80 RNG FpF FpS FpSs.
    intros len Hpos Hlen Clen. pre. unfold r16_D, cl_K.
    pose proof (shadow_of_range (S + 168 + (hv - 1) * 2 ^ 1) ltac:(lia)) as RL. rewrite shadow_of_div in RL.
    unfold SHB in RL.
    assert (AE : (hv * 2 ^ 32 + -4294967296) mod 2 ^ 64 / 2 ^ 31 = (hv - 1) * 2 ^ 1).
    { rewrite Z.mod_small by lia. replace (hv * 2 ^ 32 + -4294967296) with ((hv - 1) * 2 ^ 1 * 2 ^ 31) by lia.
      rewrite Z.div_mul by lia. reflexivity. }
    dhide. symexF_open s6a_segs clK_C 30%nat [false; true; false]
      [RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (EVar 42%nat)]
      [(9, EVar 32%nat); (24, EVar 33%nat); (19, EVar 34%nat); (25, ELit 2147450880); (27, EVar 35%nat);
       (18, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 8); (34%nat, 2^60); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^48); (38%nat, 317);
       (39%nat, 2^60); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 65536)]
      NoRegions [FA; hb; (S + 156) / 2 ^ 3 + 2147450880; hold; bits; S + 156; hv; (S + 148) / 2 ^ 3 + 2147450880;
                 S + 168; S + 1384; len]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x10ac))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite AE; try (match goal with |- exists bs, rdn _ _ (zw (S + 168 + (hv - 1) * 2 ^ 1)) 2 = Some bs /\ _ = _ => unfold cell in Clen; eexists; split; [exact Clen|]; rewrite bytes_le_Z_to_le by lia; apply Z.mod_small; change (8 * Z.of_nat 2) with 16; lia end); refold; try sh_rd; try sh_sep; try side).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-F16" G end.
    dshow. exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-F16" T end; fail]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G12-F16" G end; fail]|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G26-F16" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End S16.
End FXG.
