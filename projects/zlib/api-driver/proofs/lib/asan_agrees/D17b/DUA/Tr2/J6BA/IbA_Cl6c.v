(* ZIB_A, arm group TABLE (       ,           ): CODELENS' repeat check and fill on the dsl ASan image, continued
   (IbA_Cl6a maps the code): 16 with have = 0 and the check's overflow are "invalid bit length repeat" (s6 = left, mode =
   BAD, the head); the check passes into the fill, whose trips keep have in a3 and end by storing it and falling into the
   loop's check. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab2a IbA_Cl2a IbA_Cl4a IbA_Cl6a IbA_Cl6b.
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
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

(* the fill's index as the walk computes it (zero-extend, then times 2) *)
Lemma zext2 : forall h, 0 <= h < 2 ^ 31 -> h * 2 ^ 32 mod 2 ^ 64 / 2 ^ 31 = h * 2 ^ 1.
Proof.
  intros h Hh. rewrite Z.mod_small by lia. replace (h * 2 ^ 32) with (h * 2 ^ 1 * 2 ^ 31) by lia.
  rewrite Z.div_mul by lia. reflexivity.
Qed.

Section Bad.
  (* zlib 1.4 (                       ): both BAD ends (+0x221c from 16 with have = 0, +0x1460 from the check) store
     the msg, take s3 = left from frame 392, a2 = put from frame 296, s10 = in() from frame 400 (s6 = ZP again from
     s10), mode = BAD at +0x2008, and the head stores left back to frame 392 *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP FN left PT : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H22 : getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H26z : getr R 26 = zw ZP.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hlf : 0 <= left < 2 ^ 63.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + FN <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C184 : cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)).
  Hypothesis ShZ : cell s6a_segs M (shadow_of (ZP + 48)) 1 0.
  Hypothesis C192 : cell s6a_segs M (FA + 200) 8 (ZP + 48).
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)).
  Hypothesis Sh8 : cell s6a_segs M (shadow_of (S + 8)) 1 0.
  Hypothesis C400 : cell s6a_segs M (FA + 392) 8 left.
  Hypothesis C376 : cell s6a_segs M (FA + 368) 8 (S + 8).
  Hypothesis Cbad : cell s6a_segs M (FA + 272) 8 BAD.
  Hypothesis C296 : cell s6a_segs M (FA + 296) 8 PT.
  Hypothesis C401 : cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in.
  Hypothesis WZ : forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis W392 : forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    dhide; unfold SHB in H24; unfold BAD in Cbad |- *; unfold pcb_disp, tab_msg_rep;
    pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ; pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8;
    unfold SHB in RZ, R8;
    pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140; rewrite shadow_of_div in R140; unfold SHB in R140;
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS;
    pose proof (LayoutA.shadow_apart_or ZP 112 FA FN (ZP + 48) AmZ AmF ltac:(lia)) as AZF;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ;
    pose proof (LayoutA.shadow_apart_or S 7176 FA FN (S + 8) AmS AmF ltac:(lia)) as ASF;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZZ;
    pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132; rewrite shadow_of_div in R132; unfold SHB in R132;
    assert (C296m : cell s6a_segs M (FA + 296) 8 (PT mod 2 ^ 64))
      by (unfold cell in C296 |- *; rewrite Z_to_le_bytes_mod64 by lia; exact C296);
    pose proof (Z.mod_pos_bound PT (2 ^ 64) ltac:(lia)) as HPT.

  Local Ltac ptread :=
    match goal with
    | Hc : cell s6a_segs M (FA + 296) 8 (PT mod 2 ^ 64), Hb : 0 <= PT mod 2 ^ 64 < 2 ^ 64 |- _ =>
        apply (ib_cell_read8 M (FA + 296) (PT mod 2 ^ 64)); [exact Hc | exact Hb | reflexivity]
    end.

  (** 16 with have = 0 (r1, 10-31: also DROPBITS(here.bits)'s hold / bits, s4 = S + 144 and s9 = in_desc reloaded,
      for the BAD end's IBHEAD / IBVARS) *)
  Lemma r16_zero : forall hold bits hb, cell s6a_segs M (S + 156) 4 0 ->
    cell s6a_segs M (FA + 384) 8 (S + 156) -> cell s6a_segs M (FA + 32) 8 ((S + 148) / 2 ^ 3 + 2147450880) ->
    getr R 24 = zw hb -> getr R 27 = zw hold -> getr R 18 = zw bits ->
    0 <= hold < 2 ^ 64 -> 0 <= hb <= 7 -> hb + 2 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw r16_D) M s6a_rom)
      (mkst R' (zw pcb_disp)
         (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_rep)) (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                 (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
      /\ getr R' 19 = zw left /\ getr R' 12 = zw PT /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 22 = zw ZP
      /\ getr R' 27 = zw (hold / 2 ^ hb) /\ getr R' 18 = zw (bits - hb)
      /\ getr R' 20 = zw ((S + 148) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [10; 11; 12; 18; 19; 20; 22; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 H22 H24 H26z HFA HS HSa HZ HZa Hlf DS DZS DZF AmS AmZ AmF HFN Zs C184 ShZ C192 C368 Sh8 C400 C376 Cbad C296 C401 WZ W8 W392 RNG FpF FpS FpSs FpZ FpZs.
    intros hold bits hb Chv C384 C32 H19 H26 H18 Hh Hhb Hb. pre. unfold r16_D.
    dhide. symexF_open s6a_segs itD_C 40%nat [false; false; false; true; true]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat);
       RVal (EVar 46%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (19, EVar 33%nat); (25, ELit 2147450880); (24, EVar 34%nat); (27, EVar 35%nat);
       (18, EVar 36%nat); (26, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 8); (35%nat, 2^64); (36%nat, 64); (37%nat, 2^47); (38%nat, 2^48);
       (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^60); (43%nat, 2^63); (44%nat, 2^64); (45%nat, 2^48);
       (46%nat, 2^48)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; hb; hold; bits; ZP; S + 156; (S + 148) / 2 ^ 3 + 2147450880;
                 shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); left; PT mod 2 ^ 64; AddrA.f_ib_in; S + 8]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x10ac))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z16" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-Z16" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | apply zw_mod]|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (27%bv : reg) as A; rewrite A; rewrite ?zalu_srl_small by lia;
            first [reflexivity | f_equal; lia | match goal with |- ?G => idtac "G26-Z16" G end; fail]|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** the check overflows: have + copy > nlen + ndist *)
  Lemma cl_k_bad : forall hv nl nd cp, 0 <= hv <= 316 -> 257 <= nl <= 286 -> 1 <= nd <= 30 ->
    3 <= cp <= 138 -> nl + nd < hv + cp ->
    getr R 12 = zw cp -> getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) ->
    cell s6a_segs M (FA + 384) 8 (S + 156) ->
    cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 232) 8 (S + 148) ->
    cell s6a_segs M (FA + 224) 8 (S + 152) ->
    cell s6a_segs M (S + 156) 4 hv -> cell s6a_segs M (S + 148) 4 nl -> cell s6a_segs M (S + 152) 4 nd ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_K) M s6a_rom)
      (mkst R' (zw pcb_disp)
         (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_rep)) (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                 (zw (FA + 392)) (Z_to_le_bytes 8 left)) s6a_rom)
      /\ getr R' 19 = zw left /\ getr R' 12 = zw PT /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 22 = zw ZP
      /\ (forall q, reg_in q [10; 11; 12; 13; 14; 19; 22; 26]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S ZP FN left PT H9 H22 H24 H26z HFA HS HSa HZ HZa Hlf DS DZS DZF AmS AmZ AmF HFN Zs C184 ShZ C192 C368 Sh8 C400 C376 Cbad C296 C401 WZ W8 W392 RNG FpF FpS FpSs FpZ FpZs.
    intros hv nl nd cp Hhv Hnl Hnd Hcp Hov H12 H20 C384 C88 C232 C216 Chv Cnl Cnd. pre. unfold cl_K.
    pose proof (shadow_of_range (S + 152) ltac:(lia)) as R136. rewrite shadow_of_div in R136. unfold SHB in R136.
    dhide. symexF_open s6a_segs itD_C 60%nat [false; false; false; true; true; true; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (ELit 0);
       RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (ELit 0); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat);
       RVal (EVar 50%nat); RVal (ELit 16209)]
      [(9, EVar 32%nat); (19, EVar 33%nat); (25, ELit 2147450880); (12, EVar 34%nat); (20, EVar 35%nat);
       (26, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 139); (35%nat, 2^60); (36%nat, 2^47); (37%nat, 2^48); (38%nat, 317);
       (39%nat, 2^60); (40%nat, 2^48); (41%nat, 287); (42%nat, 2^48); (43%nat, 31); (44%nat, 2^60); (45%nat, 2^48);
       (46%nat, 2^60); (47%nat, 2^63); (48%nat, 2^64); (49%nat, 2^48); (50%nat, 2^48)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; cp; (S + 148) / 2 ^ 3 + 2147450880; ZP; S + 156; hv;
                 (S + 152) / 2 ^ 3 + 2147450880; S + 148; nl; S + 152; nd; shadow_of (ZP + 48); ZP + 48;
                 shadow_of (S + 8); left; PT mod 2 ^ 64; AddrA.f_ib_in; S + 8] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1134))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try ptread; refold; try sh_rd; try sh_sep; try side).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-KBAD" G end.
    dshow. exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-KBAD" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | apply zw_mod]|].
    split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End Bad.
End FXG.
