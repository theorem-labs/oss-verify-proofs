(* ZIB_A, arm group TABLE (       ,           ): CODELENS' repeat check passing and the fill on the dsl ASan image
   (IbA_Cl6a maps the code): the check (+0x1128) with have + copy <= nlen + ndist goes to the fill's trip head +0x1174
   (a3 = have, a2 = copy, a1 = len; s9 = in_desc); a trip stores lens[a3] = len (its shadow byte), a3 + 1, a2 - 1; the
   last trip stores have = a3 (its shadow byte through s6) and falls into the loop's check +0x11c4. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Cl2a IbA_Cl6a IbA_Cl6c.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_Cl6d () := KReplay.lz_vm "#$1LI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!sB<3pow!s}@2!sD=8positive!sKI3!sKG!u<=3add!vV82eq00I45stdpp9bitvector;definitions2bv00!u]>N02C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!tPD1K!u574True01C!se@4BvWfC9!tqT2E1:SymEx2Expr2zw!v}=div!t/Y6MemRel4cellC<!shT4D17b3DUA3Tr23D6A6Segs6a8s6a_segs!vT29Datatypes3nat!z9/!sE71!t`c4J6BA7IbLib6a?shadow_of_range!tJ<4list01I4!w4&9micromega:ZM!s1';!wI%!tc$!~r4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!zp=!v>%!t[F7!si<6option02!t}I3!t:E3!x\<8B!v^&!sH6!{M-CZ!sT$Checker_soundK!#7o:1!yS=bool!#7l-!sF81!tZA=!tZ0!sR6!|C&4findC;!#3A`7ShadowA3SHB!srk9!#40'C!va76eq_ind!#7,f9!t@%Sym=!#5L+div!wG,5Lists7ListDef6Forall02I!#9<X!#:E$8sidecond00C!snac_denot!slY9!sl%Tac3mkEC!#9Y;app!#8RA2!tOc6NoVals!smc2F0!v%dF0'K!xKi5K!#@Zb4e!#6J$!sni1!uNj1!#4MA2K4ELinuxProcessSemantics5Riscv5Instr;branch_!sx$!sXU!vzk3!#3h78!#3h$_r!#HZ9x!#@X=!#:;&0!#H;^3rdn!#;EC1C!vT:?!s<26BvBase=bytes_le_to_Z!#6=p6sh0_rd!#@@E3!#Cj?!#M1<7add_0_r!#J?ded!#Iz_<cell_read_at!#?hH!uL=6modulo!#Kx<mul!sc=of_na!#RV<9mod_small!#>C5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!};9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!~[<3na!#L4B3!#?BB1!#>R_9scs!#>Sh=!t^%_o!y,$!#FK73and!#FL3!#UH-!#<}c7pins_ok!#GX<prod00I!#8]h!#HH=!t6$1!#4+dvv!v2c8vb_go!#Aee8f!soj7rg!so$!#G<_6region00K!slg!|Ta7flat_ok!#G;<snd!t0`6sok!t/@fs!}xd8!w]&!xNW4LibA5ExecF6acc_in!ska<rng_acc_litZ!#={<div_mod!#8_73no!#;2<=mod_pos_bound!sMAneg!sM25!#8[$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4P;:comparison!#ip=7!sL%e!sG<>pow!uW$nonneg!sN<:pow!sJ&K!#U}?!#`$/3!#@WC5Psatz06!sOK4!#Yl=3Pol!#Je-!#kY5!t_L2!u\N2!s{K5!sOK7!tLN!#a&F7!#]BD5!#<^75Fals!#<_[7!#3:$F7accs_ok!sla8run_accs!#hfg8IbA_Cl6a6clFH_C!#5lb4RVal!skc;entry_state!#7j;6length!vka<symexF!#b1$!#n9m7s6a_rom!#<\_9sym!u{%01!#>;`s!vo$!#COZ!t]5!#_@`3runC!#W:?7Prelude5bvmap!#?S`reg!}']!v_+_reg!#CPc6reg!#>&X!#D?0chang!#SoZ!sn-sr_pins!v9`5sr_i!#C4ainv_ok!z[V!#A9,7mstepsF!#[a`4mk!#DHZ!uC&4s_pc!sh`9mem!#Ps^!w_+_log!$+t=N00!#~q@;bv_unsigned!sPA5bv_eq!#qI9x01!#a>;tra!z>b6sr_get!#;Sp4cl_K!syq5cl_FH".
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

Section Fill.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FN : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H22 : getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H24 : getr R 25 = zw SHB.
  (* zlib 1.4 (                       ): have's cell through frame 384 (the 1.3.1 premise here was garbled) *)
  Hypothesis C384 : cell s6a_segs M (FA + 384) 8 (S + 156).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C440 : cell s6a_segs M (FA + 440) 8 (S + 168).
  Hypothesis WS : forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None.
  Hypothesis WL : forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    dhide; unfold SHB in H24;
    pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140; rewrite shadow_of_div in R140; unfold SHB in R140.

  (** the check passes (zlib 1.4): s6 = ZP again (`mv s6,s10` at +0x1148), to the fill's head (a3 = have) *)
  Lemma cl_k_ok : forall ZP hv nl nd cp, 0 <= ZP < 2 ^ 47 -> 0 <= hv <= 316 -> 257 <= nl <= 286 -> 1 <= nd <= 30 ->
    3 <= cp <= 138 -> hv + cp <= nl + nd ->
    getr R 12 = zw cp -> getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880) -> getr R 26 = zw ZP ->
    cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880) -> cell s6a_segs M (FA + 232) 8 (S + 148) ->
    cell s6a_segs M (FA + 224) 8 (S + 152) ->
    cell s6a_segs M (S + 156) 4 hv -> cell s6a_segs M (S + 148) 4 nl -> cell s6a_segs M (S + 152) 4 nd ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_K) M s6a_rom) (mkst R' (zw cl_FH) M s6a_rom)
      /\ getr R' 13 = zw hv /\ getr R' 22 = zw ZP
      /\ (forall q, reg_in q [10; 13; 14; 22]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S H9 H22 H24 C384 HFA HS HSa Zs RNG FpF FpS FpSs.
    ltac2:(KReplay.run1z (kr_t_IbA_Cl6d ()) [] "#,1+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10Q!s%-g000NS11g000iS12g001ES13f4O2S14g001cS15f4g002?S16g002\S17g003:S18g003_S19O1O1S1:Q!s@$4DS1;Q!s%,8Q!sG'<O1S1=!s2%>O1S1?O2S1@O2O2Q11Q14Q12f4Q17!s[$8Q!sm3!sp,AO1S1BO1S1CO1S1D!s<%E!s,%F!sw+2!sr$!sc+!s%+!se$GO1S1HO1S1IO1S1JO1S1K!sh%Lf4O2!t[0!tX/!s_$MO1!sR%N!s,%O!tC29O1!sk=!u<&PO1S1QO1S1RO1S1S!u-5!sO&T!sq78Q!tS%S1U!s,%V!sf%2g004iS1Wf8f5O2Q1Wf7f6O2O2g005FS1Xg005`S1Yg006CS1ZQ!us%[O1S1\g006aS1]p,1Rg007bS1^Q1ZQ!x+%_!wd1!tn&`O1S1aO1S1bg008ES1cg008aS1dQ1_Q1bO2dO3!tO$9DS1ef6O1O3Q1XQ1\Q!t9%Q1^Q!t+0!t=$f!t-%gQ1cQ!sr&g!sr&Q1eQ1Wg00:HS1hQ1Wp,1S!tl18Q!y:%i!wr%O1S1jO2S1kQ16Q1:Q1TO2S1lO2S1m!s`-!s%J;!s%F!xK$n!tM'!s$QS1oO2S1pO1S1q!vL@;Q!wH%r!s]%s!vL-s!vL,f<O1O3g00:eS1tg00;gS1up,1M!v[$2FA!uz1=O1S1v!tZ'wO2S1xg00=;S1yQ!s%7g00=ZS1z!sW%{O1S1|O1S1}O1S1~O1S20O1S21O1S22Q1WQ!w}78Q1C!ux+23O2S24Q!wj$25Q!v0$26O5Q1tQ!u2?!xk%PO1S27O1S28!sy,9O2S2:Q22Q1k!soE8Q27!sb,;O1S2<O2S2=Q22Q24!sg4!uB0D!s^'>O2S2?Q1}f?!sX1k!s:524!s:&g00>9S2@Q2?!#7R$?VS2Ag00@6S2BO1g00@bS2CQ!s3&ABS2DQ10f1O2S2Eg00A`S2FQ10!sE$B>S2Gg00BbS2H!s;'CMS2Ig00ClS2JQ2Jg00DLS2Kg00DlS2LQ!sQ&Q2IQ!sG$Q!sB$EPS2M!sB:F4S2N!u#%F_S2OQ10Q1!x6$Pg00GBS2Qg00GiS2R!sA$!wV$SO4g00HLS2TO7S2UQ!t,9Q!t$$Q2SQ!sk$HlS2V!s7$!t4%:O2S2WQ1ZQ1>O1O3O4Q!sv%XO7S2Yg00IOS2ZQ2JO1Q!uS9!tGBPg00J1S2[g00JXS2\!t]'!tO$!xV%]O3S2^!tJ+_!syB^Q2QQ!u=&!u2%8Q1nO1S2`O1O3S2a!sq&O7O8g00K;!st,KO2S2bg00K]f0f2g00LOS2cg00LiS2dg00MIS2eO2S2fQ1XQ!s9%if0f2O2Q2eO3dg00NU!wj%f!vQ$S2gi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$1Q15Q13f0O2S2hQ15f0Q1@O2S2iO2S2j!#;+&3Q1Wf1!vW&kO2S2lQ15Q2!#7H'7Q!u}$2S2mO2O2pB1000pB1123f0p,1Sp,2HSO2S2ni247__arith!tf$4!#<;&g00O4S2og00P@S2pQ2?O1S2qO2!t:$q!t:,18Q1RO1S2rO1S2sO2S2t!#<#%QRS2u!wk$q!uX'2Q2of0!sl$f0Q!sP%i251z!v#$5S2vf0!#5=%2?!#4r%w!#4r%xg00QnS2y!t[$O6!sw+Q2x!tf&x!sy$S2zO2Q2@Q1k!tL$A!~M$Q!~U&Q2EQ!~A&Q2G!y}9YQ!{YaQ2[Q!{O21jO2S2{O3S2|!{O+}!soB|!{O$!{4/Q2bQ2g!y|%!yp%!yg%!y_,!y@4!tH%~O2S30!vD$~Q!y05Q2n!xp1!vv$pQ1kO1S31!v~%31!wy&Q2@Q24!v{~!v{R23O2S32O3S3!#4p'34!soA33!v{g!tH%5O2S36!vA$5!v{N24O1S37!v{&7!v{+!|C$31Q2vf1Q1pQ2y!wN$!{Y/1p!s\%1p!{Y%38!s_,7!s_%26Q2y!t2$!|:06!|:&6!s_&9!}b$SJS3:g00SkS3;g00U3S3<!#<N%g00V9S3=!#F]%W=S3>!#:L$WZS3?Q10!#>D$!s1$Q2x!s/%fE!s7&1p!s7&I!sH'?!s7&H!s7'6!sQ'k!s@&G!s@'4!s7&FQ2A!x8$O3!s$9g00X:S3@!s0$YAS3Ag00ZDS3BO4S3CO3S3Dg00[HS3Eg00\PS3FQ!#Bt9!s%W22O1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TO1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`!zT$yQ1zO1g00]XS3aQ13O1O4S3bQ3?Q!xI$^`S3cg00_hS3dg00`HQ!sN&Q!sV-e!sV%Q3EQ!vG+!t5%fO1S3gO1S3h!t?-!sb/i!sb0!tp%j!#JL6aO1S3kO1S3l!#D`'3mQ22!tB-!t8$nO1S3oO1S3pO4S3q!t/-p!tS$}!sX&!sK%rO1S3sO4S3t!sP'!uF/jQ1w!t3,!sT%uO1S3vO4S3w!sP-v!uX:x!st029!st-!so$yO1S3zO4S3{!sP-z!ty1!sK$|O1S3}O4S3~!ty92<!t'-|O1S40O1S41O4S42!sP,41!t'0!sK%3O1S44O4S45!sP'cQ!xc$a:g00alS46Q44Q3}O2S47Q46Q3s!wz$fO1S48O2S49O4S4:!tj,2AQ3;O1O3S4;O3S4<O3S4=O3S4>O3S4?O3S4@O3S4AO3S4BO3S4CO3S4DO3S4EO3S4FO3S4GO3S4Hg00c4S4I!#3?%10g00cRS4JQ2CQ1YQ1ZQ1G!y/&4KQ4KQ11Q1Xg00clS4LQ4KO1S4Mg00dNS4N!#JC'ef1O1!x#'O4g00eNQ4Kf0O2S4O!#P$%0g00f0S4Pf0O1Q13O3O2i262bspB0126O!#8G$5S4Qg00fmS4R!t/&!#N?4;Q18Q2;!tw%S!{3+4TQ2?p,2Zsp-0!#;vY!#;k9Ug00hB!sB7f3O6S4UO7S4V!#<Z+!#<CES!#<&&4W!#;SBi274__p!#F?$7S4X!uV&11Q2hf1O2S4Y!#;n$!s3%Z!#;V-!s+$7S4[f0Q15!vk%@O2!#Er+3S4\!#;x$S4]!vR3g00hfS4^!uC&!v\'!uVCQ!#>j%4TO2S4_!ua&!u\;!#H[$!sS$f0!tY'`!x3s4UQ2XO7S4a!wnJ!#A,&4_O3S4b!w|$!#Lv,2r!}O%c!#@c&!x4B!x+%!x%+f1Q2iO2S4d!x%$Wf1!uw$Q2t!#@^0!x-%!x'$Q13p,1S!x'2e!vP'f!vMC!#D0VS!um$!#P='4g!#P=F4b!#Co'!#CmD11Q12f0Q1Wf!#QY%4hO2S4iQ15Q4h!s>%!y_%j!#Cs%!#Mt'O!st%4O:Q1WQ2x!#Tx$4kg00iDS4lQ2xO1S4mO6Q4JQ!#5',Q4MQ!#4q-!#`9$ieS4nQ!#B[$Q3>Q10Q!#BQ<FQ!#BQ1JQ!#BQ1!#Bb'!#BQ3!#Bk'!#BQ&G!#BQBQ3@O3Q3AQ3BO4S4oQ3`O2!ue$!#6z-Q!#6n+Q!#6i%4nQ4o!#<='2O3S4p!#6k%6O2eQ!#EP'Q3CQ3bO4eQ3:Q3;Q3DQ3eQ4GQ2cQ!#Xr%!t$'n!sR$!sy'S4qQ4qO3!sr3eO4eS4r!su-iQ4FQ!#9w$1pQ4QQ!#8304TQ1kp,2ZsQ4]Q4`Q!{9~!#P#+4s!#P#F!{9]1jO2S4tO2S4u!{9$tQ!{/C1p!{/&vQ4lQ1pO1S4w!{&G!x\'h!y2<!xk?i!xk1qQ4Eg00jiS4x!#bc23mO2S4yQ22Q2?Q2?p,4C384!xK&2!{T%!yC$2?f0O!#5S$5!x<C!#3`@g00l3S4z!#4=+!wPF!zo%hQ4hO3!w77g00lZS4{!u&$6Q1:g00m:S4|Q17!#pY$4}g00mWS4~!#K>$50O2S51O2S5!#Yq$n7S53Q2?Q5!s4$ZS54!#Qo+2?O2S55Q15!sH%O2S56!#QQ$!s<+!#Z~$4|Q4}Q4}O2S57O2S58O2S5!#P@$oES5:Q55Q56!s+$9g00onS5;!s4$5Q2cp-0Q55O2O3g010TS5<!uu$!#9,$0f0i281x!v6$8!s9%Q10g0119Q15f1f0O2O1i291y!sJ$9!sP%S5=!xM%!~b&2?O2Q52Q58g011WS5>!t3'!s%/6!t?$!t:'!s196!sS&!s~$g012=S5?!td+2`S5@Q16!tg&4O2i2:1m!sc$:i2;1n!s1$;S5AQ1:Q1:!#4R&:O2S5BQ51Q57Q!tl84|!tlE!sJ$!tl+Q!tg'Q5@Q4|!tb,!t]%!tX'C!x+%!sZ&!x5%DQ50Q4}g013DS5Eg013iS5F!t\-~Q4~!tT:5F!sr'~f0O1!t>&8S5GQ22Q4}Q5DO<OBOBS5HO<O!vp$!#[hw!#gHQ[O3S5I!#[0U!#e241JO!|v$J!#['<4O3O6O8!#5qLjO2S5KQ3mO2O1Q22!#;{>pO2S5LO3!#61<q!#610tQ4D!#5Z/!teA!#MO$}!tQ&S5M!tT0fJ!tH/!s-$5Q!#71+!#qg$HfHf8!tA%fH!yl$XQ10fI!#6siSQ4z!#Kr+!x8AS5N!tO,0!tO%1!s>$Of0fI!#6p&Q4{fH!#5J0~Q1}O1S5PO2S5QO2S5RO2Q53fHQ5RQ!#6M,fHO2S5SQ15!sA$O2S5T!#6K%!s;&!s~/17!$&%$5UO2S5VO2S5WO2S5XO2Q5:Q5SQ5T!s+$XQ5;!s/$S!#6H&SO2O3Q!#6C2!}['5Q5=fHfH!}W%fHO2!tv$WQ!#5g^!#4z'5BQ5QQ5V!#4o_!#4>'5DQ5PQ5UQ5EQ!#4%KGQ1}Q5U!#5W&UO2!#3q&Y!#3q]!#NV9W!#C6G!#lG$FO2!#C>&5ZO7!#4jB!t&G!#u41I!#w@,O7S5[!#4oF!z^+0O2S5\!#D+%FO2S5]!z^%4ZQ15f1!#52,IO1O2O2O2S5^!#s>0fIfDO2!#5711W!~P$3O2S5_Q4l!#s+$5`!#DEG5L!#D='}!#5G>sO2!#5D>t!#J<3CQ!#IW/wQ4B!#4Q,1xQ22Q26Q26f;!#5n&!#>9$!#DJ$6!#4Ui!#r]1oO2S5aO3S5bQ4zQ5b!#D^Q!#I-$!sl$cQ5c!#Dh+Q25!#4u,Q26Q52O2Q53!s1%!#4Y-Q26O2S5d!#ln%!#D$$e!#4[%!s<+8O2S5f!#4>%dQ5e!s+$fQ5;!s/$d!#4>&d!#4>C!w,%!#C/&6!#C/&Q!#>[_!#MuU5aQ2[!w9,S5!#V0A5bQ2QQ!#Y<'S5hO7S5i!#tfe!tR-j!tRG!#@CQ!xW&oQ5cO2S5k!wM$c!#rG$5lO2S5m!x{,!#xk$!yh$nO2S5o!sT$nQ!#@i4!y{$f1!~^4!~CFKQ1w!#@dEvO2S5p!~F?w!~F1xQ4A!}t,!#Te624!#Te~!#Te,!#yi+5q!sVA!#yi$!#\x]3O2S5rO2S5s!ws$r!#TeC26!#7F%tQ4lQ26O1S5u!#7FHp!#T]Ux!wl1{Q4@!#DM-!$8R%Q1kf:!#Yk&kQ!#5:+k!#6zi|Q4z!#YE+!#TAKtQ4t!#TA8Q4{Q1k!#6X'!s1$!#6X/1kO2S5vQ15!sN'S5w!#6X%!s<+8O2S5x!#6X%vQ5w!s+$xQ5;!s/$v!#6X&v!#6XD!vc$!#Pq&k!#6Xh!#N5D!$--G!#N#W!$,q'!#Moh5KQ29!#3~EzO2S5y!#3~>{!{81~Q4?!zx0!tZ/!#MC2I!#MC?!$?p$GfGf7!#MC%G!zJ+fH!{p-5NQ5Of0fH!#Ku-GQ!#KW&G!#KW2GO2S5zQ15!sK&S5{!zH&!s;'WO2S5|!zG&zQ5{!s+$|!zG$zQ5z!zG'z!#K9DGf!#ed%fG!#K9+Y!#=v~!#=v4!#BA%LO2!#tu05}!#I=MO!#I=,~!#I=,!#H<OLf0O2S60!#7[%OO2S61O2Q!#Gu3HfC!#Gu61k!#7U$62Q4l!$6;$63!#7UHy!#GuH}!#Gu@~!#Gu3>!#Gu/42Q4=!#7y-!$Hd%Q24f9!#=#&4!{-+Q24!#7yh33Q4z!#<Y+!#7yJ5rQ5r!#7y<24!#GS+4!#GS34O2S64Q15!sN'S65!|W%!s<,8O2S66!|X%64Q65!s+$6Q5;!s/$4!|X&64!#GSE4!s%$!#GS$4!#7y~!#7y,!$;+H!#7yX!$:o&!#7yl<!#7yD41O2S67!{J>42!{J045Q4<!zx0!#7y>H!#^>@4Q1}fFfFf6!#7y%F!zJ+fG!#7y5G!#7y-F!#7y'F!#7y2FO2S68Q15!sK&S69!zH&!s;'WO2S6:!zG&8Q69!s+$:!zG$8Q68!zG'8!#7yDFf!#fe%fF!#7y~!#7yF!$`d$O2S6;!#8%06<!#8%MS!#8%+6=!#8%Z!$b?%0O2S6>!#8-%SO2S6?!#8-6GfB!#8-624!#8-%@Q4l!$CF$6A!#8-G67!#8-G44!#8-?45!{b1:Q4;!xx'0!xL6g014HS6BQ10Q!s+%!$X>$4O2S6Cf2Q!$0U%O4f1!sA&!uU$DO4!y+D!#Y4H!$WX$8!xv+EO3S6F!$I:,!sG%AO2S6G!s4';!sU+H!#^w'!$00H!t%/6HQ6G!#__+!$5$C<4__x!s4%<i2=4__x!~N%=i2>4__x4!s4$!#dp12Q1Wf0f1O!s/$3f2O!$gy$Q1Wf1f2!s='4!#6B2!s+$<!s+$=!s+$>f0fHfGfFfIf@O5!#3^%12!$%R%49O!s1+7O2!y15:!#>92!$=@%Q4rg014fS6I!sB%O2O6!s$?g015GS6J!#?>-!$><$bQ4!wW$S6KeQ6Kg016N!s?$!tW+4oO3Q!$@V1!$>|'!$?l'!$@G+!$@z'!$A4'!$Ag'!$BB'w!sS4!$C\'!$D7'i!sJ4b!uv'!$-}:!s$%S6Lf0O4Q!ue,4oQ6LO4S6MeQ6Mg017\S6N!}c$!$gr5BO1S6OQ1cO!|G$PQ1ep,2FA!$kt$1!s];CO1S6Q!s]+RQ1eQ2xO1O3S6S!s^>;Q1aO1O1S6T!sc+UQ1eQ1o!sc%V!sc;b!sV+WQ1efG!sU%X!sU;g!sU+YQ1qO3S6Z!sQ;s!sQ+[Q1efK!t$%\g0187S6]O2S6^O2S6_O2S6`O2S6aO2p,2H9Q6NQ6SQ6ap,3H22!s5$VQ6`!s5$4!s5$XQ6_f@!s1$ZQ6^f?!s1$\Q6]f>Q1cO4!s$,!tn,!wM$Q!$66L!$P}&!$66'KQ!$661!$6G'!$663!$6P'!$66&HQ!$66O6bQ3jO2!yF1!y#%4nQ6bQ3`!sD4U!sD-a!xi$S6c!sL4W!sL,48!sD4Y!sj-h!sD4[!sD-FQ3nO1S6d!sL&6]!#m{$!#n%%6eeQ6eeg018SQ6b!w7%?g019[S6f!$&\$:;S6gO2S6hg01;CS6iQ10Q6gQ6OQ3jO!vY$6hQ!s=,QQ3`!s=6TQ6c!s=51!uW$!s=5gQ3h!s=6sQ6dO4Q2AQ6h!wl1S6jO3S6keQ6kQ6N!#CF'!~0%2S6lQ15!$oY%!#q'';Q28O1S6mO1S6nO2S6oO2S6p!#Cg$!si'Q2xO2S6qQ2zO2S6r!sB&!#yZ'!~:%!$z5$6sO2S6tO2S6u!sj01pO2S6vQ38O2S6w!sB/fLO2S6xQ15fL!$g^$6yO2S6z!t7'!$28017Q3lO1S6{O2S6|O2S6}O2S6~!sz0KO2S70Q15fK!tp'!$~o$71O2S72O2S73!t/'dQ39O2S74!s7'!#^v&!t,$75O2S76!t,0JO2S77Q15fJ!t,'!$~Y$78O2S7!st$:!sX&!#Nq'!st%;O2S7<!st0IO2S7=Q15fI!st$nO1S7>O2S7?O2S7@!zv$S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7GO2S7HO2S7!su$JO!#4C$lQ6pQ4XQ4[f0Q6p!xq$p,3HFAO3!#=?$!$J9v!#GGB!#y]06m!#y],S7K!#Ai,7K!$J$T15f0Q!{1$7LO2!#y`$6oO!$J#?!|4$!v;6O!#7r$rQ7J!s/$qQ2z!vOs5gQ4U!#J;-j!ujIS7M!$Qr+5kf1O2Q5o!$Qe57Nf0Q2zQ2wf8!xd~5h!u;/h!u;KO!x&/5l!wx$Q5n!$Nz9S7Pf!#F:$!$pL%!uK/!wt&uQ7IQ6NQ5SQ6t!u_s!#PKFT!#aF1!xN1!$WJD!{:2!ue$Tf0O2!xR$!$W96!v2$fIQ1VO2fIfD!~;~!~;D!#R\'V!#R\'!#LsJ!~z&!se$6s!se,!~bU2f!tO&!~_'s!~_;!vz$I!vU1!y_&wQ7H!s/$vQ38Q7MQ!|X$38Q1mf5!sR'Q7OQ!zS-!$oF$!sF-!sr&zQ7G!s/$xQ6y!w]tW!yyYS7Q!#3I,\!yu<S7Rf0Q15fMQ1@O2fMfH!yxd!$\%-X!xPP4d!$2]%@!xB>3fM!tw1!wN&~Q7F!~{$5Q6}!u3]!$b~,_!u3QYQ2l!u+5Q!$an&!vnh!|r@!%,[33lO1O3S7S!|}W!wS$Q2!#Ac$!uN7e!wE/73Q7E!s/$0Q72Q7QQ!yp%2fLQ1FO2fLfG!#:A~Z!#48V71!#48]!$:R$5f1!sm$!zm86x!um/!vG&4Q7D!zf$dQ39!#4&+9Q25f4!#4&926O2!sF0!sr&6Q7C!sr$vQ75!{Zh}!{ZS30!{Z~!{ZE|Q2QQ!{G`~!{GJ:Q7B!s/$7Q79!{%s5}!#?1b60!#?&AKQ1OO2fKfF!}>~!#{-/!}>M8!}>^61!}>+8!#9,=LfK!ut1!xE&<Q7AQ6NQ64Q7;!|Qg34!|QT6!|Q~!|QD!#w6$!|Q_35!|QJ@Q6]!s/$=Q7?!z<s6<!|Qd>!|QBJQ1SO2fJfE!|Q~!#sV/!|QM>!|Q_?!|Q+>!|Q>!#t^%J!uy1O4!#c{1!#d/3!#X]%g01;cS7T!#d1J!$r]&!#d1'LQ!#d11!#dB'!#d13!#dK'!#d1&IQ!#d1O7UQ3^O2S7V!#Qm$7VQ6oO2!#_#17TQ7UQ3_O2S7W!sO&W!%;:&!sO6fO2S7X!sO&X!#Lw$!sO8gO2S7Y!sO&Y!sx>nO2S7Z!sO&ZQ!%_,,!sO2oO2S7[!sO&[!}f$!sO9rO2S7\!sO&\!#AY$!sO8uO2S7!#A:$Q7]!tr>yO2S7^!sO&^!tI>|O2S7_!sO&_!#8d$!sO740O2S7`!sO&`!sx=43O2S7a!sO&a!|3%2!#gT1!s$/S7beQ7beg01<g!tb$?Q6f!$[X$O2S7cQ6i!$[f%3^Q6o!#fI$!s=0_Q2t!s=6fQ6sO4S7d!s@4g!sW9nQ1@!s=6oQ6|!s=6rQ71O4S7e!s@4u!t,9y!sn9|Q78O4S7f!s@340!sW843Q7>O4S7gQ2AQ7cO1S7h!|q;S7iO2S7jeQ7jQ1cQ6]eQ6]eg01>0!~sK!#oB&!~s+MQ!~s2!#3+'!~s4!#35'!~s'J!~sPQ7hO2S7keQ7kQ6Ng01?9S7l!#z2'!u7IJ!u73N!u73M!u7<L!u73K!#5+QmQ6ig01@AS7nQ2dg01AGS7oQ!%BG%!$/B%3S7pQ3dO4S7qO4S7rQ11Q!u_,!sl$Q!sg$Q7oQ!%Aj%!sb,s!sb&tO4S7u!sbAjQ1w!sb$!%9m,3kO!%d,+7vO3S7w!sy&xO4S7y!syApQ13Q5UO3S7z!s]&{O4S7|!s]Av!u<2}!sb&~O4S80!sbAz!tA+81!s]%82O4S83!s]@!%@n$!s]%4!s]&5O4S86!#m-$87O2S88O2S89O2S8:O2S8;O2Q!%?C,Q11Q5\Q12!%1P&!$4M&!$;%'!$@uF!#@18!$\MD!$[xB!$-s$5bQ6;O3Q2[!$=LNS8<!sc$m!uY$o!uY&5n!uY6!#@=+S8=f0Q2wf:!$5A&Q4kQ4m!%P='13!$u;%7mQ3`O2S8>!$4s$!$/F%Q8>!t/4eg01BMS8?Q7mQ7pO2eQ2dp-0g01CRS8@!x@'qO3g01CoS8A!x`,g01E3S8B!sK-S8CO4Q!su%8CO2n010!s#$20101eQ7reQ6NQ7uQ8;!%1~+!xZ21p!xZ;8<Q!u|$1mf7!u|,vQ4w!u|9hO2S8D!u|2D!u|5!u$&7s!uw+Q!ur,tO3Q!um/Q!uh,tO3S8E!uh,E!uh6u!uh%yQ8:!zjY!#lB:UQ!#s|/!#liW!%^:7wO2O3S8F!$7q'!$92H!#Hz$!$YD$!{vQ!xo&2hQ!#uS$!x7,f1!t]%!$7I'!t/$!$dc7!#u_-!y1'!y%6jO2S8G!s|0Q8G!s}/!x|+w!x|7x!x|=xO3S8H!x|,H!x|6y!x|%|Q89!%5A0!#5B-?Q5U!#5=g!%'be!xM%^!xM&5UO2S8IO3S8J!xSV!%'m+!u_%k!u_1!x=,!$Ky'Q5_Q5`!~<9pO2S8K!~<2K!sy/!x9+z!x97{!x9={O3S8L!x9,L!x96|!x9$80Q88!$u00!x9/6!#4yB25f6!zn+5tQ5u!uc9vO2S8M!uc2M!#4y<}!uh7~!uh=~O3S8N!uh,N!uh580!uh%3Q87!$gv0!#7c-k!z{~!z{3}!z{H|Q!zp%O!zp\3!$Dh%Q2~!zpE62Q63!x39zO2S8P!x32P!zp781!x-682!x-<82O3S8Q!x-,Q!x-63!x-%6Q6]!$\'0!zp/4!x-~!x-2!$X]B!x-%33!x-&R!x-]6!uT&35!x-F@Q6A!x-841O2S8S!x-2S!x-84!x-75!x-=5O3S8T!x-,T!x-66e!#\}3g01EP!sw-!#U'$!sz$O2S8UQ7qQ3?Q8UQ7t!s/'x!s/'{!s/'~!s/&82!s/'5Q2AQ8U!#N<2S8VO4S8WeQ8WQ3:Q6f!s%$gQ10O2S8XQ5FO2S8YQ8YQ6fQ!s7$p-0f0!sM+p-0f1g01FYS8Zp,3RNGQ6iQ1\Q5F!%<V+!#Q#IPQ!#Q#1TQ!#Q#1SQ!#Q#:RQ!#Q#1Q!#Q#Of1O2!%Fs$f!%E6%?1si2@1kn200112900012112?12@i2A1a!s?&A!s?'912;!zh$AS8[Q6i!vM%Q6i!vH%!#Qp$O4!$x`+S8\!wf$Y!sS7h!sS4]!sS=jQ3mO4Q22O4S8^!sN=p!s{&}O4S8_!sv?1w!sv+`!sN=v!ts4a!s{?29!s{+b!sN=z!ts/c!sv@<!sv+d!sN<41!sv/e!sN&!wA+!vM+8_!|2$YO1S8fO3S8gO3S8hO3S8iO3S8jO3S8kO3S8lO3S8mO3S8nO3S8oO3S8pO3S8qO3S8r!#RS/!{{7!%ih$!vR'!#7<&S8sg01G^S8t!sY&1WQ1h!%ew$lO2S8u!%,G$8vQ17Q4SO1S8w!t5$!%p1%4~!s|+1S8xp,4FpSs!$j3%8xO2S8y!#8G3!%fIO!$b#$6;!#Ji'!#7V8Q1!#kI'!#@`+f!sI%4S8zg01HiS8{!uR-|g01IJS8}!$_~%1lQ13O3S8~O1S9!$g+%!sV%WQ4|Q1lQ8uO2Q4!sk-91O2O3!#8T$S92g01IcS93!sG-4Q!%h$$!s4%5!#8b+9!&&C%91!sB$!#9B&S96g01JJS97!sl-!%S7$!to$2S99!sl$!s7$!sl%2!sl$3!sl/:g01K1S9;!sl-<Q8~!uc&8u!uc$!sT'=g01KWS9>!sT-?!sT,91p,1S!sU,@!sf$0!tD$0Q8!%W`$!s[$AQ9!%Yl+!vW,2w!vW$!sN,B!vV/CQ93!sA,DQ!vE0B!vE&B!vE2EQ97!s[,FQ!v40B!v4&B!v42GQ9;!s[,H!uX,2w!v-0IQ9>!sN,J!v$-BQ2?!sN,K!s_$!s=$!v#%1k!sZ&L!v#,1k!v#,1m!v#%!sN+M!v#/NQ93!sA,O!v#1M!v#&M!v#2PQ97!s[,Q!v#1M!v#&M!v#2RQ9;!s[,S!uW,1m!v#0TQ9>!sN,U!v#-MQ1k!sN,V!s_$!s=%!y$%!&E%%9W!y$-4!y$-5!y$&!sN'X!v#/Y!y$$!sA'Z!v#1!#s&%9X!v#2[!y$$!s['\!v#1X!v#&X!v#2]!y$$!s['^!y$-5!v#0_!y$$!sN'`!v#-XQ24!sN,a!s_$!s=$!v#$p!%y1&HO1S9bO2S9cQ!#3z'9b!#3z$9dO1!#3w39b!#73&!s^%e!#4'+!s7%f!vQ/gQ!#3~%!sB%h!#3~%!s4%i!v]-f!v]&f!sB$!v$,jQ!#3y%!sY%k!sK$!tn$!#YG$!s4$!sd%2Q9f!vf2lQ!#3q%!sd%mQ9d!uZ'e!vg0nQ!#3l%!sO%o!sO-f!#3l0p!sa$0!t:$0f5Q2cg01L=S9qg01LcS9r!uW'O2Q9ieO1S9s!#KQ&5f0!sA&S9tf=Q2cQ9qQ!sY%!yM%Q95eS9uO1S9v!v=+f8!v<$f8!sK&S9wfEQ!sL%x!sL,@!sL%@!sL+yfM!sL&zQ!$[,-!sE&{fU!sE&|!sk,P!sk%P!sL+}g01MDS9~!&S@':!$Sq%!%b5$:!#Jn'T!u5$!vG%!vM&:2!sC'!sQ$3Q6]g01MlS:4!su%f1O3pB0000i2B2HapB012BS:5Q!sS$!sd'l!#LD/BS:6Q!t_%2sO2S:7Q!tT+2s!y`%13!$Q+0!t\$8!s|&!tL%2s!tL,!tF'9!tF0!$Qn1BS::!tF&6{O2S:;!tF,6{!tF+!$0$/!tF$<!tF06{!tF5=!tF0!$0j1BS:>!tF'nO2S:?!tF-n!tF,o!tF3@!tF1n!tF5A!tF1o!tF3B!tF&1?O2S:C!tF,1?!tF+!$I2/!tF$D!tF01?!tF5E!xN1@!tF3FQ10!s%63?Q2Bg01NPS:Gg01O<S:H!$f\$OeS:I!s1%PN!s-&o!$wi&:Jg01QMS:KQ10Q22O2S:LO3S:MQ!sf$Q!s?&0O2S:N!s:01~O2S:OQ!t'$Q:J!s='!#E8%2S:PO3S:Q!#Mc$g01R6S:RQ!te'RbS:S!s1%S!s_$4}O2S:T!sm'zO2S:UO3S:V!tE03GO2S:W!s:'O!s/'!tT2|O2S:XO3!u%1!z[$YQ!tG$Q:TQ:PO3O3S:Z!#OZ&g01T4S:[!~A$:\!vv%Q:G!sm'!v5+X!s/'YQ!uY'S:]!sP-!tp+L!tp4NO3S:^Q:Y!#Pv%!v4'Q:P!s/'U!sD&Q!tY%O2!#Hf&!t7%_!#Hm'!$~|-6Df2Q!%#547O2f7!%#2,7!s>&5O2O4O4f!sk+Cf7!s1&!sS&!sQ+6!sQ%O4S:`!#[NC!s=8g01T`S:a!#nsUOQ1!#8l$S:bQ4zQ2P!#[Y&6!$8kH6G!s]$\!z+%UDS:c!w'$b!%$`&i!#o'$!s3%<O2S:d!%$$,S:e!t6,!#qjP!#qCE!tC%QO2S:f!#q8G:f!%ba3!&hG&O3S:g!#^n'S:h!u-D!s=9!wmW:g!wb2S:i!$=RI!%+>$GQ2]O3!wp+Q!wk&gQ6EO3Q:fO3S:j!w[+!wX~!wX$27O2S:k!wXIkQ2QQ!w@-!w=[i!{6T!vD,2SO3Q:k!%/x/!tTB!uJ@d!x=0!#ym_5b!%1m,EQ5aO3S:lO!#yeL:l!$&U'!$&f'!~u%8wO2!%kD,O8O8O8S:m!s/%!$D'E<!s+$=!s+$>i2C4__x5!s4$Ci2D4__x6!s4$Di2E4__x7!s4$EQ!#<t79dg01UgS:n!#=K$!#GQ$f3!#JA'f7O2f4!#J#,:o!#E8+!&Tj$f6!#E8&:pQ8~Q!sr'S:q!#O[&Wf5Q2>O2!#N^'f4O2f8O2S:r!t$'!s},!&W$$f7!#Go&!sn'f7!sf,5O2f9!te,!sG&8Q13!%#^%2Q1Wf6!#\N$:sQ1Wf7!s3&tO!#j8&:t!#tM,1WQ:s!we%2!#A<0!uE'u!s;5!$H7,!%6:/!s+$C!s+$D!s+$Ef0fAfUf\f@p,1SfVf]fFf<f[f;fbp,3HSaO=S:v!#\@$i2F8__sat44!xo%Fi2G!s8'!#w2$Gi2H!s8'!$IC$Hi2I!s8'4!s8$Ii2J!s8'!%7g$Ji2K!s8'6!s8$Ki2L!s8'7!s8$Li2M!s8'8!s8$Mi2N!s8'9!s8$Ni2O!s8&5!zg%Oi2P2H!s2%Pi2Q2H!t@%Qi2R3H1!u=%Ri2S3H1!t6%Si2T3H2!sM%Ti2U2r!u?%Ui2V2q!s2%Vi2W3H2!tD%Wi2X3H2!tc%Xi2Y3H2!sr%Y!sk'Z3H2!s`%Zi2[2r!vK%[i2\2q!s2%\i2]3H!|g&]i2^3H1!t,%^i2_3H1!t,%_!tr'`3H1!vI%`i2a2r!s_%ai2b2q!s2%bi2c3H1!u?%ci2d3H1!wG%di2e3H1!t_%!$SU$Ri2f3H1!vG%fi2g2r!s2%gi2h2q!s2%hi2i2H!tW%ii2j2H!u]%ji2k2H!t\%k!s+$Qi2l2H!t<%li2m1r!s1$mi2n1q!s1$ni2o2H!tQ%oi2p2H!u~%pi2q2H!u8%!sP%Pi2r1H!s1$rO:!$6{'!#old!$CB&!#ol'OQ!#ol1!$A~'!#ol3!$B/'!#ol&L!$AmP:w!&D68O2S:xeQ!s&&S:yQ3:Q8YQ8[Q8]Q8q!$7c+8sQ!#i7'8vQ8wQ1p!#hp'!#hc+8yQ8zQ8|Q92Q94Q96Q98Q9:Q9<Q9=Q9?Q!#c]19LQ9NQ9OQ9PQ9QQ9RQ9SQ9TQ9UQ!#^,19AQ9CQ9DQ9EQ9FQ9GQ9HQ9IQ9JQ!#aX19WQ9YQ9ZQ9[Q9\Q9]Q9^Q9_Q9`Q!#\$19cQ9gQ9hQ9jQ9kQ9lQ9mQ9nQ9oQ!#Xg0Q9sQ9tQ9vQ9wQ9xQ9yQ9zQ9{Q9|Q9}Q:0Q:2Q:5Q:6Q:7Q:8Q:9Q::Q:;Q:<Q:=Q:>Q:?Q:@Q:AQ:BQ:CQ:DQ:EQ!#O~:!#JH,!#I0D!#FfD!#E$\!#D:S{!#D:$!#Cy6!#=uZ!#=m$!#=e$!#=]>:oQ:pQ!#<^01jO2Q!#<M,!#:]`Q!#:9&!s+$F!s+$G!s+$!#37$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!#3l$!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!sJ-Z!s+$[!s+$!$e?$]!s+$^!s+$_!sz-`!s+$a!s+$b!s+$c!s+$d!s+$!#77%!s+$!&{p$!wa%!&ys$i!s+$j!s+$!#6j%!s+$l!s+$m!s+$!$&p$o!s+$!&|H$!#6H%!s+$rO:!$CB'!#6C=:w!&KT8O2S:zeQ!s&'!#4M+^Q8p!#4A'!%>=%!$ND,6m!$N?':{Q!&KH$50p,3Fp!&Af&50O2S:|!#v9f!#FT$!#XY$}!#vDM4}!#v?,:~!|Y$!$18=!#M3VS!$D&53mO2O3S;0!#ICM;0Q:}!#IC-!st+:{!st%1!#M_,!$D6E!%|q+3mO2S;!$0z+;2!v7$!sC%:{O2S;!#i}&!$D2+!%}%,!ymBjO2S;4!&CP-O2S;5eQ!s&&S;6!yn-_Q8o!$C:/!#~%<}!#}|,;7!zK-!&%c%?Q1}Q5P!z3$S!z3'PO2S;8!z3g8I!z$N5U!z$-;9!z$Y!&`dB!$D\$!&&jR4i!xf&4h!$6b$!&&^?!$DX&!xcBp!#3R,!wn$S;:eQ!s&&S;;!x`-`Q8n!#3P1:{!&:2%!#39':|Q!}V~!$NDO8F!}@+!}&]1wO2S;<!}&,<!}&%!|xY;4!&3Y-O2S;=eQ!s&'!w0,aQ8m!$Gk+!#E%426!#E%f!#D,L!#E%L!#E}L!#E%~!#E%^!#j1%!#j:-]!#i9,V!#iw<^Q!#k/+!#iO%!#iM-!#F$~!#F$}32!#F$~!#F$T23!#F$~!#F$~!#F$~!#F$~!#F$6!$TI&!#9TAv!#F$8;>eQ!s&'!#5L+bQ8l!#9V4!&<f$!#9V~!#9V,!#C8129!#C8$?!#D-N?!#9le29O2S;@!#9l+@!#9la!&9G,O2S;AeQ!s&'!wF,cQ8k!$Wo+!#C/51k!#C//;8Q!#AW[!&s&A!$WC$!#AWSu!#AW&t!#AWE!$W?&!{%Bz!#AW4BeQ!s&'!v\,dQ8j!z|6=!z|~!z|C<!z|%C!z|OC!z|g<O2S;D!z|,D!z|c<!z|0EeQ!s&'!wF,eQ8i!$Ze+!#K,64!z|k!&MAB!$Z9$!z|S5s!vM&5r!z|G!$Z5%!z|A41!z|5FeQ!s&'!v\,\Q8hQ!#c]/^Q8gQ!#OX2fQ;;Q6I!s8%!%|y>g01VDS;G!tk&:wQ!$PF'8rO3S;HO3S;IeQ;IQ2cQ2C!$PH$;JQ;HO2Q1XQ;Jg01WJS;KQ1ug01XQS;LQ3yQ2eQ3?Q2dQ3d!s/H2AQ2d!#g#-S;MQ3?Q4LQ6gO1g01YfS;N!'&^'1S;O!sF-Q!s42NQ3pO1!s93s!s95v!s92!sm4z!sZ5}!s9441!s954O1Q2A!s9'!#iR8S;Pg01ZkS;QQ!%&T1!s%&!'ha4!sG/f!#[[%;R!%'%+!s$5S;SQ6jQ7ig01\7S;TQ!#lI?!%-T&!#lI'!$]H&!#lI'!#lZ'!#lI3!#lc'!#lI&M!#lIBO2Q8VO5O7Q!z+%UdQ;Ug01\Wp,2fxQ1uQ!yh%;MQ;P!u>%Q8V!%xR%!u:;M!u:3Q!u:3P!u:<O!u:3N!u:CS;VQ3@!#n^$Q;SQ1eQ;SO1S;Wp,1Mg01]bS;Xg01_5!{#$7!x418!s%:;Q!xFC!}D$ZQ3?Q6gQ3F!#P{$!s4,!$Xv&!s9-{!s40|!s40}!s40~!s4/20!s40!sz022!s4,j!s/'p!sF,3I!sF+48!s='s!s8'4!sO-M!s}/3N!s40O!s40P!s4,`!s/'h!sF-S!sF+6d!s=-U!sk0V!sK,c!sT7Y!sT0Z!s40[!s40\!s40]!~X%!~U$3!s$aS;[Q2Ag01`>S;\!#Ho$43!t<%!%@L11!'uAR!s%~!s%7K!{1?!s$WS;]O1S;^!sD;_O1!%CV7!vG%;_O1S;`O1S;a!sM+!%CU7!sF-!%CU/7Q;]!t18o!sB$^O1S;b!t%,!%CQ6!t%8yQ!s]/!%C@6!sF/g!sF31z!xy3;`!v5/c!tA5!#]=&!sB8{!s=9|!s=9}!s=9~!s=820!s=9!tX922!s=83G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=%!%Kh<!s$c!t@$nQ7p!s/'s!s/'w!s/'z!s/'}!s/&81!s/'4Q2AQ7n!#8T2Q2A!${6%7n!#MH$!sL%Q3?Q6fQ8YQ6gO2S;dQ6i!s4%Q8eQ44!uw%!s=0dQ41!s=6cQ3}!s=6bQ3z!s=6a!'am+!sB4`Q3v!s=6_Q3s!s=6^Q3p!s=6]!t/>\!sB-2AQ;d!#;z99S;eQ6L!#Kp%2cQ6fg01aDS;fQ2C!&Gl$2S;gQ6iQ!s9,Q!s[$O4S;h!#Kv%gg01bM!#E++2e!#E/%;QQ!#GM&Q!#GH$;V!#Er%S;iQ!&Hx&8Q;hO3dQ2fQ2cQ1\Q;WO2f6f5f4f3f2Q4IQ;JQ;H!s+$!#Mo&!$5jI!#Gc&!#F3'!$~,'!#F3&!#FD'!#F33!#FM'4!s7&OQ!$5jO;jf0O3i2s1lpB012sf1Q;K!vF7iO7f0O6ONQ4Jg01cNQ1_Q1\O2S;kQ;kQ11g01d:S;lQ;jg01e?Q;eO1S;mf0!$Bg%YQ1_O1S;nQ!+$M%1fCS;of0g01gJg01hRQ6jg01iZO2Q;mO2O2Q3dO3S;pQ1!&IV%f!&03$!&I_$f!xl$qO3S;r!#h+,mS;s!t_%j]S;!+0\';jQ;eO4g01kaS;u!s=$3RNGg01liS;vp,2fx!wy$!#I8$Q;XO5S;wQ!sA&f0!&ER%!uW$mj!uW&xO2O1g01nlS;yQ;j!#Is$203!sF&zO3!sp$O4!$E#$i2t1R!w4$tO2Q4JQ!v_'Q;l!yJKO!yJ3S!yJ3R!yJ<Q!yJ3P!yJR{Q!xC,!w/$Q!w&-{!w&$Q!v}-Q!v`7{Q!vV%Q;yQ;{!sa%!vG3!vB%!v@1!s}>!#M,$|!x$+O4S;}!z7$!yQ'0!&Qf,rO1S;~Q1cO3S<0O2S<1Q1efSO!&R}1!s[0vO1S<2!s[&3O2S<4Q1efT!s[$!{>'Q;of!x&$;n!sa-fO1S<5!sa$!sB&<!sK427O1S<6!sK03Q2AQ;nO1S<7!wX+!{}&<8Q!{^0nS<9!yz'u2R'!v_$uO2f0!ywTQ!yw3U!yw3T!yw<S!yw3R!ywQ<:!yw><:!ywH<:!yw-<:!yw9!v1QR!v13V!v13U!v1<T!v13S!v1R;Q;mf!zY&;nQ!#5g-3f1O2Q;q!#vt&!#5Y$!vT2;!vT@1!vT';!vT/;!vT7!}E1!|n-!|N%W!|N1!|-%X!s;$!zZ'!zT/!wCLT!wC3X!wC3W!wC<V!wC3U!wCPQ;mf3!w@86!w@F!uVJU!uV3Y!uV3X!uV<W!uV3V!ysR<!y3@4!y3'<!y3/<!y38!vB57!vBmV!vB3Z!vB3Y!vB<X!vB3W!vBR=!vB@5!vB'=!vB/=!vB5!|MB[!|M7\!|M<!w119!w1mY!w13]!w13\!w1<[!w13Z!w1R>!w1@8!w1'>!w1/>!w16!uoWZ!uo3^!uo3]!uo<\!uo3[!uoR?!uo@9!uo'?!uo/?!uo3!yxB_!yx7`!yx<!v^S\!v^3`!v^3_!v^<^!v^3]!#7NQ!v[><Q!&k>O]!u=3a!u=3`!u=<_!u=3^!xuR@!xN/@!xN4!uX:=Q!#Fz0<A!'&\'!sX<!v2P^!v23b!v23a!v2<`!v23_!v2RBQ;Z!v2+B!u^$2AQ;!#5q$!v7A>!v71!#5r$!$L+$<Ag0216S<CQ1Y!$L>$Y!'h6$!|-%Yf2O1f1!#Eb$XQ10g021TS<D!&|=$Q!s/$!'~g$<E!$:R%!$:m$<D!#Q_%!s/$0O2!sh&Yf3O1!sA$!$pU&<FQ<E!sB&4O1!t$$!sB&g022>f2!tO%f0n20!%Xu&12!s-%0i2v2b!}h%vi2w2b!+4g$w!s+$;S<GQ!uR4<FpB112v!s+$w!s+$;S<Hf0Q1[Q1^Q1[Q;S!#LR%IQ;W!$Ns%;SO!+$b&<DQ1[Q<I!uU$!sV$WO2O3dO!$<X$rS<J!#:4&!su,Q1d!s2%O2dO3Q;WO3S<KQ4I!#YE$!s+$!x//!#T=+f0!x,+S<L!xF+@!xF1i2x1b!um$xf1Q<If0O6!sx;Q<I!sy-M!sy+?!sy1Q<GQ!v72Y!v7&NQ;|!v7'Y!v73N!v7,|!v72O!v71Y!v7-Y!v7&|O3S<P!v7'|!v73!t}-B!v8-O4!ur,N!ur4!s[-AQ<N!s\-g022b!#9#>g!#9#6h!#9#5fBQ6N!};;B!vx2!#Sh-BQ<0O2Q1effO1O3S<Q!sE3!+i'%!tY$S<RQ;nQ<8!sH,D!#A/6nS<SO2S<TO2Q<JQ<KQ2u!u7$I!vp4!yj,D!#322012xQ<OQ<P!se'N!wW>E!wW72Q;|f0O!$qb$rQ;W!s3-6NQ<QQ<Tg023<S<U!ui+!#Uj$;~!+l,+;~!y6$S<VQ;neS<WO2S<X!#7iPc!#7i2g!#7i2f!#7i;e!#7i2d!#7iQYg023ZS<ZQ;[Q<W!yQ$1!xd&f>Q<WO1!#e3%!xx&2O6!z3'X!y4+!{~&!x|%!s0$XQ1\f0!zT+!wz&!sp+gO1O2S<[Q1]fC!z$$f0O6i2y1A!wK$y!wK$RQ<SQ!wF4<2!wF,<2!wF&\!wF%]O2S<^!#Br&YQ!uN&]!uN,g!uN%]O1Q<[!uB,^!|d,!uB+h!uB4i!uB7h!%$-$!u?$3!u?%!u:%f:!%jD&i2z3Hms!s=$z!y|%!s2/i2{4__r!$Jq${!t-$zi2|4Hinv!s4$!+':%n211100001012!#9k%!sF$ri2}3Hfr!s3$}!sSE~2H!#cs$~!sRC!#3L%!sL&0!sL-128000i301epB2130i315Hacc!u]$31i324Hac!uK$32i334Hsok!s4$3i343Hfb!s3$4i353Hv!s3%5i365Hpin!sk%6i374Hsc0!s4$7i383Hs!sx%8i394R13!w2$39i3:4R132!s4$:!s:%!s2%!#c1<!#9q,1eg024^O1!#30'!#3E'0!sC%61!sC-!#6&10Q<V!#5c$EO!#c04<\!sB%FO!#bo@<5!{>-5!#9n$!#bN%V!sO16!sO-6!sO0\Q!#bo3!#bl1!#Jl0ei3;4R14!w#%;!s+%i3<3CndpB013<i3=3Cnl!s3$=i3>3Ch!zR$3>i3?4C216!s4$?i3@4C23!t$$3@i3A3C88!s3$Ai3B3H2!sN%Bi3C3H2!yt$3Ci3D3H1!sZ%Di3E3Hok!s3$Ei3F3Hcp!s3$Fi3G3H!t_&Gi3H3H!t_&Hi3I3H!t_&Ii3J2HZ!s2$Ji3K2!se&Ki3L2!sd&Li3M2!sc&Mi3N2!sb&Ni3O2ZP!s2$Oo").
Qed.

  (** a fill trip with more to go: lens[h] = len, h + 1, cnt - 1 *)
  Lemma cl_fill_more : forall h cnt len, 0 <= h < 316 -> 2 <= cnt <= 138 -> 0 <= len < 65536 ->
    getr R 13 = zw h -> getr R 12 = zw cnt -> getr R 11 = zw len ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_FH) M s6a_rom)
                  (mkst R' (zw cl_FH) (wbytes M (zw (S + 168 + h * 2 ^ 1)) (Z_to_le_bytes 2 len)) s6a_rom)
      /\ getr R' 13 = zw (h + 1) /\ getr R' 12 = zw (cnt - 1)
      /\ (forall q, reg_in q [10; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S H9 H24 HFA HS HSa Zs C440 WL RNG FpF FpS FpSs.
    intros h cnt len Hh Hc Hl H13 H12 H11. pre. unfold cl_FH.
    pose proof (zext2 h ltac:(lia)) as Z2.
    pose proof (shadow_of_range (S + 168 + h * 2 ^ 1) ltac:(lia)) as RL. rewrite shadow_of_div in RL. unfold SHB in RL.
    dhide. symexF_open s6a_segs clFH_C 30%nat [false; true] [RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (25, ELit 2147450880); (13, EVar 33%nat); (12, EVar 34%nat); (11, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 316); (34%nat, 139); (35%nat, 65536); (38%nat, 2^48)]
      NoRegions [FA; h; cnt; len; 0; 0; S + 168] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1188))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FM" G end.
    dshow. exists R'. rewrite ?Z2 in Hms.
    split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-FM" T end; fail]|].
    split; [symex_reg HR (13%bv : reg) as A; rewrite A; f_equal; lia|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia| fr_done Hfr].
  Qed.

  (** the fill's last trip: lens[h] = len, have = h + 1, into the loop's check *)
  Lemma cl_fill_last : forall h len, 0 <= h < 316 -> 0 <= len < 65536 ->
    getr R 13 = zw h -> getr R 12 = zw 1 -> getr R 11 = zw len ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_FH) M s6a_rom)
                  (mkst R' (zw cl_J) (wbytes (wbytes M (zw (S + 168 + h * 2 ^ 1)) (Z_to_le_bytes 2 len))
                                             (zw (S + 156)) (Z_to_le_bytes 4 (h + 1))) s6a_rom)
      /\ (forall q, reg_in q [10; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof using fx M R FA S H9 H22 H24 C384 HFA HS HSa DS AmS Zs C440 WS WL RNG FpF FpS FpSs.
    intros h len Hh Hl H13 H12 H11. pre. unfold cl_FH, cl_J.
    pose proof (zext2 h ltac:(lia)) as Z2.
    pose proof (shadow_of_range (S + 168 + h * 2 ^ 1) ltac:(lia)) as RL. rewrite shadow_of_div in RL. unfold SHB in RL.
    dhide. symexF_open s6a_segs clFJ_C 30%nat [false; false; false]
      [RVal (EVar 38%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (25, ELit 2147450880); (13, EVar 33%nat); (12, ELit 1); (11, EVar 35%nat);
       (19, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 316); (35%nat, 65536); (36%nat, 2^60); (37%nat, 2^48); (38%nat, 2^48)]
      NoRegions [FA; h; 1; len; (S + 156) / 2 ^ 3 + 2147450880; S + 156; S + 168] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x1188))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_o. 5: sfo_sok_o. 4: sfo_fb_o. 3: sfo_vb_o. 2: sfo_pins_o. 1: sfo_sc_o.
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    1: dU1 ltac:(try rewrite Z2; refold; try sh_rd; try sh_sep; try side).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FL" G end.
    dshow. exists R'. rewrite ?Z2 in Hms.
    split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-FL" T end; fail]| fr_done Hfr].
  Qed.
End Fill.
End FXG.
