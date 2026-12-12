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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_IbA_Cl6b () := KReplay.lz_vm "#$A-I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2ltK!s`?1!s~,4Init5Logic3and!s{@e!s{@2!sD=8positive!sKI3C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E16MemRel4cellC<!shT4D17b3DUA3Tr23D6A6Segs6a8s6a_segs!v8<3add!uNG1!sh=mul!sC=sub!sC=powK!x<19Datatypes3nat!w9/!sE71!vIc4J6BA7IbLib6a?shadow_of_range!tJ<4list01I4!uN&9micromega:ZM!s1';!uc%!tc$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!zp=!v>%!t[F7!#4Y=N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_soundK!#7f62eq!#8$3!vY-bool00K!sFA!#8h82eq!{:8!tt-=!tt0!sR6!|{&4findC;!#3y`7ShadowA3SHB!srk9!#4h'C!uy76eq_ind!#7-<div!#9kf9!t]%Sym=!#6I+div!tG<7div_po!#:<<>pow_pos_nonneg!#5|?!#3`F3!t8<Bdiv_le_upper_bou!#5@3!vj%4True!#?P=:pow!t|&!y_69SatDivModCZ_div!sP&!sWJmod!sW2!tT;6modulo!#:`A!#3/6!#:`:!#3[D5Psatz06!sOK5!sOK7!sOK!#5$>3Pol!u;8!sG0!shD1!tZK!vzO1!{>@3!{>F!#9LE!#:ZE4!#3D78!#3D$_r!#Gh?3!v7D3Op2!#Du=!~j$mul!tR83not!u}F7!}i85Fals!}j?9mod_small!w{N3!v,,5Lists7ListDef6Forall02I!#J$XSymEx28sidecond00C!snac_denot!slY9!sl%Tac3mkEC!#3V:3app!t/c6NoVals!smc2F0!uadF0'K!x'i5!snY:!sn%Expr4e!#E,$!sni1!uNj1!#BjA2K4ELinuxProcessSemantics5Riscv5Instr;branch_!sx$!uXk:!snj3!snj;!snj9!#F\9x00I45stdpp9bitvector;definitions2bv!#Q6=!#JS&0C8!tuT8PropExec3rdnC!u]c2zw!#LIC1C!ym:?!s<26BvBase=bytes_le_to_Z!#Fbp6sh0_r!#G|<7add_0_r!v7eed!#\C_<cell_read_at!#Da<of_nat!#EZ5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkre!#>\88!t_%fl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!}-<3nat!#R03!~2,!{OTZ_to_le_!{W$!s}83and01!~E_@!|\+!t<&!#A9B1!#@I_9scs!#@Jh=!t^%_o!zv%!uy^4getrK!#6nC1!wH8!#PJ$1!uDc7pins_ok!#X}<prod00I!#9oh!#Ym=!t6$1!#57dvv!v2c8vb_go!#Dme8f!soj7rg!so$!#I|_6region00K!slg!}Ea7flat_ok!#I{<snd!t0`6sok!t/@fst!#T-J4!xwd!x-&!xwW4LibA5ExecF6acc_in!ska<rng_acc_litZ!#SHAo!#?x<=mod_pos!#]u$!sMAneg!sM25!#;M$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#4`;:comparison!#TV=7!sL%e!xIY7!xI%F7accs_ok!sla8run_accs!#t1g8IbA_Cl6a5clK_C!zzc4RVal!skc;entry_state!}I<6length!vja<symexF!#m5$!#{Dm7s6a_rom!#6;_9sym!u{%!#SCZ!#<@3@!#R{F5aluop07!tBj<!snj4!#:n`s!yk$!#@&Z!wY5!#^[`3runC!wR@7Prelude5bvmap!#<-`reg!#3~\!v_+_reg!#@'c6reg!#:4X!#@r0chang!#QUZ!sn-sr_pins!v9`5sr_i!#?gainv_ok!z[V!#=C,7mstepsF!#YI`4mkst!uC`4s_pc!sh`9mem!#N?^!w_+_log!$7u=N00C!#Mi?;bv_unsigned!sPA5bv_eq!sJA4BvWf!#oQ;tra!zGb6sr_ge!vRZ!#6o-zalu!slV3J6S7InflMem>zalu_srl!#oF$!tbd6szwrapC3!w#%7tactics<f_equal_hel!#5|]Aux>!t/%32!u#_!#3`+:!#5?$_sub!#C/n4a5r16_D!#D'p4cl_K".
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
    ltac2:(KReplay.run1z (kr_t_IbA_Cl6b ()) [] "#/?]p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000NS11g000jS12p,2hvO2g001HS13g001cS14Q12f1O2S15Q11f1g002?S16g002]S17Q!s%Og003BS18O1O1S19O1S1:O1S1;O1S1<O1S1=O1!s$5S1>O1S1?O2S1@!tp$3gg004iS1Ap,1Mg006=S1BQ1Bp,1SQ16!t@/6ZS1C!s4$!s+%!tL&DO1S1EO1S1F!t6,GO2S1Hg007?S1Ig007\S1J!v8$!s|$8O1!tN$89S1K!t6'!sw&L!sH,S1MO2S1NO2S1Og008VS1PQ1Pg0095S1Q!sW%Rf2O5g009TS1S!u25C!s%'!vF$TO1S1UO1S1V!t{'WO2S1Xp,2HhQ13Q!wq$p,4holdO2S1YQ11!s5&Q1KQ!tn&=O1S1ZO2S1[O2S1\O2S1]!se$YQ1\!sn+Q1XO2S1^Q11Q1X!sf-!tg/C!ur+_O1S1`O1S1aO1S1b!u{%cO2O2f0!t%'0g00;1S1dg00;QS1eO1g00<=S1fQ!s3']S1gQ10!z0%hg00=;S1iQ10!sE$=YS1jg00>=S1k!s;'>hS1lg00?GS1mQ1mg00?gS1ng00@GS1oQ!sQ&Q1lQ!sG$Q!sB%kS1p!sB:AOS1q!u#%B:S1rQ10Q12O2S1sg00B]S1tg00CDS1u!sA$8O2S1vO4g00CgS1wO7S1xQ!t,9Q!t$$Q1vQ!sk$DGS1y!s7$!t4%LO2S1zg00DjS1{!w0-!zn$|O1S1}O1S1~O1O3O4Q!t;$20O7S21g00EHS22Q1mO1Q!up9!tdBsg00EjS23g00FQS24!tz'!tl%WO2S25O3S26!tJ+7!syA26Q1tQ!uZ&zQ1{Q!y5$3S28!si&O7O8g00G4!sl,nO2S29g00GVf0f2g00HHS2:g00HbS2;g00IBS2<O2S2=g00IbS2>Q!s>$J<f0f2O2Q2<O3dg00Jh!x+%f!vN$S2?i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$3!{|$2f0O2S2@Q11f0!|0-~O1S2AO2S2BO2S2CO2S2D!|g-Bf1!vg&EO2S2FQ11Q2EQ!|<%pB1000pB1123f0p,1Sp,2HSO2S2Gi247__arith!ti$4i252H0!tg$5i261H!s1$6f1f0O2n200100001012!s/$00i271a!sb$7O2!ta%g00KGS2Hg00LSS2IQ1XO1S2JO2!tf$J!~Y17Q1`!~P$2KO1S2LO2S2MO2O2g00MeS2N!x`$J!vD'4Q2Hf0!sq$f0Q!sP%i281z!tw$8S2Of0Q1Bg00NAS2P!#3p0!#3d'2QO2S2RO2S2!#8&/!s%IC!s%CaO1!s$SS2T!s,%UO2S2Vg00N^S2W!vZ$O6!uq+Q2V!ve&V!us$S2XO2Q!#8:97Q1TO1S2Y!t3,ZO2S2[!#8/%!#7K62[O2S2\!t1$[Q!#6n3Q1dQ1eO1Q!#6_%Q1hQ!#6K%Q1j!}j821Q!#3F`Q23Q!#3<12ZO2O3S2]!~N&!#36A]Q1tQ!~{0Q29Q2?!}f%!}Z%!}Q%!}I,!|o4!vZ%^!wE&^!|l6Q2G!|T%!|N%!|IC!|D1!xK$IQ2[O1S2_!t4&_!{H&Q!{m&_Q!{F&Q2PQ2[Q!{%%`Q!yL%aQ2W!sg$!yG0a!sr&a!yG&b!|i$P:!#=_/p,2hbO2S2c!y26Y!xoa!xMF1v!#8J'd!yD+2d!wnG!#D}$0O2S2eQ15!#5D2!uZ$f!wo$!w`B0!w`3S2fg00P[S2g!v@'!v;61!y7$LO2S2h!vF,!vC1g00QCS2!vE'!s-'!v6B1tQ1z!v6+j!v%;Q2hf0!uTU!uA6!#Ct$!xw&k!uC'p-0!xfZ!~L92dg00QaS2l!sE7f3O6S2mO7!xuNi294__p!#<>$9S2n!u%'3Q2ef1O2!y-2!s+$9S2of0Q14!uh$Q16Q1_O1S2pO2S2q!x\&3HhbO3!yQWrO4S2sO4!#6U&P!|}'2cO2S2tO2S2ug00RE!s?,!s0+sQ2s!yp&!sU%vQ!zB$Q!#:V$wQ2h!s~'Q!~<%12!~j&x!u_+000S2y!#4p&!z_$zg00S1S2{g00SMS2|!sz%f1O3pB0000i2:2Ha!uZ$:S2}Q2zQ2{!t9'!t-$~!vg-:S30!tg'LO2S31!tg-L!tg,M!#5},000S32!t#&!tO&L!tO,!tI&33!tI1!sh/!sF$4g00T1S35p,1S!ti$!z}'1SO2S36Q2~!wA-!sJ&S37!tY1!u4'AO2S38!u4-A!u4,B!u439!u41A!u45:!u41B!u43;!tF&!#?z%!#=A$_O1S3<O1O1S3=O1S3>O2S3?!tc,3>!tc+!#@a$!sH%@!tn3A!tn03>!tn5B!tn0!sh0!sF$CQ35!zn/!~g$4!zM+3DQ2u!ve5!#3A&3EQ2hQ2kQ2v!tg1F!tg/!sT$!ti5G!sJ&3D!ta1Hg00Tb!#@r';O1S3IO2Q36!u<'I!xr'g00USS3J!sS$3IO2S3KO2S3L!xh6!#Sf+3M!w0,!s<+!w5'!{$4N!w&0!sV&!uD5O!w/01!{,4P!tU'ZO2S3Q!tP-Z!tK,[O2S3R!tN1S!tN1Z!tI5T!tI1[!tI'S3U!tL'VQ35!#?+&Q2\!|A-`!|5235Q1X!|u&^!sN-S!sN1p-!s%&Q1!s%,g00V3S3WQ1eg00VSS3Xg00W?S3Y!sD%WhS3Z!s1%XQS3[!s]$!#HbR!s%~!s%'>O!#I8@3\O1S3]!sLAO1S3^!s?;!~a$`!s8/aO2S3bQ!v>'Y:S3c!s1&c!vF$8g00ZD!s9%ZeS3d!v\'!z~&8Q!s9&2O2O4S3eO3O2S3fQ!wD$!t#+[FS3g!sN$P!s%$RO1S3hO1S3iO2S3jQ!sD&RO2S3kO3Q3kO3S3lO3O3!sq/Q!t{'Q3f!sZ'QO2S3m!sP>!u@$3eO2Q3j!sM5!x~%LO2S3n!s:'!ty/PQ3iO1S3oO1S3pO1S3qO2S3r!ss=2QO2!s7'rQ!ti@!t7$3pO2S3s!sw8!sP+j!soAmQ!vK'!s?5!s^$!s$3g00[oS3tO2!#BY&O3!#D~,\[S3u!sg$!#[v$gQ10f!xI$vf2!s5&4O2O4f1Q!#EO%O4!#C8C!#I7\!#F#'3w!#OU+!su8g00]9!s?7O5S3x!sc,!tCF!#[H-=O1S3yO3S3!tY'O8O8!tZB!s=;!u;DQ!txR!wk%7!#9c'{!vM+|!tu^2j!s_D!tjO!#Xm'3}O2!to+~!u_L1tQ!uO,40!uOG40!u8D!#Jd83~Q!#J_96O6!#J\,!#KbR!s|;7!s|^!#OOF!wK%9O2S41!#W{&!tY:8!tY1!#g9A23g00]]S42Q10Q3{Q1v!#fd'O8!s$/!#M{B;4__x!s4%;i2<4__x3!s4$<i2=4__x!#M9$=!#NE$i2>4__p!sV%>i2?4__p!sV%?!#>f7Q2zQ3U!#B|&!#@J+f4!#I&2!#A[%f6!#AZ&f5!sI2!s<%4O!#YR&12f7O2f8!s7/5O2S43f:!s:&!sX$8O2f<O2Q14f7Q1If8f7!#['/!s+G!#Po&;!s+$<!s+$=!#Q%$!s+$>!s+$?f0Q11!#K`$BO2S44Q1\Q!#Q/'1S!#Ov+f3f8f9fD!#QE$p,2Hh!#f@$>!#QO$i2@8__sat44!wx%@i2A!s8'!#XF$Ai2B!s8'!#R,$Bi2C!s8'4!s8$Ci2D!s8'5!s8$Di2E!s8'6!s8$Ei2F!s8'7!s8$Fi2G!s8'8!s8$Gi2H!s8'9!s8$Hi2I!s8&5!yp%Ii2J!s8'!u&%Ji2K!s8'!u&%Ki2L!s8'!u&%Li2M!s8'!u&%Mi2N!s8'!u&%Ni2O!s8'!u&%Oi2P!s8'!u&%Pi2Q!s8'!u&%Qi2R!s8'!u&%R!s+$6O5Q14Q2t!#u['Q1SQ1O!#do=1O!zT&O!#dl1!{U,3WQ1eQ3X!#>i0n!#?T&hO2S45!#?0+!#@{'QO1O2S46Q3mO3S47O3S48Q3tO2!sy=jO3S49!s='k!#?S%S4:Q!#?A0!#?C+!#?8/2O2S4;!#?&-S4<!#?,B!#7{[!#5G94O6S4=!#5@@3{Q23!#sZ&!#i{-VO1O1S4>!s,%?O2S4@!#g/'S4A!tyC!#i5m!#uQ2GO2S4BO3S4CQ42!#HW$^@S4D!uG&!uD,!#>t$4EO!#A'18O1O3S4F!xB%G!#j+G4G!#j+3!#8LD!#8D$!#8$$!#7^,1!$'Q&4HQ13f3Q14f2Q4?O!yN$I!#6W+2!{{$f!#X[$!#7+,Q1BQ1Bf3!v'&JQ1IQ1Jf4!#L1-M!st%K!|f%4K!#k@2!#6{<9f!#gF%!$,_%S4L!s0$p,1Sf>p,3Hhv!#6I$!#31$!#l#^1OO1S4M!ts&M!#l#04M!#l#-1O!#\|$4N!#l#$4OQ2W!sg$!#l#-4!#3O%4OQ!#ug'^cS4P!w@$BQ1I!$+s%!#u5'<O1S4QO2S4R!sT$_AS4SQ3]O1S4TO2S4U!zD$>!s+$P!#yX/aO1S4VO2S4WO2Q1NO!x`%8S4X!#5B4!sh%1IQ1NQ4WO2S4YQ4UO3S4Z!#m@J!z_@2!s+-!{r$1vQ!{b$4F!{g3a!{g%[O3g00__S4\!|t&!se%1v!sU1<!sU%]O!#31&4TO2O3S4^!#BR'!#rvC!us+!zh$0!zh2!v/$!we%f0Q4RO2!t2&!z[%f0!zI%1!z-UQ4Z!yd'YQ4XQ!xw&N!tc+f0!x#-Q2:!sE%O2Q2P!sY$W!y'$`F!w}%!xE4g00`gS4_!uX&4WQ1!v9$`O1S4a!#oA:Q!#o<1g00a@S4b!#6$T4[Q4\Q1s!#4F&6!#oW;4`g00adS4c!~V%!#oeVO3O6Q4Uf0!~Y&6Q3JQ4U!#_T$4dg00bAS4e!s9%!#>,=4U!}\&!sa%!#>,3!#^6&bdS4fQ3m!#=:,mQ!#=|$tO2S4gO2S4h!#=^9!#^Q&3]!y~$46O3Q3m!sb&!#=Z7!#qTEx!#=;Zm!#K:EQ!#<S'S4iO7S4j!#<4e!}\,!y_A^Q1tQ!#U]+7!#:}I!#:w&2@Q13f2Q14f1!#:j%!#:N0If2!~8,S4k!xp&k!xp&!#:199f0Q!#9v%f@!#9r$O4!#9mU3O6!#7j'Q4d!#7$%l!~Z$g00cPS4mg00d1S4ng00e9S4oQ!$?|'f?S4pp,1Rg00gCS4q!zc'0p,2FA!s1+hb!s1%Q2V!s:'!#l~$!s3'bits!sI&1X!s],v!s]'a!sC'H!s/'!$A@3!#o`&CQ!$A#$S4r!#d&,4sO2S4t!sd%f<!{M$0!{M%!#^l7g`S4u!s0$hgS4vg00ijS4wO4S4xO3S4yg00jnS4zg00l6S4{!#aw+!s%k3qO1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO1S5H!zm$!#JU$g00m>S5IQ12O1O4S5JQ3WQ!y6$nFS5Kg00oNS5Lg00onS5MQ!sQ&Q!sY-N!sY%Q4zQ4{Q!t<%O!#ko83}O1S5PO1S5QO1S5R!xC+5SQ4|Q!wB/!t{%TO1S5UO1S5VO1S5WO4S5X!t?,5WQ12Q3i!s`&!sK%YO1S5ZO4S5[!sP-OQ4Q!t2,!sK%\O1S5]O4S5^!sP&5KQ2<Q5MQ5Z!uZ/_!so0!zi3!s%$3}!u?%!#km-5a!t@-!t;$bO1S5cO4S5d!sy+g010`S5eg011hS5fQ5cQ!s4$30S5gQ1ZQ5fg0148Q5ZQ4QO2Q5IQ4TO1O2O2Q4VO2O2S5h!#~C$5iQ2U!xM'!u9/j!u9=!wy$k!u&'l!u&-!t}$mO1S5nO4S5o!vD'!xb-5h!yf$R!sY'!sT$pO1S5qO4S5rQ1dQ4nO1O3S5sO3S5tO3S5uO3S5vO3S5wO3S5xO3S5yO3S5zO3S5{O3S5|!#@X%2VQ10g015@S5}Q1fg015ZS5~Q1{Q1:!u+&60Q6!$'_$>g016=S61Q60O1S62g016_S63!#5B'17_S64f1O1!vF'O4g018cS65Q60f0O2S66O3!#6L$g019ES67f0O1!#A0$68O2i2S2bspB01!#uB$0128g01:BS69!t7&!#5+:!{v/<!yC-6:O1S6;!s6,<Q1Xp,2Zs!#?M436!$0Tz1xQ2mO7S6=!#=/'!$07D!#;m$S6>!$0/,@f1O2S6?!$0286@f0Q44!$Dd+3S6A!#C4TS6B!$69:6<O2S6C!#EvJ!#ecGrQ10!t#&D!#J7AQ6C!#EUVS6E!$6?8!#;k$!tJ%FQ2M!#\-4!$6FkmQ20O7S6G!#grH!#Wd'6DO3S6H!#q822K!~[$6I!#h''!#BRM13f1Q2CO2S6J!u~%f1!u|$!$1r2!#B&+!xm$!$1f$!yu0K!wTWL!#IY9!~;%XO2S6M!t@$XQ6F!$FRN!#FkVvQ23Q!$R,+6N!w_B6Q1tQ6H!#Fn'!$A'E3Q14f0Q1Bf!$SI%6OO2S6PQ11Q6O!s>%!zC%Q!#FQ%!$Od'!#QrVO:Q1BQ2V!$WY$6Rg01;WS6SQ2VO1S6TO6Q5}Q!#8',Q62Q!#7q'Q64Q1Bg01<8S6UQ!#F>$Q!#F9~!#F91!#E\'=!#E\@Q4uO3Q4vQ4wO4S6VQ5HO2!$&Y$!#9z,Q!#9k+Q!#9f%6UQ6V!#=\'2O3S6W!#9e%SO2eQ!#I8'Q4xQ5JO4eQ4mQ4nQ4yQ5NQ5{!#UE&2O2!t$'U!sR$!sy'S6XQ6XO3!sr3NO4eS6Y!su-XQ5zg01=<S6Z!sP'1B!w%%5SO2S6[Q4|Q1XQ1Xp,4C384!#W2&XQ!#Xo+Xf0!#W2&!#\0;XQ1XO3!#[zf26Q4\!|B,!#ZeJ6OQ6O!#Z:-!{EH!#3F3Q3J!$V#,IQ16Q1:O1S6\g01>FS6]Q4|O1S6^O2S6_O2S6`O2Q4eQ1XQ6`g01>fS6a!v>$!$cf&6`O2S6b!#Q2%!$c|1IQ6\Q6\O2S6cO2S6dO2S6eO2S6fg01?QS6gQ1^Q6b!s+$eg01@:S6h!sn$^Q2:p-0Q1^O2O3g01@`S6i!wC$!#6S$0f0i2T1x!ur$T!s9%!#AW$AEQ11!v'%O1i2U1y!sJ$U!sP%S6j!xA%!zK'XO2Q6`Q6dg01AcS6k!t3'!s%/K!t?$!t:'!s19K!sS&!s~$g01BIS6l!td+BlS6mQ1K!tg&4O2i2V1m!sc$Vi2W1n!s1$WS6n!v[$L!tn'LO2S6oQ6_Q6cQ!tl9I!tlFI!tl/Q!tg'Q6mQ1I!tb,!t]%!tX'p!x/%!sZ'!x8$qQ6^Q!yI$CPS6rg01D5S6s!t\,6]Q6]!tT:6s!sr']f0O1!t>&TS6tQ4|!t;$qO<OBOBS6uO<O6!}J56ff!$ZF~1nQ!$enH!#ZW/!$Y^J!$c:+!#Yy0!$YL[4O3O6O8!#:5D!#7b&OO2S6vQ5SO2O1Q4|!#86>WO2S6wO3!#81<X!#810[Q5y!#6c/!teAf1O1Q3i!tQ7!#hM$!tH-!s-$8Q!#8:,XQ3i!#p5%!s'$3Chv!tK%!#n/%!#6<%!#]a$!#84B!sp,!#88h1vQ4\!$[7+!#88If0!tw%!#kJP!#876!#q'/!#7-$]!$?$$6xO2S6yO2S6zO2Q4e!sQ%6zQ!#8%$4LQ11!s:'O2S6{!#8'$!s>-!s}/16!$vf$6|O2S6}O2S6~O2S70O2S71Q6gQ4LQ6{Q4LQ70Q6hQ4LQ4L!#8'%4LO2O3Q!#7~2!#3>&1Q6j!w_,!#3@$!v3%2!t~$~Q!#7S^!#6f'6oQ6yQ6}!#6[_!#6&'6qQ6xQ6|Q6rQ!#5mKtQ3iQ6|!#5s&|O2!#5]$!#5Z871!#5Z`!$8e<4i!$6r-!sM<!{aC1tQ4]!#5vO13Q2e!#Id$4?O2S7!#iE&!%%s$Q4RO!$rC5!~W%HhvO!$d#U!#6;'1BQ1X!#Ij$73Q6S!$r$$74!#IeFQ6w!#G`&!#4x8!#6K&ZO2!#6H>[!#6H0^Q5xQ!#FW44QO2S75Q4|Q2aQ2ap,3C32!#]0&aQ!#D`'2a!#FVD!sh$!#FVi!$nv1UO2S76O3S77Q4\Q77!#zVRBf!sl'8Q78!#5i+Q2`!#z3W3JQ2aQ!#FM&!s1$!#5E%!$U9%aO2S79Q!$mX$6`O2S7!$;y%!s<,dO2S7;O2S7<Q6gQ79Q7:!s+$;Q6h!s/$9!#5-%79!#5-C!wE%!~O&2a!#EZ&Q!#A-:7<!~Rx!xE@76Q23!x+,S7!$4LA77Q1tQ!#YQ'S7>O7S7?!#vRe!tR-@!tRG!#B|Q!xv%2UQ78O2S7AQ11Q78!$sP$7BO2S7C!yB,!$u}$!z[$DO2S7E!sT$D!#CZ5!zn$f;!#4KE!#C`_v!~v$!#CUC]!#40@^!#400_Q5w!zD5!$&V&!#>F%2O3O!#:&b!#}w+!$&mV!#BF%!$&m+!#H[G@!#BM%!#ja$Q!$'$&!#9U5fA!#9QV!vF+!#X-&ZO2Q6XO3O1!w=3_!w=1dQ5v!#8G55aO2S7FQ4|Q1HQ1Hp,4C440!#H;&HQ!#69+H!#WxEHQ1H!#8Hh4CQ4\Q4C!#8/V1GO2S7GQ7G!#X&iH!#80'!s1$!#80/1HO2S7HQ11!sN'S7I!#80%!s<+dO2S7JO2S7KQ6gQ7HQ7I!s+$JQ6h!s/$H!#80&H!#80D!w,$!#Tt&H!#80DK!#R8~!#6gI!x8+S7L!xhD!#ReZ!#6F,!xr%MO2S7NQ11Q7M!#Rz~!#Rz:v!|o$!#6@Cc!#6@@d!~%1jQ5u!$:]/!tWE2PQ1BQ1Hf1O2S7!$Av$Q2U!#eo668!#R{4!#x:/6<!$O$$ZsQ6BQ6EQ!#mTA!$O7+!#mQ0!$O72!$7e;n!$7XF!$Mmf!$L<-!#nw[!$JeO!#nt,!$JcZ4HQ!$JH%4f!$J-&2!{e$!$BA%3!$J'47P!wZ%7P!sT%6<O2!$6y=!$J++!$Iw-A!#M8%5!|QV:Q4lf0!#LvH!|1%i!zo=!#mA=j!|H1oQ5t!#;K6lO2S7!$/]$tQ4tp,3C8!#;J&4tQ!#9T'4t!#;JD!sh$!#Llw4sO2O3S7RQ4\Q7R!#;`V4sO2S7SQ7S!#;`h4t!#;`'!s1$!#;`/4tO2S7TQ11!sN'S7U!#;`%!s<+dO2S7VO2S7WQ6gQ7TQ7U!s+$VQ6h!s/$T!#;`&T!#;`D!wC$!#;`%4t!#;`DW!#;`~!#;`I!x8+S7X!#KIAR!#;`f!xr%YO2S7Z!~c$Y!#;`~!#;`=l!#;`En!#;`@o!#xY3sQ!#wt/!$6V'Q!$UO+HQ4!~O$[Q!#gpH1R!tp7f>O3S7\!#;s3!#=/M7O!t+0!ss5g01DTS7]!vlA!sl'S7^!tu6=!v^,g01DnQ1Rf<O2S7_g01EkS7`!s{&7^Q65Q60Q7_!|w$!sl'Q7_O1S7af<O3f9!uV&3Jf<!#g+21RO1S7b!#9X$cO2Q1!#hL+=!$S_'4ef<Q7c!#>q9Q12f>O2S7dQ11f>!%6h&IO2S7eO!%L{c!#bX_!$b-%?!$x'+7f!#c\j!$Y]/;!%[P,!#clO1f!tn%S7g!#cl0!vZ%!#Q=0fBf@!#Q:VO3Q7ag01FF!ya$!#6T5d!wk+2nQ!%Cm$1fB!th$!tC$!%CXUO3O6O4O4!#>v&1BQ7[!#e1%hQ6SQ7[O1S7i!#?9Nh!$,s,R!#43>q!#43@rO4eg01GSS7j!#3~$O2O6!s$7g01H4S7k!sd-!$DX%JQ5|O3O4S7leQ7lg01I;!sr$!t8+6VO3!sT'rQ!$E71!$EI+!$F>&!$G_'!$Hc'!$I3+!$If&!$JA'!sn,J!#6-&!$1X8S7mf0O4Q!u9,6VQ7mO4S7neQ7nQ!#3T$5~Q3yO1S7og01JIS7!$S9%1KJS7q!{J$DO1S7rQ16!%Xs$7sg01KmS7tO3O2S7uQ64p,2FA!%1-$!w^$7oQ!so%Q7qQ!sb%5QO1S7vQ7tO3S7wO2S7x!s`%h!%bq$7y!sc=1UO1S7zQ!tB'{Q64Q2V!s^%|!s^>CQ5PO1S7}O1S7~!sf'80!sf$U!sf$81!u'>`O1S82!u'%8!sa$4!u'$!$uz$!se$5!se=2YO1S86!se&7O2S88!se%bits!se%9Q2{O2S8:O2S8;O2S8<O2S8=O2p,2H9Q7`Q7yQ8=p,3H1!s5%|Q8<p,3H22Q7`Q81Q8;!s5$4!s5$5Q8:!s5$6!s5$9Q2{!sb$8Q7tO4!s$,!u,-uQ64Q!$9f~!$9fD>!$9fN8>Q5OO2!z/2x!u<&8>Q4{Q5FO1S8?!sL4{!sL,5H!sD3!y/%!sD&I!y8$S8@!sL44!t81TO1S8A!sL48!sL1!sr$B!sL&2{!#O,$!s$%S8CeQ8Ceg01LIQ8>!wL$3Wg01MQS8!%@B$1N1S8EO2S8Fg01O9S8GQ10Q8EQ7sQ5OO4Q3WQ8FQ!s=,vQ8?!s=6zQ5H!s=6~Q8@!s=582Q8A!s=66Q8BO4Q1dQ8F!wz1S8HO3S8IeQ8IQ7`!#>j'!#3%$2S8J!$#&$FAQ3@O2S8K!#;F%3Q2k!$#E%b!$3-$8LO2S8M!sD&!#q\%VO2S8NQ2XO2S8O!s?$]!sH/!|k'2S8P!%w'$!zS$1ZO2S8QO2S8R!sU'!%v_35RO1S8SO2S8TO2S8UO2S8V!sU&!$%3-6Q1CQ!$|X%8WO2S8!t]$Y!sQ&79Q2bO2S8Z!s7'!#b=&!s~%[O2S8\!sB'!#Mw&!sB%]O2S8^!uH/f?O2S8_Q11f?!#>r$8`O2S8a!#3@%!t8$cO2S8dO2S8eO2S8fO2S8gO2S8hO2S8iO2S8jO!#36$JQ8K!#>I48J!#>I'6>Q6@f0!sM%FAp,3HFA!#>IV!t46K!#\B2!$OKm!#CCQ3=!#CC,S8k!#DO,8k!$O:T11f0!{9&lO2!#CS$!%V/1!$O93!{y$!w'bO!#8E$MQ8jQ7`Q2kQ8LQ2r!wB6L!wB~!wBC!%-1'2p!#Hc+8m!%=5M!$WU+!~z$n!#HD&!woU4f!tU%S8o!wo'6\!wo:2kp!%cg`!we&OQ8i!s/$NQ2!%#O58N!wb{7=Q!%gK/7@!$^:I8p!$^:+7Af1O2Q7E!$^758qf0Q2XQ2S!#JNG1!#3'D2X!zg~7>!v'/>!v'Kr!yX/7B!#ek%D!$ZS9S8sf0!$#6%2VO2!v;\!yT%1]Q8h!s/$!v>%f!#TA5\!#Sua!}4E!#]d'S8t!#6$+t!#RSG1f0!%#W$8u!}#%!%_M+!#cc+!%CJ$1!#RHW!|t%RQ8g!s/$PQ8Q!|t6P!yo-!#o;2!#o2+kQ47!#o#3S8v!vm+!%>6$!$eF%f!s6'4;f2!%><+O4!$0]v!#h6%!%?^$DO2S8wQ1zO3Q2!%xi,Q4=O!%N@z23Q8w!#iF'!%?l85O6S8xO!%tG0!#pAOB012>!%Lg03!$d['1LO!%ze$8yf!%$@-f2O2S8zf4O2Q8z!#p/@!s+$>f0Q2q!y@%hb!#DX%p,2H!#8=&6!zGU!z36Q!#A%~!#A%E!#^J$Z!#<e,{!#@y-{!#@yY!#Gx$|!#<0&!s5%}!#@|8!$l]$2hb!x'$!#Hq'!w9/!#<J]VQ8fQ7`Q1^Q8U!#5q5^!wGd!$sB-!#?XP6?Q2F!v35Q!$rzV!yr6U!uQe!$o{J!&>I35R!#5n$~!#BhV6JQ!$Wm$8T!#</6Q!$oCV!x}&YQ8eQ7`Q4LQ8!#BI54!#G,'!#cz+4!#O>$4?O2!$J0-!#Lah!#@\d!%8b-!~OK8W!~O+!~?U!$MQ$1f1!sm$!~28!$#F'!vH[!wt&ZQ8dQ7`!#S:$!#hp59!wt+8pQ!#EB$bQ2`f>!#EBib!t-,rQ!#C=-aO2!t6\!uR&\Q8c!uR$HQ8!%AQ57H!#4Gn7L!#4GR7N!#4G|[!#4G~!#4G/!$9;$!#44^7M!#44u^Q8b!xj$TQ8]!xj6T!xjpX!xjTZ!xj}]!xj~!xj1!$&E$!xj`Y!xjvaQ2{!s/$_Q8`!#?w54Q12fA!#{h,!#v{,E!#v{$EfC!#9uh11fA!sy%!#SZ}!#|K-7f!#9fUgO2Q1@!#Dk;2fE!v2]O4!#o`1!#oj0!#J]&g01OYS90!#ol~!#olB?Q!#olM91Q5EO2S9!#=C$Q9!&9W$!#jm'!#jO$90Q91Q5FO2S93!sO&3Q6\!sO;GO2S94!sO&4!%`'&!sO6TO2S95!sO&5!$3_%!sO7UO2S9!%t0%96!#KP$!sO8VO2S97!sO&7!}N$!sO9YO2S98!sO&8!#@y$!sO8\O2S99!sO&9!uC>bO2S9:!sO&:!tI>mO2S9;!sO&;!sO>pO2S9<!sO&<!$,b$2!#rV1!s$,S9=eQ9=eg01P]Q91Q3WQ8D!$lk$O2S9>Q8G!$ly%5EQ3!#q`%!s=0FQ6\O4S9?!s@4GQ2M!sW6TQ1[!s=6UQ1ZO4S9@!s@4VQ8T!sW6YQ8WO4S9A!s@4\!tG9b!sn9m!s=9pQ1?O4S9BQ1dQ9>O1S9C!|,9S9DO2S9EeQ9EQ7tQ2{eQ2{eg01Qf!~4~!~4D@!~4NQ9CO2S9FeQ9FQ7`g01RoS9G!$,]'!u<~!u<BA!#4JOHQ8Gg01T7S9IQ2;g01U=S9JQ!%Ss%!$Km%3S9KQ5LO4S9!s'$MQ13Q!ud,!sl$Q!sg$Q9J!%Qh%16Q6:O1S9NO3S9O!se&PO4S9Q!seAWQ12Q6|O3S9R!s]&SO4S9T!s]A!%PN$6Q1CQ!&aq%9UO3S9V!sj&!{c$X!sjA!%Oy$LO3S9Y!s]&!|s$[!#wj$9\O2S9]O2S9^O2!%OM-Q!$8>%4!%>U&!$OG+[O2S9_!$?#&!#>853Q8NQ9_!$<8b!$kDD!$joB!#c<$77!%nZ$23!$FWR!$jY$7E!u}&7D!u}2!#gq2Q2SfBO!$jQUQ6RQ6T!%sb'!%cL$6UQ9HQ5HO2S9`!$9=$!&Ln$BQ9`!tX4eg01VCS9aQ9HQ9KO2eQ2;p-0g01WHS9b!y''LO3g01WeS9c!yK,g01XiS9d!sK-S9eO4Q!su&eO2n!#@t&20101eQ9MeQ7`Q9QQ9^!xr8!u>%75!u''!#37$9N!u$+!y4a!#gn:xQ!#|@/!#h=\!$Ry2QO2O3S9f!#hS&!#jNF!sc'9N!$Fn$3!$r<U2@Q!#}o$!y1,f1!t]%!vx&f1!vu/!#oD2!#}{+!zWW!zO6OO2S9g!tP0Q9g!tQ/e!yN'O!zE+Q!z@,PO3Q!z;/Q!z6,PO3S9h!z6,h!z66Q!z6%TQ9]!%6o/!#4_-1XQ6|O2S9i!#4]%j!#4]?1^Q9j!&ol~!&ol$2!yKH26!$#V&!u8$kO3S9l!yQV!%<e+!#7j$E!sw$!$T7jQ73Q74!#4`8WO2S9m!#4`1m!tM/!y7+R!y77S!y7=SO3S9n!y7,n!y76T!y7%XQ9\!$S1/!tx/!$h|'0O!&c~%9o!$a3$!u#+oQ9U!vN-!yS=!sz$!&+:$!s`$4N!s`/!#;J~!#;JL!#48+U!#48Y!#;R0f1!v<1!#;L/4Nf<!#3sW4lf5!yi9iO2S9p!wh2p!tR/!yi+V!yi7W!yi=WO3S9q!yi,q!yi6X!yi%[Q2{!yi&!$Zy$!#3z-7[!%Kv$9r!#3z%s!yMF7[O2Q9s!$nq6!#~_3g01YFS9t!s@$dQ10Q4S!&9/&9u!&?B&oO2S9vO3S9wQ4:!$#5&!sp1Q9vQ48!$oR>!$#@'!$#[23Q3vO4O4S9x!$'a_3{Q4\!&2a0!$#C$_O2S9y!&2l+!#y3&9z!$#@C!#=jA1tQ9y!su+{!$$7Y8!'6bA9yQ!&&;-O7S9|!t9C!&?hm4CQ3{O3S9}!#@6M9}Q1zO3S9~!~w4!&>yQ<!s+$!&?#-!$`/&1!$s2%2!$s223S:!&?N&3O2S:1Q13f5Q14f4!&?N&:2Q13Q:1Q11f3!&?G94Q1GO!&OZ$:3!#3&':3!}K$!#4V2!s+5!#a0&!&O:-!#su,Q4lp,1Sf;fF!&?;-8!#<#VhQ7i!#5<8hO2S:4!#<#0:4!u8/!#5<'Y!#5<6Z!#5<<ZO3S:5!#5<':5!#5<5[e!#c7/g01Yo!ss-!#[a$!sv$O2S:6Q9LQ3WQ:6Q9P!s/'S!s/'W!s/'ZQ1dQ:6!#Tm-S:7O4S:8eQ:8Q4mQ8D!s%$EQ10O2S:9Q6sO2S::Q::Q8DQ!s7$p-0f0!sM+p-0f1g01[8S:;p,3RNGQ8GQ7oQ6s!$_h+!#W[~!#W[AG!#W[Mf1!$2v$O1f!%^Z%X1si2Y1k!y\$12U!#h&$12X12Y!s:&7!s:'U12W!z8$7S:<Q8G!vM%Q8G!vH%!#XG$O4!$zq+S:=!wb$:!sS7OQ5SO4Q4|O4S:>!sN=W!s{%3iO4S:?!sv?4Q!sv+@!tF@a!sN+A!sN=iQ2U!uC1B!s{@l!s{+C!sN=h!v@&RO4S:D!zn$:O1S:EO3S:FO3S:GO3S:HO3S:IO3S:JO3S:KO3S:L!#Y&/!zJ7!&$<$!t~'!#>Q&g01\=S:M!sV&1BQ37!%B7$:NQ16Q6;O1S:O!s~$!&+p%6]!sm+1S:Pp,4FpS!%b2&:PO2S:Q!#rR8!#6n$!#6v+S:R!#El+!#Ei1!%|{O4EQ23Q4E!#9a&!#8t9Q:Rf0!#6$C!#pN3S:Sg01]HS:Tp!''f':U!%?G+2RQ12O3S:VO1S:W!s<%!%20$BQ1IQ2RQ37O2Q!&~g%!sf%XO!&Hy$000S:Yg01]iS:Z!sG-[Q2x!#7C+:XO2Q11Q:!&{c$!#9:&S:\g01^PS:]!sa-^Q11!td&2S:_!sl$!s7$!sl%4Q:!%Sr$!sl,`g01_7S:a!sl-bQ:V!uX&37!uX$!sT'cg01_]S:d!sT-e!sT,:Xp,1S!sU,f!sf$0!tD$0Q:TQ!&}x%S:gQ!vM'Q1X!vL,2S!vL$!sN,h!vK/iQ:Z!sA,j!vE1h!vE&h!vE2kQ:]!s[,lQ!v40h!v4&h!v42mQ:a!s[,n!uX,2S!v-0oQ:d!sN,p!v$-hQ1X!sN,q!s_$!s=%!v#$!'AO&:r!v#,2[!v#-`!v#%!sN+s!v#/tQ:Z!sA,u!v#1s!v#&s!v#2vQ:]!s[,w!v#1s!v#&s!v#2xQ:a!s[,y!v#-`!v#0zQ:d!sN,{!v#-sQ2[!sN,|!s_$!s=$!v#%!&E4&:}Q4a!sZ&4d!v#&4WQ4l!v#%!sN+~!v#-;0Q:Z!sA+;1!#CL$!s4&!#C#,:~!v2&~!sB$!uU+;3Q:]!sf,4Q11!&QK%!sc%!s4$!sc%4Q:~!v:1;5Q:a!sc,6Q4`!u6'l!v:/;7Q:d!sN,8!sN,:~Q4d!sN,9!s_$!s=$!|<&!&Zc%;:!|<-O!y;,4N!|<&!sN';!v:/<!|<$!sA'=!y;0;!#wo%;;!y;1;>!|<$!s['?!y;0!s[%4Q;;!v#2@!|<$!s['A!xk,4N!v#0B!|<$!sN'C!sN,;;Q1O!sN,D!s_$!s=%0Q:T!'?~/;E!#6~,c!#6~$;FO1!#6{&!sQ%!vB&cQ2t!#6~%!si/G!vF/HQ:Z!sE1IQ2v!vJ-G!vJ&G!sE$!um,JQ:]!s_1K!vH$c!yW/2c!sg&4Q;G!vV2LQ:a!sg1MQ;F!uR't!vZ0NQ:d!sR1O!sR,;G!$vW&!sV+P!sg$0!tC$!|w%!&Vw%;Q!v^,1[!v^&R!v^'!sM$!vZ$1[Q2P!s\,SO2Q4d!vV/T!}2$!sF'UQ3R!vR,4d!vR%4d!#Lg/S;V!}#$!s['W!}g$[!vN/1[!sc&4!sc$!vN0X!}#$!sc'YQ;R!uv'!#7</;Z!}#$!sN'[!sN,4dQ4U!sN,\!s_$!#3v$!y~%!'<|&;]!vC,3I!vC&^!y{,!#=x'3I!'CC&!s^%_O2Q3K!vE/`Q!#=s%!sG%a!#4R%!s4%bQ13Q3LQ11Q3K!s:$!ud,cQ!#=q%!sQ%d!sK$I!vJ/3I!t:$Q14Q3K!vJ2eQ!#=i%!sd%fQ;^!vK'_!vK0gQ!#=d%!sO%h!sO,3K!#=d/;i!sa$0!t:$0!#\A;Bfd!#Dv$;jQ1Bf]!s3&kO!#P^&;kQ:PO2!s1$jQ:OO!u-$!#D>&f:Q2:g01`CS;lg01`iS;m!vO'O2Q;beO1S;nQ13Q43Q11f5!sA&S;ofBQ2:Q;lQ!sY%!z9%Q3R!sY$p!z]+f=O2S;qQ11f=!sK&S;rfQ!sc0!#5n$Q2xeS;sO1S;t!sf,!'JW$fL!sK&S;ufY!sc0!#9\$Q;2eS;vO1!s`,TO2S;wQ11fT!sK&faQ!t-%!#7E+f\!t-%\!t-+yfi!sL$!sI,dO2S;zQ11fd!sL&fq!so&{!sL,!$p^%l!so+|Q2wQ2yQ2}Q30Q31Q32Q33Q34!'Cl%8SO2S;}!'Cl+8S!~$%12!$>,0!y$$~!'Ci/8S!'Ci3<!'&E/!$>o2:S<1!tF&4QO2S<2!tF,4!'PD+4R!tF2<3!tF04Q!tF54!tF0!sh0!sF$5Q3?Q3AQ3BQ3CQ38Q39Q3:Q3;Q3EQ3FQ3GQ3HQ3QQ3SQ3TQ3VQ3MQ3NQ3OQ!'G8'4VO2S<6!u&-V!xb$!tz17!tz1V!tz58!tz1W!tz39!'-J8!s%5!#e:$4!'Ao&!#f#$!#eo'50O2O3S<:!$f+&r!s/'s!sQ,46O3S<;O3O3S<<O3!&gN86\O2S<=!&~c$<>!'#+/51O2S<?!t&,!t[3j!'#]+k!s|&<=!tG$O3S<@!#WH'3t!}t%!uK1!u5,j!s/&45Q!u#%O3!sM-?!tc04}O2S<A!tZ4rO3S<BQ3k!tB'!ud'46!sf'm!'Dv$<C!ta+O!#i$>!s+5!'$t$6O2f:!$i[+f3!s2-2!#iY15!s`08O2S<D!sc/O4O4f1!t9<7O2S<Ef:!s5&:O2S<FO4f4!tA-:!tA2:!sh09O2S<G!tA3O!'B{Z!'>BD!'=XP!'>M+|O!z+$!%[h&S<I!'@9]!%oiWr!wD$IO2S<J!%ot1S<K!$T7I1Q!&yK1<J!u[&7!zw$LO3Q8w!';Z,!uXZ!tT@<H!vz$!u6'!#m#_!sr&!wn%!u9$M!s}+!$oa8<O6!uO^<I!$%1C!tE9=O6!u@BMQ1tQ<!%bb-!#qnY!#pPE!vO&C!&bk$2S<N!#pRG<N!%M53!'GN&O3S<O!#rh+<P!|&~!|&3<O!{w4Q!{wI!{q&1Q25O3!|&4O!#sg$<RQ<N!{zO!w]c;O2S<S!wXIS!yL$!w@,!{>[Q!#3H[OQ1vO3S<TQ<S!vDe!'L:<>O6S<U!uXF!u6?8w!yA0!#4&_77!#z'+3{Q76O3S<V!w}H!s[%<V!$BM'!$B^'!#86$:OO2!%Vt/S<W!'Kg0!#zJU=i2Z4__x!#hc$Zi2[4__x6!s4$[i2\4__x7!s4$\i2]4__x8!s4$]i2^4__x!$~3$^i2_5__x1!#E,$_!s+$!$~N&B!'L@<!s%52h!#Mo$Q12f9!#HH0Q;^!&'6'S<X!#P6$f4!#Rj'f;!#{G$!#PB&Q11f9!#Qh,f:!sH$=!s|'!t4&!&7S$f?Q11f<f;O!#Q}'!#L7+!$V`$f:!#NU&:V!tW-Y!#Wu&Bf8Q1!'53'Q2R!#AB$Zf<!tb/!sz'!#^B$f!#^A&Q!sn'f:!sf,8O2S<[f=!sf7<O2S<\fD!&^N&f<Q12O!$Ww'Bf:!#RZ$<]Q1Bf;!s3&^!#Rg'<^!$#p-BQ<]!#Rl'!w;/!s+V!$#26!'OF$Z!s+$[!s+$\!s+$]!s+$^!s+$_!$#\$!s+$!'Oj+2q!ug&_!u1$f_!x@$fRf_Q2cf{p+01Cp,2hbfQp,1Sf|p+01Df8fWfcfdfFp+01BfEp+01I!%+N$p,3HSaO!$=L'212@!s+$!$je$B!s+$C!s+$D!s+$E!s+$F!s+$!s\%H!s+$I!s+$J!s+$!$hD$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$Ri2`!'Ma%6!}X%`!s+$5i2a2H!%wR$ai2b3H1!}q%bi2c3H1!%-T$ci2d3H2!sM%di2e3H3!s@%ei2f3H!'R@%fi2g3H4!}~%gi2h3H4!~A%h!$'$Bi2i2r!sy%ii2j2q!s2%ji2k3H!'Ri%ki2l3H!'S0%li2m3H!'SO%m!tM'n3H4!sx%ni2o2r!u$%oi2p2q!s2%pi2q3H3!'P]$qi2r3H3!$,$$ri2s3H3!'QC$s!uT't3H3!s`%ti2u2r!tY%ui2v2q!s2%vi2w3H3!s3%wi2x3H3!tr%xi2y3H3!tr%yi2z3H3!vH%zi2{3H3!ty%{i2|2r!sY%|i2}2q!s2%}i2~3H2!ty%~i303H2!ty$30i313H2!ty$!sx&di323H2!s`$32i332r!tF$33i342q!s2%4i353H!#7C$35i363H!#7V$36i373H1!sx%!uy%ci383H1!us$38i392r!s_%9i3:2q!s2%:i3;3H1!us$3;i3<3H1!tR%<i3=3H1!tG%=!sx$bi3>3H1!t@%>i3?2r!s2%?i3@2q!s2%@i3A2H!u^%Ai3B2H!tc%Bi3C2H!y,$3!|6%ai3D2H!tI%Di3E1r!s1$Ei3F1q!s1$Fi3G2H!t^%Gi3H2H!t]%Hi3I2H!u8%!|^%!xQ%6O:!$U+'!$-b~!$-b\B!$_?N<_!&p98O2S<`eQ!s&'4mQ::Q:<Q:>Q:KQ!$%W&!uJ%1!'&a,3!+S{'S<aQ!&no$6^p,3FpF!&Ua&^O2S<b!$%J?!#YA$c!$%En!%N`'!$%E;<c!$%EW<d!#ft9!v<%6[!#:y'6[!uO$!$Y''<aO2S<!%tKO!#H|Vv!$XE55S!#^5$!$XEN<fQ8n!#D0-!st+<a!st%g!#IP,!$XQE!&{P+5SO2S<h!#>C+h!vH'f!t+%S<i!#>@%!$XM+!&{VY!}l><_!$XU$<j!&gu-O2S<keQ!s&'!{r,?Q:J!$WR/!$3/;3i!$3&+!|L-!&:r%XQ3iQ6x!|4$S!|4'x!%k8$!|1=|O2S<l!|1o9k!|1Dl!|1W!|-86MQ14Q9i!'']g!''0B!$Y`$!''0R6P!}o'O!$X4$!'&rk!$Y\&!zJBW!#7@+!yX%S<meQ!s&'!zG,@Q:I!#7;1<aQ!&_<$!#6|'<bQ!#4YA!$fS+Q75!}7%!#4L~!#4L,!$eUO9!#46+!#3x\!#pi$n!#3x+n!ug&!#3n~!t8%j!&X'-O2S<oeQ!s&'!xB,AQ:H!xB6F!xBSF!xB,F!xB~!xB5!#9h2!#8r%p!#9hNp!xXf5aO2S<q!xX,q!xX~!xX3!&NC,O2S<reQ!s&'!xX,BQ:G!xX+Q:NQ:OQ!$cR$7!$8I%<sQ2UO!'O{'Q!$DU+:QQ:SQ:UQ:YQ:[Q:\Q:^Q:`Q:bQ:cQ:eQ!$>l4!s{&!$5S+7!$;h,<s!$5S$!tH+t!#U:,:Z!sc+!$5M-<tO2Q11Q<t!$5M/Q:]!t:,!$5G,!sU%4Q<t!$&{/Q:a!sU,!$4q&<s!$&t,Q:d!sH6tQ7!$;P'!sV$!s:$10Q:}Q;0Q;1Q;3Q;4Q;5Q;6Q;7Q;8Q!$8c2gQ:iQ:jQ:kQ:lQ:mQ:nQ:oQ:pQ!$?J2rQ:tQ:uQ:vQ:wQ:xQ:yQ:zQ:{Q!$<s1;:Q;<Q;=Q;>Q;?Q;@Q;AQ;BQ;CQ!$701;EQ;HQ;IQ;JQ;KQ;LQ;MQ;NQ;OQ!$3v1;QQ;TQ;UQ;VQ;WQ;XQ;YQ;ZQ;[Q!$1+1;]Q;`Q;aQ;cQ;dQ;eQ;fQ;gQ;hQ!$-/Kk!#Z9%uQ;j!|K+;j!$,}'<u!$,}3Q;nQ;oQ;pQ;rQ;tQ;ufY!$'$'!$'g&!#\F%;xQ!$'G$!$+8%!$'=&!$+S&{Q;|fy!$'f1!z$%f!z#'!$'=;;}Q;~Q<0Q<1Q<2Q<3Q<4Q!$$ma<6Q<7Q<8Q!$#a,!#anD!s%%!$#jA3!#5q$vQ!$#C0!$#&24O2S<w!#}b2!ss24~O2S<x!$#5+!$#R&49Q!$#-+O!$#2=v!s/'x!s/'!#~a'w!$#;'!$%;5n!&Xw%!sZ%w!sc3<B!sU39vO3!tb0!t`'!$#/N<Ef6Q<F!#~{9!sJ&Gf<!sC-5!#}X-!#~q7<Df<!#~4%;O2!#~d1<!sQ0!#~j&!sV'<!sV$<!#~c0!#~a~!#~aS5QO2S<!$jQ'<z!#~\]!#}ce5`O2!#}`~!#}`'y!#}`m!sr$<L!sr'<U!#}=^z!tZC!#sk9?!#}=CL!tu$y!#qR,!#x^~!{u$YO2S<{!#CkG<{!#x^~!#x^4!z=%!#|5'4BO3Q<S!#|:-<RQ<{!zFN!#~x[!#zaV<T!#}qQ!wB@S!$wO9:O2S<|!$wO3!t;`!#4+$<|!srK!{lP@!{lD|Q!$wa0!tNZ!#~+<A!+Hg/!#{D6!#{JX!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_i3J5__x11pB013Ji3K!s5$!sz$3K!sJ$!#{7/i3L4__p4!sF$L!#@XS!#{N-;!#{N1!#{B6=!#{B4;!#{B-<!sH$?!#{B1<!sF$fAQ11f>f=O!#{B/<\!s_$!#z?2!tB$Bf8!$y#$<!#E{%Zf>!#zD0!$Kh&!#z}7<[f?!sU-!s@%>!${%%=!${%3!t|&>!t|%HQ14f?!+#_,8_fJ!#{M'?!#{M1=!#H,%}Q1Bf>!s3&~!#Q\+~!#{M1}!#{Mj!s+5!#{__3J!s+$K!s8$!#{k/!s>$L!#{q$4L!#I8%`!uX$f!%F7$fSf`Q2cp+01Dp+01Kf}!%q|%2hbfRp,1Sp+01Ep+01Lf8fXfdfe!#|%$J!#|%$Qp+01Xp+01c!$}W&!#|9,M!#T}&!#|9~!#|96!s+$!#|,%!s+$!,5@$b!s+$c!s+$d!s+$z!s+$!,8N$gi3M3H5!~#%Mi3N3H50!s3$N!#{bC3O2r!#u[$Oi3P2q!s2%Pi3Q3H!+NK$3Qi3R3H!+Nj$3Ri3S3H!+O1$3S!tM%!s+$!,7u$i!s+$j!s+$k!s+$l!s+$m!t}-n!s+$o!s+$!,:M$q!s+$r!s+$!#{d%!s+$!,:\$u!s+$v!s+$w!s+$x!s+$y!s+$!v#%{!s+$|!s+$}!s+$~pB21!#{L$!#ze&!s2$!#zX%!s+$!#x-$!#y|$!#xL$!#z=%!s2$!ug%!uz%:!s+$;!s+$<!s+$!#ym%!s2$>!s+$?!s+$!yE$3!yE$3!yE$!#yH&!s2$!yK$3!yK$3!yK$3!yK$3!yK$!#x~3!#fdA!&yW6O2S=0eQ!s&'!#[s+CQ:F!#aM5Q!#aMRQ!#3p'7Q!#aM~!#aMClO2O3S=1!#aMM=1!#aMflO2S=2!u}+=2!#aM~!#aM2l!#aM-=3eQ!s&'!xX,DQ:E!%?</!%#m<R!#sd=7[Q1RQ7b!#sd/7b!#sdA1LO2S=4!#sdn!+m@'!#sd;=4!#sdk!'1y%7!#|k%9r!'1y;!#Z<445!#Wo%XQ<C!#Xs9!$Zy+5O!'2?%4g!#W`9!%AID!%@SD!%?~D!%?5-!#q>\!%>]H!%>O$!'2a1!%>Ma:0Q:1Q!%=i$14f3Q1BQ4Jf!|-$!#tF+=5!%;=%Bf3!'2[:!#@c<!%=P5<fG!&2R%7!~CX!%=M&!#82A!&rP1O2S=6eQ!s&'7j!~S%!&qt4g01aJS=7!t'&<_Q!%4]$:=Q:LO3S=8O3S=9eQ=9!~9$f!%4R$=:Q=8!#EQ$=:g01bPS=;Q1Ag01cWS=<Q5CQ2<Q3WQ2;Q5L!s/&!s8/1dQ2;!$2b&S==Q3WQ61Q8EO1g01dkS=>!'zB'1S=?!sF-Q=>Q5WO1!s93Z!s95]!s95c!s92!t$4n!sZ5qO1Q1d!s9'!$4h4S=@g01f0S=!$3t017!,6E,!,N^17Q!+Ek/=B!s3,!s;,CQ8HQ9Dg01g<S=D!#3S&!$7S~!$7S0C!$7S@O2Q:7O5O7Q!y?%EdQ=Eg01g\p,2fxQ1AQ!x{%==Q=@!uC%Q:7!&kw%!u?~!u?4D!u?AS=FQ4u!$9m$Q=CQ64Q=CO1S=Gp!+>1$hgS=Hg01j:!zU$!+CG6!s2%!x79IO1S=JQ3WQ8EQ4{!#ve$!s4,!%<O&!s9-R!s4/3h!s40i!s40o!s40p!s40q!s4/4|!s4+5O!s/'h!s/'q!s/'fQ5gQ1Lg01kCg01lKS=KQ8AQ8?O3S=L!+Dm$2QO1!#:U$!t&%52!t8/53!s404!s405!s406!s4'g01m7Q4Q!+F'$n?Q8BQ8?!+F'%S!v|$8!vk%MO1!#;z&8EQ5H!s/']!s}-:!t30;!s40<!u},n!s/&8@!sF-?!sF,eQ=L!#8`$!sE,A!ss0B!s40C!s40D!#3>$8E!|N<!s$LS=NQ1dg01oGS=OO1Q1PQ5!xZ&!&%e116Q3_O1!&#B'!&%Y716Q3`O1S=P!&%a73a!se,!&%P616Q3^O1S=Q!sN,!&%G6!t,8bQ!s]-!&%G-!st/B!sF31Q!td/!s=,!$$B%!sB8R!s=83h!s=9i!s=9o!s=9p!s=9q!s=84|!s=9}!s=9~!s=850!s=9!us952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=%!&1S:!s$c!t>$IQ9K!s/'O!s/'R!s/'V!s/'YQ1dQ9I!#4S-Q1d!%Yl%9I!#E+$!sH%Q3WQ8DQ::Q8EO2S=RQ8G!s4%Q:DQ5q!u_%!s=0CQ5n!s=6B!+VZ+!sB4AQ5c!s=6@Q5]!s=6?Q5Z!s=6>Q5W!s=6=!tF-1dQ=R!#7B59S=SQ7m!#G;%2:Q8Dg020MS=TQ1f!'8T$2S=UQ8GQ!s9,Q!s[$O4S=V!#GA%Ug021V!#A<+2<!#A?%=AQ!#Cb&Q!#C]$=F!#B&%S=WQ!'9`&8Q=VO3dQ2=Q2:Q7oQ=GO2f6f5f4f3f2Q4PQ=:Q=8!s+$!#I:&!$U1~!$U1AEQ!$U1M=Xf0O3i3T1lpB013Tf1Q=;!vK7WO7f0O6ONQ5}g022WQ7rQ7oO2S=YQ=YQ13g023CS=ZQ=Xg024HQ=SO1S=[f0!#j1$5~Q7rO1S=\Q!,v;%25LS=]f0g026Sg027[Q8Hg028cO2Q=!%99$5LO3S=^Q!'9d&f2!&w}$!w#$f!xq$_O3S=`!#O{+3ES=a!t_%9fS=b!%cN&=XQ=SO4g02:jS=!%dZ$3RNGg02<2S=dp,2fx!w~$!#EH$Q=HO5S=eQ!sA&f!'6$&!uW$=3!uW&fO2O1g02>5S=gQ=X!#F'$2?<!sF&hO3!sp$O4!#R$$i3U1R!w4$UO2Q5}Q!v_'Q=Z!yO~!yODF!yOPiQ!xH,!w4$Q!w/-i!w/$Q!w&-Q!ve7iQ!v[%Q=gQ=i!sa%!vL3!vG%!vE1!s}>!#I[$j!x,+O4S=kQ!'@<,f0!'Aa,|O1S=l!'@:$=mO2S=nQ64fGO!'C]1!s[/5PO1S=o!s[&pO2!#U[%3JQ2t!'6V&LO2S=qO!,eY$O1S=r!sw483!sa%2PQ2tQ=q!sN%s!sN57!t1&JQ1J!&n<+hbO2S=t!t9&uO1S=v!u'5w!sb%4tO1S=w!uK>kO1S=x!uK&y!th&aO1S=zO3Q!}i'Q=]f!zU$=\!vd-EO1S={!sb&|!sE&=m!s/'p!s/&87!s`'w!sA'y!sA'3Q1dQ=\O1S=}O3S=~!z8/S>0!~g'>1Q!~H0F!y;%O2O2S>!|l&V2R'!yL$VO2f0!|i~!|iMH!|iO>3!|i>>3!|iH>3!|i->3!|i9!v6~!v6JI!v6P4Q=[f!}P&=\Q!#8c-3f1O2Q=_!#}l&!#8U$!vY24!vY@1!vY'4!vY/4!vY7!#4<0!#3e,!#3E$KO1O3Q>!#4m+!zG&!w1~!w1EK!w1NQ=[f3!w-86!w-F!u[~!u[CL!yfP5!x~@!'L_&>5!x~/5!x~8!vG57!vG~!vGfM!vGP6!vG@5!vG'6!vG/6!vG5!|EBO!|E:!vw19!vw~!vwfP!vwP7!vw@!'SS&>7!vw/7!vw6!ut~!utPQ!utP8!ut@9!ut'8!ut/8!ut3!ykBS!yk:!vL~!vLLS!#79O!vI><Q!']b~!']bGT!xhP9!xA/9!xA4!u]:=Q!#IO0>:!'|N'!sX<!v7~!v7IU!v7P;Q=J!v7+;!uc$1dQ=!#5q$!v<A>!v<1!#5t$ef0O1Q>:g02@?S><Q5~!s8$5~!'y2$!|;$5~f2O!+lh$!s6$10g02@]S>=f3f2O2Q!s/$!+th$>>!t#%!sN%Q>=!#T>%!s/$0O!'w@%5~f3O1!sA$!#7M%S>?Q>>!sB&4O1!t$$!sB&g02AGf2!tO%f0!$+4/!s-%0i3W2b!}w%Wi3X2b!$;G$X!xm$WS>@Q!uR4>!$?B$W!s+$XpB1!sO$Af0Q3yQ7qQ3yQ=C!#K{$>BQ=G!$/\%=C!+vc'>=Q3yQ>B!uU$!sV$GO2O3d!,Bw%6S>C!#:6&!su,g02AkS>D!s7%O2dO3Q=GO3S>EQ4P!#\-$!s+$!x4/!#Vy+f0!x2+S>F!xK+@!xK1i3Y1b!ux$Yf1Q>Bf0O6!sx;Q>B!sy-!sA+f?!sy1Q>@Q!v<2I!v<&HQ=j!v<'I!v<3H!v<,j!v<2I!v<1IQ7tQ!v7&I!v7&jO3S>J!v7'j!v73!t}-B!v8-O4!ur,H!ur4!s[-AQ>H!uZ/7]!#8z>[!#8z3fBQ7`!}#;B!v_2!#Sa-BQ=mO2Q64fZO1O3S>K!sE3pO2Q=rO3S>L!sA283O2Q=sO3S>M!sA37O2Q=vO3S>N!sA27wO2Q=wO3S>O!t:3yO2Q=zO3S>PQ=\Q>1!sD,D!#B,6FS>QO2S>RO2S>SO2S>TO2S>UO2S>VO2Q>CQ>EQ2NQ7oQ>B!w{4!zu,D!#4B2013YQ>IQ>J!se'H!xb>E!xb72Q=j!,TG,=G!s3-7`Q>KQ>Vg02BNS>W!v<,qQ7rQ=l!zA&!s2$!zA$S>XQ=\eS>YO2S>Z!#8~~!#8~HZ!#8~O[g02BlS>\Q=NQ>YO!$3D$!z5%f>Q>YO1!#i+%!zI&2!,P-$7oQ!uc$!z]%!}6&!{i%Q7o!sH%f0Q64f\O!%pD$13Y!sp,[O!#eZ$fC!{N$f0O6i3Z1!$G0$Z!wM$LQ>UQ!wH5o!wH-o!wH&]!wH%^O2S>_!#C|&[Q!uK&^!uK+!#_L$g02D0Q=K!w9&!wT$O3S>`Q!#_W->af>Q>^!uu+>a!uq/_Q>a!um+>a!ui/=r!ue+!&B}%!+AX&!uq$!tR%f0!t;/!sZ+!,_?$7oQ=rO2Q>`g02E6!tv/!$?m5]f!&`s_!'],,!sH:!-RR,!$^r:dQ8tO!+HqEQ10Q8uQ15Q13Q8zQ11f!&R}9!']t0!#>%$!$C:g!'v-,!'0c$!v]a!v0>m!$lmD2dQ8{O!&qCKeQ!'kC$3Q15Q8}!vS-!+^w'!'Y|&!'aEWS>bO6!}L&p!}L%!}G-MQ>T!}G582!}G,82!}G&c!}G%dO2S>e!}G4d!}G,2PQ!}-&O1S>ff>Q>d!}%,f!}%/eQ>f!}%,f!}%0s!}%A2P!|~&O1!sR+!|y,s!|y$Q!ur,83!ur4NQ>S!ur66!ur-6!ur&g!ur%hO2S>i!ur4h!ur+g02FDQ4QQ1BQ=tQ=MO2S>jO2S>kO1S>lf>Q>h!v&,l!v&/iQ>l!v&,l!v&0v!v&'g02GLQ10!u{&64Q>kQ=u!$N[&o!#HV%64!'&['>j!vU&10f0Q=u!vH'!|W5!#CH%j!sK$!|P0!|S5!+Vy-!$S}D!,qI'3{O3S>m!$Tp%=!&`<$>nQ4\!sJ&>mQ1z!$mQ,!$J5D!to&!$fG+Jf!-vw$>o!t/$Q1JQ>oQ1L!$et%!$IT'!|j+4b!'_j$!|kTQ>kg02GiQ>j!%/4:4SQ3\O1S>pQ>jO2Q11!wW$6!s<&qO!$Ph7!'k$,!+[&D!$NrV!w]%3{!'jQ5!'dB/!$oMQ|!'k71!$P\V!y0$>pO2Q23Q>n!$PdG>n!'[5+!vr$!$Pl-!$PjK!$Pd-3Q8yQ!'fR$3Q8zf3!#7I%4Q>p!y|&2!s;$!~A%r!xI&r!tM%!#;?5pB!+\C/!-6t'!#w`&!'k1'!+\IV2O6O8!#5>%7!#5>3OQ>R!#5>47v!#5>+7v!#5>%s!#5>$tO2S>u!#5>3!&0<$1Q=wf>Q>t!#4v'=wO2S>v!#4y+uQ=w!#4y'=w!#4y/w!#7}'>v!u%%7w!u%4PQ>Q!#DV5x!#DV,x!u%&w!u%%xO2S>y!u%4x!u%'zf>Q>x!u%,zO2S>z!u%,yQ=z!u%,z!u%0z!u%,z!#<8%y!u%0=\Q>1f<f1g02I5f1Q!#zh%!#{=E!#{4'7wQ!#{#0Q>0Q2=f0O5O2i3[2Hq!tS$[!s+$FO!'O#1i3\3Hms!t_$\!y,$6!s2/i3]4__r!$iN$]!si$\i3^4Hinv!s4$^!y{'11!y{50!sh$_3Hfr!sS$_!sSE`2H!$-M$`!sRC!sL$V!{J+!sL-12T000i3a1e!u-$ai3b5Hacc!u]%bi3c4Hac!uK%ci3d4Hsok!s4$di3e3Hf!$kd$ei3f3Hv!s3%fi3g5Hpin!sk%gi3h4Hsc!$m>$hi3i3Hs!sx%ii3j2A!$kq$ji3k2RL!s2$!t0%k!$,T<!#Y],64g02J@O1!#Qi'!#Q~'0!sC%KT!sC-!#V/10Q>X!#V/$:O!$,S4>]!#V+%!s>3c!#V%%!s>3g!#U~%!s>3s!#U{%!s>3w!#Ux%Q!$'p<={!}I-{!#Z^$!sF%>X!s/']!s/'g!s/'s!s/'!$'z&>cQ=}!#R41!$'c$!$'`;!#Z-+O2ei3l2Du!w^$li3m2Dp!s2$mi3n4R!$rQ&n!s+%i3o4R1!%q@$3o!s+%i3p4Clen!sw$pi3q4H!s4'qi3r4Hpos!s4$ri3s3!sA'so").
Qed.
End S16.
End FXG.
