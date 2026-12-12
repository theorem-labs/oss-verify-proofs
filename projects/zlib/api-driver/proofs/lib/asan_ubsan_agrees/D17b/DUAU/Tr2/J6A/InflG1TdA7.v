










From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflG1TdA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflG1TdA7 () := KReplay.lz_vm "#$HnC;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr27LayoutA8amem_rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C<!u[h3J6A;InflA_Tab1aBia_shadow_of_rangeC56Stdlib6ZArith6BinInt1Z3add!sC<>pow_pos_nonneg!sN<2lt!vv@1!s`>!ti>powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_div!sP&!uZC3div!stCmod!stJ6modulo!uU83and00K!sA72eq01!s[29Datatypes:comparison!v<>7!sL%eI!wx?!tM3!t3,4list01I!v%5:ZM!s1';!tB%!{9$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!#3O=N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_sou!yW?bool!},?!sF$1I!~t;0!tZA=!tZ0!sR6!|a&4find!#<jjShadowA3SHB!syr9!#:}'C!v/76eq_ind!#<MjD6A9!tG%Sym=!#<H+divK!#7g;!#;:<7div_pos!~GF3!#5q?!t1=Bdiv_lt_upper_bound!t<F6!{{E5!z?9or!#9g=3mulC9!wQZ2E16MemRel4cell!xAn6Segs6a8s6a_segs!}1<3nat!#4$=!sE$!wQ=3sub!vvE4!#4eH!t5=:mod_uniqueK!wi;1!wL_:SymEx2Expr6szwrap!}188!}1%_r!sD83not!zGF7!y|85False!#5z-!#@G53!sD,5Lists7ListDef6Forall02I!zI_!u{%8sidecond00C!stgc_denot!sr_9!sr%Tac3mkEC!zk<app!#CaA2!tUi6NoVals!ssi2F0!v;jF0'K!xoo5K!|bi4e!#Aw$!sto:!stp1!vVp1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX'!#AR?!vZq;!stp<!#;Fe<cell_read_at!#Pg<of_n!sF>9mod_small!#D35;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#9T8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#>^?0!#I/9x00I45stdpp9bitvector;definitions2bv!#SG=!#Ld&0C8!yvZ8PropExec3rdn!#>^i2zw!spked!#OXC1C!#3P9?!s<26BvBase=bytes_le_to_Z!#JBw6sh0_r!#_><7add_0_r!#@:B1!#?De9scs!#?En=!tj%_o!~x%!z6d4getrK!{jD1!#FT7!#a@$1!uPi7pins_ok!#TR<prod00I!#8hn!#UH=!t<$1!#Oh?3!|vkvv!vbi8vb_go!#C~k8f!sup7rg!su$!#Iye6region00K!srm!~Mg7flat_ok!#Ix<snd!t6f6sok!t5@fst!#7?J>Riscv!sE+8store_ok!#@s<to_na!#5#i>symex_!tC'!#=?2Peano2l!#n-54Znat5Nat2Z6inj_leC!#4u?;bv_unsigned!#?9A7!#B[%!|Tj!{]&!|T]4LibA5ExecF6acc_in!sqg<rng_acc_litZ!#^m@mo!#<<<=mod_pos!#]~$!sMAneg!sM25!#Cz$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#7I5!#or:3!#[-C5Psatz!#_r7!sO84!#\K=3Pol!#lME!sp&2!u>N!sRO!tOL5!sOK7!{~_7!{~%F7accs_ok!srg8run_accs!#}hm:InflG1TdA16itdP_C!~li4RVal!sqi;entry_state!#8X;6length!w,g<symexF!#pY$!#g1t7s6a_rom!#=ie9sym!v6%!#Y-`!#D^36!stp@!#Y|F5aluop07!#Alfs!yH$!#Alh!sr&1I!wup!#fPf3runC!vx@7Prelude5bvmap!#C~freg!#4|b!vw+_reg!#HAi6reg!#>m^!#I60changed!stjsr_pins!vQf5sr_i!#G}ginv_ok!{9\!#B<,7mstepsF!#[cf4mkst!uUf4s_pc!snf9mem!#W{d!x'+_log!vC\7CatExec6wbytes!#\|RZ_to_le_!sc%!#F;:4la!#FY=6shiftr!$78=N00!#Kc@5bv_eq!sJA4BvWfK!#cO:1!#x^;tra!|th6sr_ge!xa`!#;H-zalu!vq<?!vq%_!$'2$w2!w`=on!w~>9land_!sI$!u+[3J6S7InflMem>zalu_srl!#l1%!#EDw5itd_D!t&n9InflCtx6a8pca_disp".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.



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
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn.
Local Ltac sfo_vb_e := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sfo_sok_r := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.

Local Ltac zbase e :=
  lazymatch e with
  | ?x + _ => zbase x
  | ?x - _ => zbase x
  | ?x / _ => zbase x
  | _ => e
  end.
Local Ltac clear_divs_except H :=
  repeat match goal with
         | H' : context [_ / 2 ^ 3] |- _ => tryif constr_eq H' H then fail else clear H'
         end.
Local Ltac acc_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?a, ?n) =>
      let ba := zbase a in
      match goal with
      | H : rng RNG ?lo ?len |- _ =>
          let bl := zbase lo in
          constr_eq ba bl;
          lazymatch a with
          | _ / 2 ^ 3 + _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia
                | clear_divs_except H; Z.div_mod_to_equations; lia]
          | _ =>
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ RNG lo len _ n);
                [exact H | reflexivity | clear_divs_except H; lia | clear_divs_except H; lia]
          end
      end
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

Section W.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S ZP hold bits last : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8).
  Hypothesis H5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hlast : 2 ^ 31 <= last < 2 ^ 32.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis C336 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 336) 8 (S + 12).
  Hypothesis C488 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 488) 8 16209.
  Hypothesis C504 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 8)).
  Hypothesis C12 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 12) 4 last.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 12) ltac:(lia)) as R12;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in R8, R12;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in R8, R12;
    pose proof AmS as AmS2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmF as AmF2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmF2;
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D12 : 0 <= (S + 12) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (C504' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 504) 8 ((S + 8) / 2 ^ 3 + 2147450880))
      by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div; exact C504).

  Lemma itd_lastn :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflG1TdA1.itd_D) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_disp) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 16206)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land bits (-8)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr hold (Z.land bits 7))
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 10; 11; 12; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflG1TdA7 ()) [] "#0hJp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p,3AmSg0000S10p,1Sg001HS11g001fS12Q!s%$g002KS13Q!s7'!s%-3Q13g0030S14O1O1S15O1S16O1!s$,S17!s1,8O2S19g003US1:g005?S1;p,1SQ11!t#-!st&<O1S1=O1S1>O2S1?g005\S1@!sS'!sM&A!s6$3!s6+BO2S1Cg006DS1Dg006`S1EQ1AO2S1Fg007>S1GQ1EQ!sQ%HQ1DQ1Eg007ZS1IQ1A!s?&JO2S1KpB1!vC$L!s/'MQ!sd&!sw$Ng0087S1Og008SS1P!sf%f1O3pB0000i202HapB0120S1QQ1NQ1O!si'!t1$R!t$%pB1!sI$SQ1@Q!uL&!w+&Q!vx%TO1S1UO1S1VO1S1WO2S1XQ1F!st'WO2!uB%Q!u=&!sH$YO2!u1'Z!s/'[!tU'!t}%W!t},!tw'\!tw1!sk+!tt']g0097S1^!x,%!u?$_!sT%p,1SO2S1`Q1R!s8%g009hS1a!sR-b!sw-!ta$c!um12Q!xi%dO1S1eO1S1fO2S1g!ue-f!ue3!sH$h!ue,i!s/'j!ue1f!ue5k!ue1h!ue3l!tl-3!s%-!zE,mO1S1nO1S1oO1S1pO1S1qO2S1r!u%-q!u%3!sH$s!u%,t!s/'u!u%1q!u%5v!u%1s!u%3w!u%4!}P$S1xO1S1yO2S1z!ti-y!ti3!sH${!ti,|!s/'}!ti1y!ti5~!ti1{!ti220g00:ES21!~Z+dO1S22O2S23Q1`!s_&22O2!yW+;6S24!sV$!sN%5O2S26!yZ027!ui-UO1S28O2S29!u\,28!u\2!sH%:!u\+2;!s/'<!u\028!u\42=!u\0!sk,!u\'>!{81eO1S2?O1S2@O2S2A!td-@!td3!sH$BO2S2C!t^'D!s/'E!tg1@!tg5F!tg1B!tg3GQ21p,2ZPQ1>O2S2H!}n'2ZP!w8'!sA$!sh'4!sT/IO2S2J!w?1Kp,2Hbg00;VS2L!su'4bitsO2S2MQ1D!s5&!uR&NO2S2OQ2LQ2MQ2NQ!s['Q1?O2S2P!v,$?Q1YO!x[$Qf0!sO%p,2HhQ!t1-holdO2S2R!t1%hold!uh$S2SO2S2T!t1$RQ2SQ!sk%RQ2Sf<g00<1S2Ug00<KS2Vg00=1S2W!tP$AO!z6$FeS2XO1S2YQ2Df?Q!s3%ZQ2;fC!s3&[Q1|fF!s3&\Q1tfI!s3&]Q1ifM!s3&^Q1ZfP!s3&_Q1Lg00=RS2`g00>0S2ag00>PS2bO1g00?<S2cQ!s3'\S2dQ2`f1O2S2eg00@:S2fQ2`!sE$@XS2gg00A<S2h!s;'AgS2ig00BFS2jQ2jg00BfS2kg00CFS2lQ!sQ&Q2iQ!sG$Q!sB%jS2m!sB:DNS2nQ!u#$E9S2oQ2`Q1EO2S2pg00E\S2qg00FCS2r!sA$4O2S2sO4g00FfS2tO7S2uQ!t,9Q!t$$Q2sQ!sk$GFS2v!s7$!t4%AO2S2wg00GiS2xQ1pO1O3S2yO4Q!s~%zO7S2{g00HGS2|Q2jO1Q!u[9!tOBpg00HiS2}g00IPS2~!te'!tW%>O2S30O3S31!tJ'32!syA31Q2qQ!uE&wQ2xQ1V!u5$33!si&O7O8g00J3!sl,kO2S34g00JUf0f2Q!zd$KGS35g00KgS36O2S37g00LGS38Q!s>$Laf0f2O2Q36O3dg00MM!wj%f1O3O4S39i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124!u7$L!#4R$f0O2S3:Q1Df0Q1sO2S3;O2S3<!}{-;f1!vO&=O2S3>Q1DQ3=!~,&!#4;,4f0p,1Sp,2HSO2S3?i257__arith!tV$5i268__sat521!s8$6i27!s8&19!s8$7i28!s8'6!s8$8i29!s8'4!s8$9i2:!s8'2!s8$:i2;!s8&0!sn%;i2<!s8'7!s8$<i2=2H2!uz$=i2>2H!v-%>f1f0O2n20010!s#$12!s/&i2?1a!sc$?i2@2H!#7;$@i2A1H!s1$A!sb=!s]'B!tT'5!s8$Bi2C!s8'!uV%C!tl'D!s>'8!s8$D!u>'E!ub'!sz%Ei2F!s8'!vd%F!uz'G!s>'3!s8$G!vL'H!s>'!tR%H!s+$8i2I!s>'!v@%Ii2J!s8'!tR%J!s+$7i2K!w~'!tR%K!s+$6O2!y=%g00MlS3@g00O?S3AQ1?O1S3B!#;P$3B!#?l&!#D<'TO1S3CO1S3DO1S3EO2S3F!#7P$:Q!#Jd3!#J,&O1S3GO1S3HO2S3I!#=$%!sd%J!#<p+3E!#<p'3F!#>K'3!#Is&3L!#<b/3E!#<b33M!#<b/!sk,!#<b%3NQ1CQ1MQ1QQ1SQ1XQ1[Q1\Q1]Q1_Q1cQ1gQ1jQ1kQ1lQ1rQ1uQ1vQ1wQ1zQ1}Q1~Q20Q23Q27Q29Q2<Q2=Q2>Q2AQ2EQ2FQ2GQ2HQ!#<v%Q!#<H73IO2S3O!v}$I!#<H&3P!#<H1!#;w,!sB%!#<&$YQ2DQ2ZQ2;Q2[Q1|Q2\Q1tQ2]Q1iQ2^Q1ZQ2_Q1LfSQ2XO1Q3KQ2`Q2aQ2bO1Q!#:n%Q2eQ!#:Z%Q2g!#668{Q!#7j`Q2}Q!#7`1!xj%QO3S3R!#7`'S!#7`ARQ2qQ!#7M/Q34Q3!#30$!|R%!#3N$3!#5x+!#5Y3!tH%TO2S3U!w>$T!#5Y5Q3?!so$5i2L!|A'!}C%L!|A%!|_%!}7%!}U%!s+$:!s+$;!s+$<!#4Q$!#4KB!sR$?!#4@$!#4;H!s+$B!s+$!#3{%!s+$D!tJ-E!s+$F!tb-G!tt-!#3?%!s+$I!s+$!#3#%!s+$!~s&i2M!up'!vs%M!s+$L!#33&Q3@Q3AQ3IO1S3V!#3%%V!|t$O2g00PXS3W!wH$B!#:H&GQ3@f0!sQ$f0!sP&i2N1z!un$NS3Xf1Q1;Q1aQ1?!#QJ$3Y!#W,0!s%G3!s%CUO1S3Z!#Xa-!s$GS3[!s,%\O2S3]g00Q4S3^!#5{%_O6!v6-]!v-&]!u\$S3`O2Q!v+&VQ!u]-3I!u]&aQ!s}%bQ3^!vr$!su0b!su&b!su&cO2!#[s$Q19!s/$FQ10p,2FA!vL73Q1=!uA3d!wj$RWS3e!#49&YO2S3f!t6$Y!#883n!s]%gO1S3hO2S3iO2S3jg00S2S3k!wv%!#6M/3JQ3LQ3MQ3N!#6MpQ1^!vV,lQ3O!#Wy'Q3aO2S3m!#Lv/3nQ1^!yf,oQ2PQ1RQ3f!sL1p!#7L5!#7-=2!#7-'f>!#Jc$3qQ2DfA!s3&rQ2;fE!s3&sQ1|fH!s3&tQ1tfK!s3&uQ1ifO!s3&vQ3KfR!s3&wQ1Lp-0!#7XY!#7M9ug00SSS3x!sE7f3O6S3yO7S3z!#8?'32!#6cBi2O4__p!#Bc$O!u%'LQ3:f1O2S3{Q3>!#6Y-!s+$Of0Q1D!#>^$sO2S3|!#EI+3S3}!t/$5S3~!#3z$!#4@$!#4X,!#6r-!#5<$;!#6l~!#6l~!#6l$!s+$!#6`%!|U~!|U/3lQ3nQ3oQ!{b71K!{b=!sB%!#?u$qQ2DQ!{T$Q!{M$Q!{F$Q!{?$Q!{8$Q!{1$!{'3g00T7S40!zD&!{5'!#?-B!#Nw1!#E$'3S4!#Og&!zl;!u,$!s1$5S4!s:%!yn~!yn~!yn\S43O4g00TUS44!#7X%3iQ43!z/=!#Hh$hO2S45!#Hh,h!#Hh+i!#Hh'4!#a/%S47!#Hh0h!#Hh348!#Hh0i!#Hh149!{@1!{^5!{R^-0!#6VZg00UAS4:!#6rN3y!{<B!#Wx18O2S4;O3S4<Q2}!#GT&\O2S4=!#Fw'!t;<!#8#84O6!tSA!t:&y!#H$+7S4>!#Il+!#YFCg00UeS4?!ss$1!}[03gO1O3O3S4@!t,'!#9HA!#9@$i2P4__p!#U?$P!w|+g00VHS4AQ2Lf1!yV$;f0!vU&B!vG$O2Q2Lf2Q1GQ4BQ1sO2O2O2S4C!#X?$g00VbS4D!{d%O2S4E!#Ir0!#:?$!s+$Pf0!t1$!#EXs!s%2!sk72?!#C2%4F!#C='4GO1!s$aS4H!#ri%4IQ1`p,1SfGO!#Z-$!#X$%!s+$!#4A~!#4A,i2Q!#K'&!tR%Qi2R!s8'!t^%RO5O4Q2LQ3fQ3jO2Q3eQ3m!x:$a!x/&JQ3k!#DA$!#4x;45Q47Q48Q49!#<5~!#<523O!#Ty=O!#<5L46Q3wQ3KfU!#DM$4K!#DM^!#Cf-S!}DI!t:&3{Q3U!|;5Q!#C8&!wx%!xJ%!x\-!#<K~!#<K~!#<KM!s+$Q!s+$RS4L!zG~!zGX!#CVj!zG'Q!z@$Q!#B#%!x`~!x`~!x`pMO4Q44!#44%3iQ4M!xqI!#@u~!#@uYQ!#>9KRQ2qQ!#=nQ!#=f1Q!#=-%TQ!#<vA!#:N+H!#:N~!#:N@!s+$!xb&!#:6'mQ4J!#Z~+B!#@3$W?S4Ng00XGS4Op,2MbQ1;!#ZA43ZO1S4P!#=3&QO2S4Rg00YbS4SQ!s%7g00ZAS4T!sW%UO1S4VO1S4WO1S4XO1S4YO1S4!s~$[f0O5!w7$Np,4C504Q3]Q3_O6Q4NQ!tf'4RQ4[Q3]O5!u:%g00Z`S4\!u#$4lastQ2:O2S4]Q1hO2S4^!u_$8!x+$\f0!sD$Q4\!sS'!sK%_O!xe%N!#J|<!{P-!#5m5!#=&{!u/&Q4^!u0&_O3S4`!#5w<!sB%!#5w>fL!#=-%aQ46Q3vQ1i!#5~/!}=B!|s>g00[=S4b!u&$!s+$!#JP+!#Ri-U!#Rd$cO3S4d!sA1e!sA%eO3S4fQ4cO3g00[`S4g!sx'sQ!sD%h!#SJA!}~%!xl/Q!y=$!xr&S4i!xk&j!y&'f0!s8&kO3!#yT+!y>$O!t%%!#>r:!#j{4!#98D1!#98M1!#98~!#98TQ24Q!|o&g00\GS4l!s6%Q11Q14O1Q4^g00\kS4mQ!#o8'4^!#T8$4^!s`$O2S4nQ!#~S%h!sD&G!sD$E!#w=$!}A~!}AV4n!}'>n!#?|C!||Z!#dbP!#S>?cQ2}Q2s!#tp&4o!$/vEQ4e!sV+pO7S4q!#v]e4f!}q'!u#Af!tO0!#vAH!z+%2:f0O2S4r!$,;%!~4$sO2S4t!zN-!~l$1!~\%!sI%u!z`&u!z`&!$,@2!~j$p,5H!~r$2S4v!tN$!~u~!~u~!~utO3!#<,~!#<,]]Q1;Q4D!#4O,O2S4wQ4^O2O3S4x!~8>x!~8{!{a@dQ4g!#<'%!#]?%e!#_[&!u7,yO3Q4fO3!#;ORi!v,$wQ4jO2!#;0~!#;0~!#;0~!#;0,O6O6!vU%g00]EQ1f!vE'2S4z!#Bl%{eQ4{g00^SS4|!w$$_!sW%_1S4}!w<&24f0Q2BO2Q1EO3O!#t1$N!#HW%1;!sZ$BO2S4!xc%!s]&f0!sU1!|nx!|b/!|z/!#;ZE!uT'4~!tv&S50!|[=!sB%!|[+;!|[$D!|[G!#yTr4oQ3yO7S51!#:n&g00_JS52!#:sU!wx%h!#FG/2?O1S53O3S54O3S55!~/$p!#:j&6!#]`O2LQ4rf1O2S5!zL&!yH$\f1Q1hO2!yO%57!wI$g00_nS58!#~p-!#zk5!#Ll,59!#:w23S5!|V%!~do!#Y$~!#Y$~!#Fn&!}V%Q4l!s1%g00`KS5;!#Fn%~Q!#Fi/~!#?/%~!s[$O2S5!$7A$DQ2B!sD&G!|C&!#Fi{!~5]5<!}z><!}z[!}wY!#EHg55!#EHG55Q2qQ54!#EHO!#E%-57!xf%57!xf&!$<V/!#D\~!#D\~!#D\~!#D\t!{]]!#:i%_!#D\%2BQ!~=&O2S5=!}m$O3S5>!|'>>!|'{!#D\?h!#D\254!#D\%!u7+O3Q55!#DYTkQ1;Q5=!v0$k!{:&!#Da~!#Da~!#Da~!#Da24zf0O6i2S1!t8%S!#Aa+24Q4z!#=I%?!#Al%g00`iS5@g00aJS5Ag00bXS5B!#c}&g00cdp,2Rbg00d!#_Q%eKS5CQ2`!#f#$!s1$Q3I!s/%!#=w&!s<&]!s<+bits!s3+hold!sI&1?!z=$`!$%6$!s$,S5Dg00ekS5!#?B$g8S5Fg00hAS5GO4S5HO3S5Ig00iKS5Jg00jYS5KQ!#g79!s%U[O1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5!sv$\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5d!$&,3!$%7$mO1S5eO1S5f!$$=,5gQ4[Q!us%!sf%hO1S5iO4S5jQ5CQ5AQ!vA$kgQ5i!$x3$5kQ3\!u_$T!xu$m5S5lQ1EO1O4S5m!s\%g00nCS5nQ36g00oQS5oQ!sL&Q!sT-p!t2+!t,$EQ4W!t\'!tW$qO1S5rO4S5s!sP'ng010CS5tQ5og010cS5uQ2@g0121Q1fQ5rO2S5vO2S5w!t9/x!t9-dQ4Q!uo-!t4$yO1S5zO4S5{!sP-z!tc$!ub%!st/|!sJ'!u8/!wB23Q3C!w2/}!tA$l!$sd&!wg23Q!#nf$S5~O!$,$-60O1S61O4S62Q2aQ5AO1O3S63O3S64O3S65O3S66O3S67O3S68O3S69O3S6:g013?S6;Q!#p225gO2S6<Q4[Q3IQ3Ip,4C336Q!#Os$3I!#6N+3If0!#n%C!$+,~!$+,>!tp&Q3IO3S6=!#;+<!sB%!#|rW!#;+]3RQ4gQ!$Y8'!#:aJ1;f0!$XV$6>Q6>!#:[-1S!#:XA!#~W~!#~W~!#~WYQ2!#~R$IQ1AQ4DQ1>g014OS6?!#7,$6@O2S6AO2S6BO2g014oS6CQ3IQ6Bg015RS6DQ2LQ!$`r'6BO2S6E!$Y<$!$a0+!t-,!$kj$6FO2S6GO2S6!wn$Ig016=S6JQ3OQ6E!s+$Hg016fS6KQ3OQ3OQ2Up-0Q3OO2O3g017LS6!yt%`Q1DQ2`f0i2T1x!w=$T!s9%Q2`g0181S6MQ1D!wQ%O1i2U1y!sM$U!sS%S6N!{l%Q2U!{x%O2Q6BQ6Gg018OS6O!t6&!s%/1I!tB$!t=&!s19!sJ$!s%$U!tY%95S6P!tg+9XS6QQ1I!tg&4O2i2V1m!sc$Vi2W1n!s1$WS6RQ1AQ1A!tn&1!wW$SQ6AQ6FQ!tl84D!tlE4D!tl/Q!tg'Q6QQ4D!tb,!t]%!tX'T!x2%!tX'!x;$UQ6@!yQ%:<S6Vg01:aS6W!t\,6?Q6?!tT:6W!tN'?f0O1!t>&TS6XQ4[Q1>Q6UO<OBOBS6YO<O6!#6C~!#6C3!$J@$!zl%Z!$J@+6F!$J@'6G!$J@'6[!s/'\!$J@/6F!$J@36]!$J@/!sk,pB1!sF$^!#7fF6I!#7X=I!#7X-6[!#K^$fD!#~G$6_Q2;Q3tQ1|Q3uQ1tfN!s?&`!#Kl%46Q4KQ3KfX!s?&a!#ti\!$k#C!$j9H!#TTQ!$j9$!$i|'!#TL5!$i|+X!$Bs&!#64$X!#5t$!#6-,K!#6X,!#6j$!#7&$!#8l~!#8l~!#8lGi2Y!v6'!sJ%Y!s+$XO4O3O6O8g01;@S6bQ2cg01;ZS6cQ2x!$ee'S6dQ6d!wK$8g01<=S6eQ6dO1S6fg01<_S6g!#L]+1=eS6hQ1;g01>oS6iQ5HQ5dO2S6j!#BN%kO1S6lQ4[O4g01@9Q6df0O2S6mO3!#ky&1@[S6nf0O1Q!si&iO2S6oO3O2i2Z2bs!w@$ZO2eQ!#N++!sO$jO4eQ5@Q5AQ5IQ5mQ69g01AXS6p!sN'!$`a$8Q3Ip,2Zs!$A=~!$A=W!$2D=1`!#CIZ!$HWf!#`@E!$$6+6q!#jJHS6r!$I/+1G!%,Q$2S6s!#iz4S6t!$I<~!$I<~!$I<z6u!z}~!z}Y!%?6$8O2S6v!#:y=v!#KS\!{&2!$exU4;!#KUA!tn$!s1$!z$~!z$~!z$vw!#fj0!z4-!z$~!z$@G!%16'!z+$x!$yp$6y!z4>y!z4S1L!#Ay$!#zhr3yQ2zO7S6!#6]I!$d,%!$c;-D!#XR${!$LIP!#z9&f1Q3;O2S6|!$c$%1!ve&}!%3L2!#yx-!%Sm'!$ub-6!$uY$!|8~!|8~!|8u70!#7:~!#7:V2LQ1G!|8$3IO2S71!#U?&xO2O2S72!|@=!sB%!#[{v!#xdVsQ2}!#\:+S73!#K9F4<!#K9'!$?/If0Q6>O2S74Q1DQ6>Q4!#K>&!#\q~!#\q~!#\q~12RO:Q6bQ!#JI,Q6fQ!#J7+Q6hQ1;!#IB&kO2S75!$s7$76O1S77!#h+&O4Q!#I~+Q!#Iy0!#hF%2S78O3S79!#Vc%!#I{6m!#I{0pQ68!#X:&EO2!t+&78Q78O3!sc4pO4eS7:!sf-sQ67!#g</!ubBf1O1Q4W!uC7!#vy&3!u4,!s-$NQ!#ho,3IQ4W!$1S'!s,&3C12!tS%!$X?'!#dZ%!s6&!#hq~!#hqe!uF1O3S7;!#3|=;!#hy~!#hy:2sQ4g!#L1+!#hyIf0!w@%!#|JN!#hp~!#hp~!#hp\!$9q'!#gl,6?Q4WO1S7<O2S7=O2S7>O2Q6C!sS'7>Q!#hi$1G!%_\$!$Ba%7?!$:k,7>O2S7@!#h|$!s@0!#i$/1Q1<O1S7AO2S7BO2S7CO2S7DO2S7EQ6JQ7?Q7@!s+$DQ6K!s/$?!#h~%7?O2O3Q!#hy2!wA$TQ1DQ6N!{E1!#3t$!u#+Q7>Q7CQ!#hQ^!#gd'6SQ7=Q7B!#gY_!#g$'6UQ7<Q7AQ6VQ!#fkKXQ4WQ7!#i?&!vp%FO<S7GOBOB!#f^u!#f@$7BO2!#f=+!s4%D!s1$C!#f='7H!s/%!#f:/7B!#f:2!#f7/!se,!#f7$!#5Gd7E!#51=E!#51:7H!#fK-Q!#fD3Q!#f=]!$<=D6qQ4p!$;AN6sQ1D!$Ea%S7I!$;;>!#eaF!#5]~!#5]~!#5]M!s+$!#eU1Q1;Q3I!%iK$7Jg01C4S7K!%Q%$7LO6!#B6Go!sf&MO1S7N!#?a9!#A~&rO2!#?e-!#A63s!#As0xQ66f0!$4v+!sl&wO2Q78O3O1!sg4x!sg1{Q65!#@l-!$r%&Q3]f1!#B5&]Q!$&K+]!$&K~!$&Kg]Q3]O3S7!%/`=7O!#@P~!#@P;!$q-&4=O3S7PQ4gQ7P!$&YW\O2S7QQ7Q!#@j+Q3Y!#@fu!$ow~!$ow~!$ow%3]Q6BO2Q6C!s1%!#@@-Q3]O2S7RQ!%Xv$6BO2S7S!#@8%!s<+GO2S7TO2S7UQ6JQ7RQ7S!s+$TQ6K!s/$R!#?n&R!#?nC!z[%!$%:&]!$%:&Q!#|f~!#|f96ZQ6\Q6]Q!#{OH7U!|\>U!#{O6Q!#{H3!#;{p!$p}W=Q2}!}&,S7V!sVA7PQ2qQ!#`S'S7WO7!$RXe!tO-X!tOG!#},Q!%`E%\Q7QO2S7YQ1DQ7Q!#eV$7Z!%dm'!%h^'\O2S7[O2S7\!sQ$[!#}`5f0Q3YfbO!t;%!#>wL!#}ZJ!#3n~!#3n~!#>w:!#>WFjQ4QO2O1S7]Q4[!#>T>zO2S7^!#>W?{!#=n0|Q64!#=U/!#XdG!#[-=1E!#Xe6!#}M31?!#}M$6uQ6wQ!#eC~!#eCb1?O2S7_Q!&2r$!#eC&!#}u=7`!#eC~!#eCX!&,K'7a!#eCA1!#eC[!%R>$>O2S7bO2S7cQ1DQ7b!#eM~!#eM~!#eM~!#eM21;Q3]!#Iu%dQ7KQ3]O1S7e!#JXH7!%0D$S7fO1S7g!}U3!#e;?|!#e;33Q!#de-!$N$+Q!$MS6}O2S7hQ4[Q60Q60p,4C488!#3W%6!$+?$!~|%0!#J-~!#J-f!u7$O3S7i!~9>i!$$~~!$$~=o!tp%O2S7jQ4gQ7j!$%1B7i!$%1~!$%1~!$%1xQ24!xQ$!#I\%!s1$!#I\/!v|%kQ1D!sN'S7l!#I\%!s<+GO2S7mO2S7nQ6JQ7kQ7l!s+$mQ6K!s/$k!#I\&k!#I\D!z1$!$GZ&0!#I\~!#I\r!%;U=7n!#I\b!|8C!#Gv\!|D+!#Gs@j!#Gs1!|s<!y2/!#G2$!}'0!#Fw~!#Fw~!#Fw~!#FwP5}!#Fw$o!#Fw@61!#^M@62O4eg01CUS7p!#:x$O2O6!s$3g01D6S7q!#;h/!$cZ$jQ6:O3O4S7reQ7rg01EC!#;{&!s/$62!$d63!$dH'!$du'!$eP's!sS4m!t8,!$ca'!s$3S7sf0O4Q!tp17sO4S7teQ7tQ3e!vk$cQ53O1S7ug01FWS7v!$n=%1G^S7!%N&$mO1S7x!$eX&<O1S7yO1S7zg01HAS7{O3O2S7|Q6hp,2F!t^$!wr&7uQ!sx&Q7wQ!sk%5fO1S7}Q!s^'~Q6hQ3\O1O3S80!s_>!tW$81!s_$S82O2S83!tB$!&Tn$!sf$4!sf?oO1S85!sf&6O2S87!sf%hold!sf%8!sf?TO1S89!u/'8:!z;$?O1S8;O3S8<Q1OO2S8=O2S8>O2S8?O2p,2H9Q3eQ80Q8?p,3H25!s5$4Q8>p,2H!s4%8Q8=!sC$3!s5$<Q1Op,3H1!t|$4!s$'!tk-|Q6hQ6j!w22!vj$!$%v'3\O1S8@O2!sL1!vT$!sL'!$l;$yO1S8AO1S8B!sT47!sT3!sO%CO1S8D!sT4:!sT4!sO$EO1S8FO2S8G!sW$1O!%tq$O!x5$HeQ8Heg01H]Q5H!w=%5Cg01IkS8I!$OI$JKS8JO2S8Kg01KYS8LQ2`Q8JQ7zQ5dO4Q5CQ8KQ!s=,}Q8@!s=581Q8B!s=65Q8D!s=69Q8FO4Q2aQ8K!|v/S8MO3S8NeQ8NQ3e!#>Z'!{g%2S8OQ1D!%^Y%{O2S8P!#>^$2!$dO3!$od'3GO1O1S8QO1S8RO2S8SO2S8TO2S8U!sb&7?Q59O2S8V!s7'RQ3`O2S8W!s7$!#<g$!#<Q$LQ!&]5'!sp%XO2S8Y!zc&ZO2S8[O2S8\O2S8]O2S8^!%t8$8OQ8P!#HH~!#HHV8!#kB=8!#kB\6rQ6tf0Q8P!ws$p,3HFAO3S8_pB!#G8~!#G8~!#G8u!%18;!xQ-!y/M!x{e!&?l=8P!x{<t!x{$i!%0j,|Q!%Dk}!&/MCs!&7c3xO1!%13'S8`O7S8a!#gD'8`!$I%T!%W~${!#6e$b!#}W%!&oN0!$H}32FAO2!{u2c!t5$!%Cn~!%Cn~!%CnqO4Q3eQ8UQ8^Q3eQ3OQ8TQ4L!$-5%!#7b$d!$-8+8R!$-8'8S!$-8'8e!s/'f!$-;/8R!$mO38g!$->/!sk,!$mO%8h!#7T~!#7TWT!}W>T!#7T\aQ8e!}]\!$SAJ!$I|$!}N/8Q!#DL$iO!$SAU6|Q!$nK$!w~2!&,>&!$Rl/!#On4!#9g~!#9g~!#9g_!s+$!#On'!||$VQ8]Q3e!#A9$!{V~!{VX7?!#X4=?f!$kJ~!$kJ6!%WU+Q!$juJ!t:&56Q!$jh6Q!%U?A!#AF~!#AF~!#AFs!z'-!zI6!z={59!z==!sB%!z=@!%_3~!%_3,3yQ4p!$$|,4p!#@^T4sO2Q7I!#@M8GQ2:!$Gj'!$H/'!%]C&!t#$!#@P~!#@P~!#@PxWQ8\Q3e!#PT$!#6R~!#6RWR!#6R=R!#6R~!#6R7!{;:7VQ3y!{;-7X!$zeI8j!{>+Q7Yf1O2Q7\!$zb58kf0Q3`!$/R$!{'A!#7+V!$<<~!$<<~!#7+>!#xk~!#xk>!$'p=3`!zo~!zoP3yQ7WO7S8l!zr,W!#7/T7ZO2S8m!$7D%!$r`<GQ3\!$@e$8n!{&~!{&~!{&~!#7/&2OQ8[!s/$!y_$!$4O~!$4OVM!{>=!sB%!{>Z!yf'`!{G6g01L9S8oQ2`!#w}&f1Q!s6%!'>h$3O2S8pf2!sE'O4O4S8q!#OlC!$X$,!$CMl!&kO%!'>T$mO2S8r!#Ze's!&bb:5O6O7S8t!t_~!t_%!&m&%2S8u!td+v!td;6O6S8wO7S8x!#Jd/O8!#3+Bi2[4__x!#vZ$[i2\4__x!sB%\!#3H%B012PS8y!xl3!%7/$0O2S8zQ!&=C%E!xQ%{f4O2S8|Q2LQ8{f6O2S8}!sW&3!#3},!s+/!#41&[!s+$\!#4=$!s+$PS8~f0Q3|!#kf$ZP!&vk$90!s3$!%$4$4bitsf?p,2HZp,2HSO!~<%!#Ll~!#Ll~!#Ll~!#Ll-!#4N~!#4N>N!#4N=N!#4NyQ!#3pD!#f{F!#4~$@O2!}N'91!~lC!#36D!}o-91!}oG!}g%!}_5!}\4Df0!'Tt$8|Q8}Q1Df3!s6$!};S!}8%!}'6>!}'~!}'~!}'~!}'&!#>g%TQ8Z!s/$!{9$!}?~!}?X!#Np=2!#Np[Q8yQ!#7Z&!yH1holdf:!#7M~!#7M~!#7M~!#7M|!y$/!y@/!y4FS!y4>S!y40!&%G6!#7M~!#7MB!$=7'S92!#7Ep2!#7EtBO2S93!#7H/B!#7Hh!|~$9!#7H~!#7H~!#7H~!#7H+8YQ1OQ3eQ2PQ8X!#7H~!#7HW!'B]G!#7HS!'?:%!xq~!xq~!xqnS94Q8dQ8fQ8gQ!#}+~!#}+YX!xl=!sB%!xlX!#}+~!#}+,1Q2qQ!#|q_=!#|q~!#|q~!#|q~!#|qI!$Du-!$Dy&!$@C&g01LWS95Q5HQ5cO2S96!$-p$96!$3B%!sT/Q!sO&hO2S9!&FG%97!wa$!sO9qO2S9!'zo%98!&da%!sO7yO2S99!sO&9!'X[%!sO68AO2S9:!sO&:!#N>$!sO8CO2S9;!sO&;!$T#%!sO7EO2S9<!sO&<!uC'!$E|-O2O2S9=eQ9=eg01Ma!$OY%8I!%;O$O2S9>Q8L!%;]%5cQ1{!$E#$!s=0hQ8S!s=6qQ1h!s=6yQ3F!s=58AQ2@O4S9?!s@4CQ2B!sW6E!tD%2aQ9>O1S9@!$P<19!vp$BeQ9BQ7{Q1OeQ1Oeg01O0Q5HQ9@O2S9CeQ9CQ3eg01P?S9D!$Ph-8Lg01QMS9EQ35g01RYS9FQ5dQ5gQ11Q4FO1S9GO3S9HQ5tO4S9IO4S9JQ2LQ!sp3Q!sk$Q9FQ!&;<$!$Q/$!'\X%9KO3S9L!sk&MO4S9N!skBiQ1EQ7AO3S9O!s^&PO4S9Q!s^BzQ1E!&dv'3S9R!sc&SO4S9T!scA8F!tC,U!s^&VO4S9W!s^?UQ36O4S9XO4S9!$Hx%9ZO2S9[O2S9\O2S9]!$Hs$!$bh%<O2S9^!s4$!$k/%9G!&[0&9_!#:_~!#:_V9^!#:_<!sB%!#pp~!#pp3!%tYQ!'K\05gO2O3S9`!#:oV!%ti&!%%e$!sq$!#:v6!$KL~!$KL~!$KL~!$KL5!#Ro~!#Ro=9_!{4>_!#Ro]!{4Y!$JH,!{4A!{-19GO2O3Q2}!$i=,!{1O8b!#4+$f1!#4%+!{17!$J`@!#Pz~!#Pz~!#Pz\!$sT+k!&fe$!$i=$!vb+O2eg01SeS9aQ5HQ9HO2eQ35p-0g01U0S9b!#9+&IO3g01UMS9c!#9M,g01VWS9d!sL-S9eO4Q!sv&eO2n!v:'20101eQ9JeQ3eQ9NQ9]!#9Z+3bO2S9f!tq&3aQ9K!#9X'g!#9X~!#9XWf!}J>f!#cI\jQ!$1>$cQ3afc!$1>~!$1>~!$1>~!$1>r!#7>]g!xr>g!#7>~!#7>8l!#7>XK!#7>am!#7>+K!#7>;!$1Y+bO2!{B~!{B~!{B~!#7O076!#7O'75!vs,O2e!#6R&L!#7J'Q!#7E+MO3Q!#7@/Q!#7;+MO3S9h!#7;+h!#7;5N!#7;$QQ9\!%s[/2LQ8z!#7<&I!%e,$9i!#7?%j!%AG'!$]7$9jQ!'Ywz!}_^j!}_>j!}_~!}_9!#]`J!}_%3R!}_&!w?%kO3S9l!}e]!&/}&Q3T!sx$!#A~:!&/b~!&/b~!&/bxO4Q7JQ7L!+28'1EQ7M!#B-+o!vj,!}]-O!}]7P!}]>PO3S9m!}],m!}]6Q!}]%TQ9[!%LT/!}]0]!'<F+!}_&n!}_/7RQ9n!$NF~!$NF~!$NFP!#B1+`Q3Yfd!#B1~!#B1~!#B1~!#B1~!#B1Q!%<t=9n!#B1~!#B1e7PQ4y!#B%fQ7[!}v2!#B/7!$LW$d!#B#~!#B#~!#B#{7dQ7e!#7P/f!#B/+^!vx2!#7U,R!#7U6S!#7U=SO3S9o!#7U+o!#7U5T!#7U$WQ9Z!#7U%1?!#7U21?!#=s%p!#7S%qO2S9r!#7V+2PQ9qQ94!}e~!}eYq!}e>q!#B7~!#B7f1Q!#B+$s!}h0S9t!#B/Y=!#>C+S9u!#B2~!#B2~!#B2~!#B2/S9vO4!{e&1EO2S9wQ7K!%@7$9x!}v/1;Q8G!sJ&y!~%+8G!#BS-S9z!~#+U!~#7V!~#>VO3S9{!~#,{!~#6W!~#%YQ1O!~#39r!#3r,!~#$|Q!+go%1W4S9}!%I|,f0O1g01X4Q4\Q7A!'GX$1S9~O4Q36O3!#kh$!~W+L!~Z%O2S:0!t9$!t$&Q!s{-8;!&&8$36O3S:1O2!#3,~!#3,V:!'SJ=:0!#3,Z!#3&X!&rNE2Q9t!&q|O>Q9u!#=:0!&qt'!{Q%!{c-!#p`~!#p`~!#p``3eQ9|Q:1!#fE~!#fEW|!#:_=|!#K:[!zU3!&fHS}Q9kO!%d=A9|!%d=~!%d=~!%d=xg01XT!#5k'1?Q4WQ94Q9vQ6Dg01YiS:2!'=D'4W!#9>%!'x/%7AO2S:3Q6!$-I&:2Q6?Q1Gg01ZC!s]+!sU'!&S{%!#Dx'!&Df$7FO<!{H~!{HX:3!#6z=3!{H~!{H>4y!{HI:3!{H'S:!+3=$!#\w~!#\w~!#\wou!#?T&?g01ZeS:5Q53f0O2S:!$;V%:6!#Ju&<O2S:7O2O2p,2WSf1g01[O!sg+Q!sb%1O2S:8O2S:9!se$8Q:7O2S::!$9{$!s<+9pO2O2S:;Q6JQ:9Q::!sB,!t?%!%m#,7AO1S:!tO$=O2Q6MQ:9O1!%mU@:8Q:!&]i&:8O2Q:7Q:=!&Po9;!&PoE;!sV'!'8T31;!xX%!'8T2Q1?!u?$!~@%?O2Q7<Q:<Q7G!&Oi$f0O4Q:;!$N0~!$N0WL!&'d&!xA%IO2S:>!x}&>!&'k%!~i=!se3NO2S:?!se&?!se-!#34X!$Y%8!$vc,2O2f!#3L'O4!%#ZY!$IOC}!$tX&!,DV%2S:!+A8&!scA:@Q2qQ9!&_%&!&:jbsQ2}Q!tIP!&->,!$ZeH!w;'!~H$7bf1!x;$!+tl$7b!#;7%!,<I$!sJ$f1f2!sI%2Q6}!$877[f0!y5&Z!&v#$fX!#\k~!#\k~!#\kxi2]3Hx!tY%]O2i2^2H!'I&$^!#4?$O8O4O4Q9wQ!#R@&9zQ!#O=96hQ9yO1S:BQ!#P+/e!#Q}2UO4!#RM4X!#RM=XO3S:C!#RM':C!#RM5Ye!$NI1g01\6!sv/!$Jr$!sy$O2S:DQ9IQ5CQ:DQ9M!s/'P!s/'S!s/'V!s/'XQ2aQ:D!%rs0S:EO4S:FeQ:FQ5@Q8I!s%$JQ2`O2S:GQ6WO2S:HQ:HQ8IQ!s7$p-0f0!sM+p-0f1g01]ES:Ip,3RNGQ8LQ7uQ6W!&qe-f1O2f0O2O1f!'Kc%_1si2`1k!ys$12U!#>9$12_12`!s:&?!s:'U12W!x@$?S:JQ8L!tX%Q8L!tS%!$Jo$O4Q4[O4S:K!uj$H!sN7kQ3\O4!&4N+S:L!sS=iQ1EO4Q4WO4S:M!sN=dQ4Q!tK+N!sN=z!sv&!tK,O!s{?5}!s{+P!sN<8F!ts/Q!xS$HO1S:RO3S:SO3S:TO3S:UO3S:VO3S:WO3S:Xg01^PS:Y!wy%!$JA$3dQ!'\u$6@p,3FpF!#=]&@O2S:Z!#<Gj!#<;4!#J7,1>O2S:[!#Gk=[!#;]'!,7<A!#GYd30!#GYC[!#O{/!#6x-!#5B$!#5Z$!,4N~!,4NgS:\!xM}!#@{%2FAQ6<!#}[+<!,Sj%!$QW%3dO2S:]!#Fp$!$Ow=:^!xoK!#]F@!#?-[!$OA'!#ilF9`Q30!#tS$!,=,2!uf$_O3S:!$P:'!&FjR5gO2S:a!vr+:a!vr'f0!t/&bO!&Fy/2FA!&Fz/!zpW!#>p~!#>pKO:Q!#9g5!'O7$O2S:ceQ!s&'5@Q:HQ:JQ:LQ:WQ!#5K&Q1;Q1b!&VS$:!'mE$7O1S:eQ3b!#W$'6?!#7V'1S:fp,4FpSs!#MI&fO2S:!$Fk0!#KJo!#6%@!+Bi':h!|=>h!|=K^!#Vgi4y!#64Ch!#64/!#Cr$!#6:~!#6:~!#F:5S:ig01_aS:jp!,la':k!&oc+1JQ1EO3S:lO1S:m!s<%!sQ%!+JH$JQ1bO2Q!,fp%!sf%n!+%r%000S:og01`BS:p!sG-qQ1KQ!#p$':n!#P]%n!sE$!#J~&S:rg01`iS:s!sa-tQ1!tD%EO2S:!#X@$!s7$!sl%G!sl$E!sl/vg01aPS:w!sl-xQ:l!uX'b!uX$!sT'yg01b6S:z!sT-{!sT,:np,1S!sU,|Q1b!s>%!s+$jQ!,?k%Q!vJ'!s7$!vI'3a!vI$!sK'S:}!vH,Q:p!sc+!v<0}!v<&}!v<0Q:s!t:,!u}/}!u}&}!u}0Q:w!sU,!uC'3a!uq-Q:z!sH5:}Q3I!sH+3a!s:&!ua%!+'d&:~!+'{,B!yF%;0O1!s9&4zQ!+3-'1a!s\+;1O2Q5?!yA-;2Q:p!sF,3Q2C!u},5!#Vr%5?!#w~%!s['4Q:s!s[,5Q!+>y$1!'qC%!s4%!sc%GQ!+,^$!sc-6Q:w!sc,7Q;0!u'&;1!y+/;8Q:z!sN,9!sN,5?Q4z!sN,:Q;1!s=&!vB$!,kU,;;!|d->!vD&<!vD'!sO&;!'13&a!s`/=O2Q2I!vH/>Q:p!sH/?Q!'VD%!s4$@Q2LQ2J!us$I!s:$!uh,AQ:s!s`/B!s`$>!vO/1>!t<$Q1G!se$!vO0CQ:w!se/DQ;<!vQ'=!vQ0EQ:z!sP/F!sP,2I!,o$$!sR+GQ;=!s?%!vU'!,sD&;H!yr-!+Oy$S;I!vT,!#47'22Q!,zU%!s^%JO2Q25!vR/KQ!#42%!sG%!%Na%!s4&M!vQ$6!vQ$5!s:$!uj,NQ!#40%!sQ%O!sK$2!yy0!t:%!vP$5!vP2PQ!#4$%!sd%QQ;I!vO'J!vO0RQ!#3{%!sO%S!sO,25!#3{/;TQ;J!s>%!yP%!#FD6Q1;fO!#>q$;UQ1;fH!s3&V!#Bb';VQ:fO2!s1$UQ:eO!$xq$;W!#aDAQ1;fT!st&XQ1;fM!s3&Y!t%,Y!t%,X!t%-Z!#=y&f!#dw$VQ!,r%$!w7%Q;MeO1S;[!~U+f:O2S;\Q1Df:!sK&S;]fG!sc0!{G%Q;@!sc$^!sc,!'5G$fB!sH&S;_fO!tE1!$|=%C!s`$`!s`,J!s`%J!$+r&;afW!tB1J!s`$1KeS;bO1S;c!sc,!&/T$fR!sK&S;df_Q!sL%!&A^+fZ!sL%Z!sL+f!#B|0!#Bj-!#C&-!#Bv-!$&X8!%<D$!s%+Q2`!s%<5CQ2bg01b\S;gg01cHS;h!&EE$d1S;i!s1&ZQ!+AY-S;jg01e;S;k!s>$PO2O3S;lQ!sa$Q!s<%4ZO2S;m!s:1YO2Q!s{$Q;j!s:'!#F2%2S;nO3S;o!#[6%;pQ;g!sd05QO2S;q!s:1OO2S;r!s:'!t%15MO2S;sO3S;t!t<'UO2S;u!t2%g01edS;v!sd'n!t{1TO2S;wQ!sT%g01fPS;x!{/'y!vY%!tr-!uu+s!tp1LO2S;zQ!uO'Q!t>'g01g<S;{!s1&eQ2!+#?%;|Q;wO3S;}!so'!uj+z!u_4mO3!s:'uQ!ss$Q;|Q;n!vb%~!#^}&Q!u0%S<0!u-&!s/+!u@,y!sA3!sJw!#I+%!#`i-!s$7!#ly1!#m#-4O2S<1f2!s;07O2f9!%dv-f!sa76O2f5!sL,f3!sD08!sj$!s2%9O2!#cc$S<2!#n1C!s=9!+^`W!t]%!wp$3!+^G1!$?hI!#o+$<O2S<4!+L\2<3!sF'TO2O3Q8r!&BJ'O8S<5!%InB!&b+\!tE%7yO2S<6!#N3'!%f=8;O6O7S<7!t\~!t\$1nO2S<8!$B|&<9!saA<8Q2qQ!,VP'O7S<:!tqD!y1m41!x~2S<;!$EkN<4Q3QO3!+p=31Q:@O3Q<8O3S<!#sQ'8!wC~!wC$5eO2S<=!#]6G<=!w@2!w=Z!vOK!|G541Q2sO3Q<=!|?-!tTC!xTW<6!~T<!t39!,VvQ!}$9<!,UaB!v&%8uQ:_O3S<>Q2}Q!,VxE!#5BE4HO2S<?Q2}Q!%r9'!tu;=O6!xlG!v1h>!v1I<4Q4;O3S<@!v1g!u~%<4!u~B?!u~a!tP@@!wP1!sSA>!t}0!}NF!st?8r!{a0!$%}_7P!#i=+:@!'IR$<A!uKH!xF&A!$_X'!$_i'!zo%:eO2O!-#T-!s$/S<B!s1'!%^OLi2a4__x!s:%ai2b4__x!,C#$bi2c4__x6!s4$ci2d4__x7!s4$di2e4__x8!s4$ei2f4__x9!s4$f!s+$!%_K%i2g4__p!tH%gi2h4__p!t<%hi2i4__p!t<%i!#JWM;IQ!+v9&!#Q[$f4!#T7'f9O2f!#T%-<!#Zf+f6O2f:O2S<!'#5+f!%L`$f9!#Ly&<EQ:l!t-+S<F!#Y,&;f7Q3H!#Pf$4DQ1Jf5O2f;O2S<G!#]<'2LQ!#P@&!#Nd%!sg'f9!s_,6O2f<!#_d,!sG%;Q1EO3!uQ,!,b1$A!#RS%9Q3dO2!,b-+Q1GQ4H!ue$!#PW$!sU%D!sU&;Q18!sU6;O2fE!sU'!sP%<!sP$f;!#SF&f;!t8$!to$!'q4%f!#[y$!#T0+;!#S{$<H!sg%!s3%I!#T0'<I!$Dt,1;Q<H!#T5'!uR%!s+GS<J!sG>!$1t'!s+$!%eS$a!s+$b!s+$c!s+$d!s+$e!s+$f!$]F$!s+$P!s+$g!s+$h!s+$i!%'R$6xQ1sO2!-P+%:]!s4%8O!#S4$2BO2fMfafhfZfLp!+&3$FAfbfifRf?f>fgf=fnfufyfzp,2DSp,3HSaOIS<!$0s$!#l9$!#jmj@i2j2H!$1o$ji2k3H!-?]%ki2l3H!-;r%li2m3H2!$EB$mi2n3H3!$>[$ni2o3H3!,-6$o!#tBBi2p3H3!$?k$pi2q3H2!~P%q!s`Er2r!$6R$ri2s2q!s2%si2t3H!uB&ti2u3H!#oL%ui2v3H!$4A%v!u/'w3H!#4x%wi2x2r!s2%xi2y2q!s2%yi2z3H!#5K%zi2{3H!->W%{i2|3H!-CR%|!v6'}3H!-?I%}i2~2r!s_%~i302q!s2$30i313H!-Cx$31i323H!-Cs$32i333H!-@`$3!uG%ki343H!-A3$34i352r!tL$35i362q!s2%6i373H!-Aj$37i382H!ux$38i392H!t]$!#7c%ji3:2H!t=%:i3;1r!s1$;i3<1q!s1$<i3=2H!tR%=!sZ$!s+%>!s+$@!s+$A!#xS7!'}]-O2S<LeQ!s&'!#xX+MQ:V!%/]/!$4+6f0!'|/%!$`r&S<M!#y5'!#dT$8!'{l$Q7<p,3FpS!'nK&<O2S<N!#xV|!$P6I!#xA@!$Nd%!$-4~!$-4~8S<O!$-4~Q71Q1GQ9i!'MJ&<!%p5=<P!$,m~!+3$B!%3%$!'LcR74!#:u%6>!$kb$!'LWA!$+[~!$+[~8O:!%2-'!#365!'nh$O2S<QeQ!s&'!#31+NQ:UQ!$;03!'mU$!$;0':ZQ!$5Y~!$5Y,4R!#?t'4R!$1e$!$5L%<!%0`=<R!$5L~!$5LE!$4l14QO2O3S<S!#J]NS!$5b'!$5I\4QO2S<T!#CX+T!vb&!$5?~!$5?~!$5?W!'_n%O2S<UeQ!s&'!{Z,OQ:T!%9e/!#;e<!#<Y+!#;j$!$5v+:dQ:eQ3]!$5c'!$5V+:gQ:iQ:kQ:oQ:qQ:rQ:tQ:vQ:xQ:yQ:{Q!$+14!-DE%!$+1+1?!$+1,Y!$+1$!-Dj&<V!$+10!sc'!$+1-<!-Lx%<V!$+13!t:+!$+1,!sU%G!sU$!$+11!sU+!$+1'Y!$+11!sH4<VQ1?!#M=+Y!s:&2`Q:~Q;2Q;3Q;4Q;5Q;6Q;7Q;8Q;9Q!$%?1;;Q;>Q;?Q;AQ;BQ;CQ;DQ;EQ;FQ!#~:1;HQ;KQ;LQ;NQ;OQ;PQ;QQ;RQ;SQ!#{=B!#zV>!#yo+Q;[Q;]Q;^Q;_Q;`Q;aQ;cQ;dQ;eQ!#w%~!#w%@Q;gQ;p!#rz'Q!#rZ5!#u;'tQ!#r65W!#q';!sA,!sJ~!sJ,!#r?R!#pnD!#nVD!#mBD!#kq[!#k'T0!#k'$!#jj6!#[dV!s+$!/,+$b!s+$c!s+$d!s+$e!s+$!#[4/!s+$g!s+$h!s+$!#ZtN<CQ<DQ<EQ!#Yi01>O2Q!#YX,!#Ul~!#Ul4Q!#Tfx!s+$j!s+$k!s+$l!s+$!,#-$!,#%$o!#;lGp!s+$q!#;lGr!s+$s!s+$!-q6$u!s+$!#Sf%!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!tz-!+k`$~pB213!#R&$!#RU$!yc$!#Rn&!s2$!#Qv$!v`$3!#SN$!#RB$!#RT$!#RH%!s2$!vT$3!vl$3!v~$!#R2?!%@`&!#=N5g!#R:0XeQ!s&'!#=S+PQ:S!#F/4!'i[%!#F/~!#F/87h!#BK'7h!#F/0Y!#F/=Y!#F/~!#F/T5}!#F/$Z!#F/NZ!#F/e5}O2S<[!#F/+[!#F/~!#F/~!#F/_o!#F/'\eQ!s&'!{Z,QQ:R!%=>+!#ZE5!%,7$!#ZE'<NQ!#V;~2LQ7_Q1GQ9p!#V;']!{S>]!#V;~!'{xB!%G8$!#V;ScQ1GQ:A!#V3~!#V3~!#V3F!$rW&!zN5:B!#V3'^eQ!s&'7p!zN%!'eq2g01hNS<_!sl&!$qD$:HQ:KQ:XO3S<`O3S<aeQ<aQ2UQ2c!$kK$<bQ<`!#ni$<bg01iZQ4Og01jgS<cQ5aQ36Q5CQ35!s/,5t!s8,2aQ35!#Dc&S<dQ5CQ6eQ8JO1g01lDS<eQ5iO1!s>-Q<e!+c$'1S<f!sA3r!sT5z!s92!sZ361O1Q2a!s9'!$sG1<gg01mO!'\]+!,Ls+2!-T#3!s+/2Q5e!,M-'<h!,M=-!s$1S<iQ8MQ9Ag01naQ2`Q5DO2Q:EO5S<jO7S<kQ!wF%ldQ<lg01oAp,2fxQ4OQ!w,%<dQ<g!sk%Q:E!'a>%DQ5EQ5FQ5GQ<iQ6hQ<iO1S<mp,2Mbg020RS<ng021l!,ON&!,T71!-VN6!u?AoO1S<pQ5CQ8JQ5K!,Q?%!s4+!$bF&!s9-U!s40V!s40W!s4'g023;Q8BQ5lQ5;!/Io$<qO1O2!sT-Y!sb0Z!s40[!s4,d!s/'z!s/'!ur+!ui-!,R51<rO1S<s!sX'v!t%,5P!t7/5Q!s4+8F!s=-S!sK0!v305!ux05!ux05!ux+Q8@!s=-Y!v7-4Ig025WS<tQ8DQ5uQ1BQ8BO2O3!sW-[!s|0\!s40]!s40^!s40_!s40`!s40a!s40b!|R%!|O$3!s$aS<uQ5Cg026CS<vg027O!&DE%4WQ<sO4Q2aQ<vO1O3S<wQ4SQ8E!tZ%!&Jf2!-_QR!s%~Q!-_UJS<x!sIEy!s?;zO1!&MR711Q<yO1S<{!&MZ81Q!tE$!&M_6!vd%<zO1S<|!sJ-!&M[7!w92!sW$!tk+}!&Mw7!ta74TQ!sT7!#`5&!sB8U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=85L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9!wR95!w695!w695!w695!w695!w695!w695!w6:\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=%!&V<2!s$c!t6$EQ9H!s/'L!s/'O!s/'R!s/'U!s/,2aQ9E!#6<$~!ss-2a!%6=%9EO2O1Q<~Q5CQ8IQ:HQ8JO2S=0Q8L!s4%Q:PQ6!~i&!s=0O!,hE+!sB4NQ5z!s=6MQ5r!s=6L!sp>KQ5i!#8U$=0!#9f19S=1Q7s!#FF%2UQ8Ig028[S=2Q2c!+'{$2S=3Q8LQ!s9,Q!s[$O4S=4!#FL$=3g029j!#B@+36!#BC%<!++k+8Q=4O3dQ37Q2UQ7uQ<mO2f6f5f4f3f2Q4|Q<bQ<`!s+$!#H%+f0O3i3>1lpB013>f1Q<kf0O6ONQ6bg02;1Q7xQ7uO2S=5Q=5Q2Lg02;]S=6Q5Hg02<hQ=1O1S=7f0!$8%$6cQ7xO1S=8Q!%ff%2>2S=9f0g02??g02@MQ8Mg02A[O2Q=7O2O2Q5tO3S=:Q!+'=&f2!'Md$!+'F$f!vG$;O3S=<!#`t+3;!t]%Bd!%<i-=1O4S==g02CnS=>!sA$3RNGg02E<S=?p,2fx!#Em$!#EV%Q<nO5S=@Q!sC&f0!+%6'g02FC!uX$O2O1S=Ag02GKS=B!+$q$Mbg02HX!sG%3S=C!sq$O4!$:C$S=Di3?1R!vz$?S=EO2Q6bQ=5Q=E!s/'5Q2LQ!tt-Q!tU3<oO1S=Fg02IaS=G!%iL&g02JiQ4WQ<rO2S=HO3S=I!tL&Q!+-},f0Q82O2Q6hg02KfS=J!,xg&<q!uI%K!+,S/!sW$6!sW'LDS=L!,y3&!sa,11Q15!v1$!sh$MO3Q!x\'Q=9f0!|3$8Q82!s/&!+2U+eO1S=NQ7{!#38$!sB/1nO1S=O!sB53H!s:/86!|z$8O1S=P!|{-!yY'QQ!y90<!wQ%i3@2R'!wO$@S=RO2S=Sf0!wH$D!wH$6!yQ$7f!+//%=8Q!zK/3!zK$=;!#hM&!z<+Q==!x+;1Q=AQ!y$0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q=FQ!|^'6hQ9wO1Q!|V%T!sa&S=U!%X{'!sl<!+5@'<pO2O1Q!~y,Q<wO3!tTB>!tT$!t?'!v^%ef0O1Q=U!-If%9wQ2`!sf;?!u<1!s`%H!tE+!u3$Nf0Q1?!#Z:$!tU@!#3F&g02LdS=VQ6c!+Ak$cf1O1!#3'%6cf2O1f1f0!+B:':5f3f2O2!s/%1O2O3S=W!#}D&!sI'!#7w$!s/$0O2!sc%6cf3O1!sA$!$N#&=XQ=W!sB&4O1!t$$!sB&g02MBf2!tJ%f0!$;9/!s-%0i3A2b2!~F$Ai3B2b1!s2$B!v#$WS=YQ!uM4=X!zo$A!s+$BpB1!sO$Zf0Q53Q7wQ53Q<i!+>n$=[Q<m!$?[%<i!,>S':5Q53Q=[!uU$!sV$mO2O3d!-r,%AS=\!|<'!su,g02MfS=]!s7%O2dO!s^$3S=^Q4|!#=X$Q7u!wx1!#:[,f0!#:Z-_!x9+A!x90i3C1b!uy$Cf1Q=[f0!xs3!#;V-=[!sz/`!sz+@!sz0Q=YQ!v>2o!v>&aQ=!%KN&<o!v>3a!v>+=F!v>2b!v>1oQ7{Q!v9&o!v9%=FO3S=c!v9&=F!v94!t|,Cf0!t{,!ur,a!ur5!sZ,BQ=a!{g0NIQ=5Q=RfCQ3e!|E;C!v61!#<4-C!#<e$=KO3S=d!sA36O2Q=MO3S=eQ=8Q=Q!sD,E!#6L6<S=fO2S=gO2Q=\Q=^Q3W!ux$[!u~4!xx,E!tl0!v#%Q=bQ=c!sd'a!vd>F!vd62Q=Ff0O!$Mf$AQ<m!s3-3eQ=dQ=gg02NcS=h!uc+!#=[$81!xB&!s2$!xB$S=iQ=8eS=jO2S=k!#BR-OAS=lQ<uQ=j!#?K$Q=Kf?Q=jO1!#F]%=KO2S=m!-Yh$7uQ=k!w2$!y6'KQ7u!s@%f0!s?$!uu'mQ7vfD!wc$f0O6i3D1ApB213D!u8$eQ=fQ!u355!u3-5!u3&n!u3%oO2S=p!#8U+!u-&o!u-&6hg02PKQ<t!/x?'4!#A}'JO2S=qO3S=rO1S=sf?Q=o!uY,sO2!uV,pQ=s!uV,s!uV0M!uV+:p!t',Q21!t81tQ2M!/Uj+=qO2S=u!$%q-S=vQ4!%`I$Y!#@'%uQ1DQ=q!sh&wO!,Jm%Q1a!uF'!+F@$=q!#Fp$xQ!+fB$7u!#:,'!tl&2N!sa&=q!sJ/Q=xO1S=y!s1$!#EB&f0!+Jr$!s^1!t&-!sV$f0!sJ-!vR&yO2!sm,!td$g02QW!s7,Q=tQ=v!%n`~!%n`V=u!#uF<!sB%!s1$3!'n5~!'n5D6q!'u~0!+,nQ2LQ8zf1O2!+,u7f0Q=wQ=qfYO!%jVt!%zt~!%zt~!'7j'O3O6!#N@+g02R@Q1BO1!{F$R^!~G+B!{F~!{F^1H!{F=!sB%!{FWQ!&2je!-p8%B!'`L'!%Rg;1H!&2r~!&2r~!&2rx!s+$!zW&rg02SA!#6d~!#6d+!&Ab\2!+Eh=2!+Eh0!'Wd^!%}d:!'uY28p!%7i'<1f4!%7b-O!%}|C!'WkD!'u{D<9!$E%C!#8W88sQ8wO!%4MZ!'te<7O6!${}D6qQ92!$zU-!$E`W!'Yu92`Q93Q6s!#A[$f5O2S=!'t{,!s6${f7!#WX%{f9!s0&zQ1Df5!%TF/!s+>!$E7<!'ZX34bits!'Z_4f:!'u2/!~K%!#4G~!#4G~!#4Gw!#;O~!#;O\!#Gz-!'Ky$S=!&GN==!&GN]!#D#p!$CKC!%:=9!}z=1!,DeK8!|l$0!%%B&!,\6,!va%!|f/f0!#Dr$!sn%!#=A~!#=A~!#=Ax4O6i3E2BmpB213E!#Ri%6!#Ri$!s:$Df;!&-R&i3F3Hms!s=$!tc%A!s25i3G4__rc!s4$GpB0!s:$H4Hinv!s4$H!v7'11!v-$!$?#/012Ai3I3Hfr!sS$I!sSEJ2H!#p^$J!sRC!sL$@!w^+!sL-12T000i3K1e!u-$Ki3L5Hacc!uc%Li3M4Hac!uK%Mi3N4Hso!$Q;$Ni3O3Hfb!s3$Oi3P3Hv!s3%Pi3Q5Hpin!sk%Qi3R4Hsc!$R2$Ri3S3Hs!sx%Si3T3Hsz!s3$T!#rg<!#`$-6hg02TUO1!#`/+!#ZH'0!sD%V1O1!#\{90Q=i!#\{%!s>3n!#\x%!#qw7=i!#q?/=N!#XU+=N!#_~$!sF0O!sF-O!sF53H!sF,3H!sF/=nQ!#r'5!#r$7!xE%O2ei3U5C504'!vf$Ui3V3D!%-6$3Vi3W2D!$Uo$Wi3X4AmF!s@%Xi3Y4AmS!s4%Yi3Z3R!s[&Zi3[2R!s[%[!s8%!s2%i3\4AmS!t6%\o").
Qed.
End W.
End FXG.
