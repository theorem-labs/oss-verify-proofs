(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflG1TdA7.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), G1 (              ,           ): TYPE and TYPEDO, part 7: itd_lastn, TYPEDO with last < 0
   (its cell holds last + 2^32, which lw sign-extends): as A1's itd_last, frame 496 := next, BYTEBITS,
   mode := CHECK, to the dispatch. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* r2: the unused AddrAStr Require dropped (              (iii)) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflG1TdA1.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflG1TdA7 () := KReplay.lz_vm "#$C1C;9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr27LayoutA8amem_rngK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3C<!uTa3J6A;InflA_Tab1aBia_shadow_of_rangeC56Stdlib6ZArith6BinInt1Z3add!sC<>pow_pos_nonneg!sN<2lt!vo@1!s`>!ti>powI!s}+4Init5Logic4True00!s_<:pow!u%'4!sJ&9micromega9SatDivModCZ_mod!sP&!uZC6modulo!swCdiv!swJ3div!uU83and00K!sA72eq01!s[29Datatypes:comparison!v<>7!sL%eI!wx?!tM3!t3,4list01I!u~5:ZM!s1';!tB%!{2$00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!t[F7!#3O=N!t/>6option02!uCI3!tXE3!xz<8B!v|&!sH6!{k-CZ!sT$Checker_sou!yW?bool!},?!sF$1I!~t;0!tZA=!tZ0!sR6!|a&4find!#<\cShadowA3SHB!srk9!#:o'C!uy76eq_ind!#<8cD6A9!t@%Sym=!#<3+divK!#7R;!#:}<7div_pos!~2F3!#5\?!t1=Bdiv_lt_upper_bound!t<F6!{fE5!z&9or!#9R=3mul!sC=sub!tEE4!}wI!v/=:mod_uniqueK!u8;1C9!y?T2E1:SymEx2Expr6szwrap!zK88!zK%_r!sD83not!whF7!wE85False!#3--!#=S53!sD,5Lists7ListDef6Forall02I!uuX6!uu%8sidecond00C!snac_denot!}lg6Segs6a8s6a_segs!thY9!th%Tac3mkEC!#73:3app!#AWA2!tOc6NoVal!u>d2F0!v%dF0'K!yGi5K!}-c4e!#?O@3nat!sEC1!tTj:!snj1!v|j1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX'!#?V?2!uXj;!snj<!vHj3!sn`6region!#9<Z6MemRel<cell_read_at!#Q,<of_n!sF>9mod_small!#C[5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#;p8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#3I?0!#HW9x00I45stdpp9bitvector;definitions2bv!#Ro=!#L4&0C8!ypT8PropExec3rdn!#@nc2zw!sjeed!#NnC1C!#4b9?!s<26BvBase=bytes_le_to_Z!#Ifp6sh0_r!#^M<7add_0_r!#CD5!#XJ:!#QED5Psatz!#H_7!sO82!tLN1!#Jr?!#DUC1!#Ce_9scs!#Cf%!#?ga=!t^%_o!#4k$!|%^4getrK!}WD1!#JW7!#bU$1!uDc7pins_ok!#Ua<prod00I!#;yh!#VQ=!t6$!#Lyd2vv!v2c8vb_go!#Fme8f!soj7rg!so$I!#>gf!#M>`7flat_ok!#KU<snd!t0`6sok!t/@fst!#7NJ>Riscv!sE+8store_ok!wWc>symex_!su'!#<n2Peano2l!#m,54Znat5Nat2Z6inj_leC!~_@;bv_unsigned!#>hA7!#B2%!#CD<to_na!#5Wc8!zK&!{<W4LibA5ExecF6acc_in!ska<rng_acc_litZ!#^7@mo!#<:<=mod_pos!#]H$!sMAneg!sM25!#C_$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#<^J4!#]I=3Pol!#j]E!sp&5!sOK7!yFY7!yF%F7accs!}$\!sl'8run_accs!#z<f:InflG1TdA16itdP_C!{yc4RVal!skc;entry_state!#5S;6length!vla<symexF!#ls$!#^-m7s6a_rom!#R-_9sym!u{%!#Xik6!snj@!#WyF5aluop07!#=B`s!x{$00K!slg1I!wWj!#>y`3runC!v`@7Prelude5bvmap!#@6`reg!#3~\!v_+_r!#f=e6reg!#;1X!#D40changed!sndsr_pins!v9`5sr_i!#Coainv_ok!z[V!#>@,7mstepsF!#WL`4mkst!uC`4s_pc!sh`9mem!#QY^!w_+_log!v'V7CatExec6wbytes!#XYRZ_to_le_!sc%!#Ay:4la!#B?=6shiftr!$2'=N00!#GW@5bv_eq!sJA4BvWfK!#^r:1!#vE;tra!|Db6sr_ge!xOZ!#:--zalu!ve<?!ve%_!#~-$w2!wT=on!wr>9land_!sI$!t~U3J6S7InflMem>zalu_srl!#gB%!#CJp5itd_D!s{mzH!s{$hd_D".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (             , by            's             ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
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
(*               (    , second stage): sfo_acc / sfo_sok / sfo_sc cut at their per-item step, word for word: sfo_P is
   sfo_P_e followed, goal by goal, by sfo_P_f (acc: `try symexF_acc`) *)
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac sfo_sok_e := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sfo_sok_f := unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_sc_e := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac sfo_sc_f := symex_cbn; symex_auto.
(*               (    ): text-local fast access closer. symexF_acc (SymEx2F) tries rng_acc_litZ on EVERY footprint fact
   `rng RNG lo len` with whole-context lias (and Z.div_mod_to_equations for shadow addresses); acc_kw runs the same steps
   only on a fact whose base occurs in the address, each lia over the facts whose atoms all occur in its goal; anything it
   does not close goes to symexF_acc itself. *)
Local Ltac lo_base lo :=
  lazymatch lo with
  | ?b + ?k => lazymatch isZcst k with true => lo_base b | false => lo end
  | _ => lo
  end.
Local Ltac kw_z e A :=
  lazymatch A with
  | context [e] => idtac
  | _ => lazymatch e with
         | ?a + ?b => kw_z a A; kw_z b A
         | ?a - ?b => kw_z a A; kw_z b A
         | ?a * ?b => kw_z a A; kw_z b A
         | ?a ^ ?b => kw_z a A; kw_z b A
         | - ?a => kw_z a A
         | _ => lazymatch isZcst e with true => idtac end
         end
  end.
Local Ltac kw_p P A :=
  lazymatch P with
  | ?a /\ ?b => kw_p a A; kw_p b A
  | (?a <= ?b)%Z => kw_z a A; kw_z b A
  | (?a < ?b)%Z => kw_z a A; kw_z b A
  | (?a >= ?b)%Z => kw_z a A; kw_z b A
  | (?a > ?b)%Z => kw_z a A; kw_z b A
  | @eq Z ?a ?b => kw_z a A; kw_z b A
  end.
Local Ltac keep_within A :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with Prop => idtac end;
      tryif (kw_p T A) then fail else clear H
  end.
Local Ltac kw_lia := match goal with |- ?G => keep_within G end; lia.
Local Ltac kw_lia_div := match goal with |- ?G => keep_within G end; Z.div_mod_to_equations; lia.
Local Ltac acc_kw :=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
      lazymatch a with
      | zw (?Q / 2 ^ 3 + _) =>
          match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              let b := lo_base P in lazymatch Q with context [b] => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | kw_lia | kw_lia_div]
          end
      | _ =>
          match goal with
          | H : rng RNG ?lo ?len |- _ =>
              let b := lo_base lo in lazymatch a with context [b] => idtac end;
              eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | kw_lia | kw_lia]
          end
      end
  end.
Local Ltac acc_fast := first [ solve [acc_kw] | symexF_acc ].
(*               (    ): sfo_sok_f with each range lia tried first over the facts on its goal's atoms *)
Local Ltac sok_fast := unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [first [kw_lia | lia]|]); try (split; [first [kw_lia | lia]|]); symex_auto.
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
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ZP x hold bits have ret fl last : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H21 : getr R 26 = zw x.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis HZa : ZP mod 8 = 0.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hret : 0 <= ret < 2 ^ 64.
  Hypothesis Hfl : 0 <= fl <= 6.
  Hypothesis Hlast : 2 ^ 31 <= last < 2 ^ 32.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 640 <= ZP.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Zz : shz0 s6a_segs M ZP 112.
  Hypothesis C344 : cell s6a_segs M (FA + 352) 8 (S + 12).
  Hypothesis C184 : cell s6a_segs M (FA + 120) 8 (S + 140).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 ret.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis C192 : cell s6a_segs M (FA + 184) 8 (S + 120).
  Hypothesis C176 : cell s6a_segs M (FA + 176) 8 (S + 136).
  Hypothesis C160 : cell s6a_segs M (FA + 192) 8 (S + 128).
  Hypothesis C224 : cell s6a_segs M (FA + 224) 8 (ZP + 48).
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 fl.
  Hypothesis C12 : cell s6a_segs M (S + 12) 4 last.
  Hypothesis WF : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Hypothesis WS : forall y : word, S <= bv_unsigned y < S + 7176 -> M y <> None.
  Hypothesis WZ : forall y : word, ZP + 48 <= bv_unsigned y < ZP + 56 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.
  Hypothesis FpZ : rng RNG ZP 112.
  Hypothesis FpZs : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS'; pose proof AmZ as AmZ';
    pose proof (ia_shadow_of_range (ZP + 24) ltac:(lia)) as R24;
    pose proof (ia_shadow_of_range (ZP + 48) ltac:(lia)) as R48;
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8;
    pose proof (ia_shadow_of_range (S + 12) ltac:(lia)) as R12;
    pose proof (ia_shadow_of_range (S + 120) ltac:(lia)) as R104;
    pose proof (ia_shadow_of_range (S + 128) ltac:(lia)) as R112;
    pose proof (ia_shadow_of_range (S + 136) ltac:(lia)) as R120;
    pose proof (ia_shadow_of_range (S + 140) ltac:(lia)) as R124;
    rewrite shadow_of_div in R24, R48, R8, R12, R104, R112, R120, R124;
    unfold SHB in R24, R48, R8, R12, R104, R112, R120, R124;
    pose proof AmS as AmS2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmS2;
    pose proof AmZ as AmZ2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmZ2;
    pose proof AmF as AmF2; unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmF2;
    assert (DZ24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (DZ48 : 0 <= (ZP + 48) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  Lemma itd_lastn :
    exists R', mstepsF s6a_segs RNG (mkst R (zw itd_D) M s6a_rom)
                 (mkst R' (zw ihd_D) (wbytes (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 x)) (zw (S + 8))
                                            (Z_to_le_bytes 4 16206)) s6a_rom)
      /\ getr R' 19 = zw (Z.land bits (-8)) /\ getr R' 20 = zw (Z.shiftr hold (Z.land bits 7))
      /\ (forall q, reg_in q [11; 12; 14; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof.
    (*      (             ): pre's body, one sentence per step *)
    ltac2:(KReplay.run1z (kr_t_InflG1TdA7 ()) [] "#3jRp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p,3AmSg0000S10p,1Sg001AS11g001_S12Q!s%$g002DS13Q!s7'!s%-3Q13g002iS14O1O1S15O1S16O1!s4%7!s/'8!s/%O1S19O2S1:!tL$ZQ10p,2ZPQ11Q17O1S1;O2S1<g003NS1=g0051S1>!sK,!tI/!tA&?O1S1@O1S1AO1S1BO2S1Cg005NS1D!s['!sR&E!s6$!sb,FO2S1Gg0066S1Hg006RS1IQ1EO2S1Jg0070S1KQ1IQ!sQ%LQ1HQ1Ig007LS1MQ1E!s?&NO2S1OpB1!vm$P!s/'QQ!sd&!sw$Rg007iS!w0$8ES1T!sf%f1O3pB0000i202HapB0120S1UQ1RQ1S!si'!t1$V!t$%pB1!sI$Wg008iS1Xp,2FA!v@12!uo/YO1S1ZO1S1[O1S1\O1S1]O2S1^!t,%!sf$O2S1_!t='!sD$`!s4%g009ZS1a!t4&]O2O2!tW+!u_$bQ1DQ!v}&!y/&Q!x{%cO1S1dO1S1eO1S1fO2S1gQ1J!t6'fO2!vs%Q!vn&!sH$h!t/'S1i!s/'j!v-'!vV%f!vV,!vP'k!vP1h!tt-!sF$lg00::S1mp,1S!vp&n!uw'1SO2S1oQ1V!uk+:kS1p!sR-q!um3r!um'!vL$s!uM$`!uE1!s@$t!uE,u!s/'v!uE1]!uE5w!uE1t!uE3x!w;-3!s%-!xe,yO1S1z!s2%{O1S1|O2S1}!wE-|!wE3!sH$~!t~+2!ub'21!t~1|!t~422!t~1~!t~223!t~46!ti$24O1S25O2S26!ti,25!ti2!sH%7!ti,8!s/'9!ti025!ti5:!ti0!sk,!ti';Q1X!xW%1Q!|1$2<O2S2=Q1o!sZ'<O2!uP'a!sQ$2<!{n42>!uY-dO1S2?O2S2@!uL-?!uL3!sH$A!uL,B!s/'C!uL1?!uL5D!uL1A!uL3E!}L1\O1S2FO1S2GO2S2H!td-G!td3!sH$I!td,J!s/'K!td1G!td5L!td1IO2S2M!tg1N!w5$!#7{&ZO1S2OO2S2P!}C'2ZPO2S2!#6>&2O!wC02ZP!s9$!wD3RQ1m!s}&NO2S2SQ2Q!~-+Q1p!sB,!s`3TQ1mQ1C!s^&U!sX'CO2S2V!si/!sK,WO2S2X!sm1Y!sm$>!y5%!uH$Z!sT&[!u@'ZO2S2\!sy0!sK+]O2S2^!sy1_p,2Hxg00;HS2!#76%p,1xO2S2aQ1Hp,1x!w'&bO2S2cQ2`Q2aQ2b!s/$V!xE$CQ1hO2O2S2df0!sD%p,2H!sI$!sx&4bitsO2S2e!s{$!s5$!xu&fO2S2g!su$eQ2fQ!sk%eQ2fp,2Hh!sk/holdO2S2h!sk%hold!tk&iO2S2j!sk$hQ2i!sk&hQ2ip,4Hret!sm-3retO2S2k!sl$3!sC$!sk$lO2S2m!sk$kQ2l!sk&kQ2lfIg00;cS2ng00<=S2og00<cS2p!w'$EO2O2Q1JeS2qO1S2rQ2JfLQ!s3%sQ2BfP!s3&tQ28fS!s3&uQ20fV!s3&vQ1ufZ!s3&wQ1if^!s3&xQ1Pg00=DS2yg00=bS2zg00>BS2{O1g00>nS2|Q!s3&?NS2}Q2yf1O2S2~g00?lS30Q2y!sE$@JS3!s-$nS32!s;'AYS33g00B8S34Q34g00BXS35g00C8S36Q!sQ&Q33Q!sG$Q!sB%\S37!sB:D@S38Q!u#$DkS39Q2yQ1IO2S3:g00ENS3;g00F5S3<!sA$4O2S3=O4g00FXS3>O7S3?Q!t,9Q!t$$Q3=Q!sk$G8S3@!s7$!t4%EO2S3Ag00G[S3BQ1{O1O3S3CO4Q!s~%DO7S3Eg00H9S3FQ34O1Q!u[9!tOB:g00H[S3Gg00IBS3H!te'!tW%BO2O3S3I!tG+J!svBIQ3;Q!uB&AQ3BQ1e!u2%K!si&O7O8g00Ie!sl,5O2S3Lg00JGf0f2Q!za$K9S3Mg00KYS3NO2S3Og00L9S3PQ!s>$LSf0f2O2Q3NO3dg00M?!wg%f1O3O4S3Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124Q2y!|~$HQ1If0O2S3RQ1Hf0Q1~O2S3SO2S3T!}H+Q1>f1!vL$S3UO2S3VQ1HQ3U!#3\%!#8&,4f!#IH$p,2HZO2S3Wi257__arith!tW$5i268__sat509!s8$6i27!s8'6!s8$7i28!s8'3!s8$8i29!s8'1!s8$9i2:!s8%49!sn%:i2;!s8'!sn%;i2<!s8'4!s8$<i2=2H6!u{$=i2>2H5!s2$>f1f0O2n20010!s#$12!s/&i2?1a!sc$?i2@2H4!sW$@i2A2H3!s2$A!sc=!s^'B2H2!sR$Bi2C2H!wL%C!s^ED2H!#<F$Di2E1H!s1$E!s]EF!ul&8!v8%Fi2G!u~'!sJ%Gi2H!s8'!vn%Hi2I!s8'2!s8$Ii2J!s8'!wL%J!vb'K!s>'5!s8$K!w4'L!s>'7!s8$Li2M!s8'8!s8$M!s+$:i2N!x<'!t^%N!s+$9i2O!s>'!tR%O!s+$8i2P!s>'!x6%Pi2Q!s8'!tR%Q!s+$7i2R!s>'!tR%Ri2S!s8'!tR%S!s+$6O2!{F%g00M^S3Xg00NjS3YQ1CO1S3Z!#AH$3Z!#G?&!#Mr'cO1S3[O1S3\O1S3]O2S3^!#9V$=Q!#Qc1AO1S3_O1S3`O2S3a!#Bo%!s[%b!#B_+3]!#B_'3^!#BT'3c!s/'d!#BT/3!#JK43e!#BT/!sk,!#BQ%3fQ1GQ1QQ1UQ1WQ1^Q1bQ1gQ1jQ1kQ1lQ1nQ1rQ1sQ1vQ1wQ1xQ1}Q21Q22Q23Q26Q29Q2:Q2;Q2=Q2>Q2@Q2CQ2DQ2EQ2HQ2KQ2LQ2NQ2PQ2RQ2SQ2TQ2UQ2YQ2[Q!#@T%Q!#@+1!tz&aO2S3g!w4$a!#@7&3h!#@71!#?f,!sB%!#?f,!#?=,!sB%!#?=/!#>n,!sD%!#>y$rQ2JQ2sQ2BQ2tQ28Q2uQ20Q2vQ1uQ2wQ1iQ2xQ1Pfa!#=|$3iQ3cQ2yQ2zQ2{O1Q!#=h%Q2~Q!#=T%Q31!#938EQ!#:d`Q3GQ!#:Z13`!#:Z$j!#:Z'k!slBjQ3;Q!#:G/Q3LQ3!|G%!~c%!}'%3!#8r+!#8S3!{-%lO2S3m!wx$l!#8S5Q3W!so$5i2T!}2&1!t/%T!}2%!}b%!~:%!s+$!#7h%!s+$;!s+$<!#7J$!#7DB!sR$?!#79$!#73H!#7,$!#7#H!#6y$!#6tH!s+$F!s+$G!s+$H!s+$I!s+$!#68%!s+$K!u\-L!s+$!#5l%!s+$!#5`%!s+$!#5T%!s+$P!s+$!#5<%!s+$R!s+$!#4|%i2U!w0'!t^%U!s+$T!#5<&Q3XQ3YQ3aO1S3n!#52%nQ!#4g+2ZQ3bQ3dQ3eQ!#33~!#33[2\Q1HQ2Z!#3$'o!#3$=o!#3$=o!#3$?o!#3$TQ!~y~!~yW2OO2S3pO3S3q!~|+r!soBq!~|g!tH%sO2S3t!yx$s!#DQ91Sp,2HSO2S3u!s|$!#=[$!~}~!~}~!~}~!~}k!s+$!~q92ZO1S3v!~q&vQ!#@Z0!#^Q%@O1S3wO2S3x!#3,~!#3,e!#?:%xO2S3y!uI$x!#38'z!#38=z!#38=z!#38?z!#38~!#38~!#38+!xI%{O3S3|!#38'}!soB|!#?6g!tH$~O2S40!wt$~!#?67!#3'~!#3'~!#3'~!#3'~!#3'23xO1S41!#3'$41!#3'82Q3\O1O1S42O2S43!#30~!#30k43O2S44!uN$3!#30&45!#30<!sB%!#308!sB%!#30:!sD%!#30~!#30~!#30$42O2O3S46!~U&!siA46!#3&f!ye%7!z;&7!#3#~!#3#~!#3#~!#3#~!#3#G43O1S48!wj&8!#3#:2FO1S49O1S4:O2S4;!#3&~!#3&l;O2S4<!uQ$;!#3&'=!#3&==!#3&==!#3&?=!#3&~!#3&~!#3&,:!#3&$>!#3&H>!#3&g!ye$!#|K%4?!#3&~!#3&,1!#3&M1!#3&M1!#3&M1!#3&~!#3&p;O1S4@!wj&@!#3&:!$7H+ZO1S4A!$8J'4BO2S4C!#39~!#39lCO2S4D!u`$!#|l'4E!#39=E!#39=E!#39?E!#39~!#39~!#39,!#w0$4F!#39HF!#39g!ye$!$-x%4G!#39~!#39~!#39~!#39~!#39HCO1S4H!wj&H!#39>3Q!#31-IO2S4J!#31~!#31lJO2S4K!uX$J!#31'L!#31=L!#31=L!#31?L!#31~!#31~!#31,I!#31$M!#31HM!#31g!ye$N!zE&N!#31~!#31~!#31~!#31~!#31HJO1S4O!wj&O!#31%g00P<S4P!xE$ZQ!$-u%KQ3Xf0!sQ$f0!sP&i2V1z!uz$VS4Qf7Q1>Q2W!$M&6!s%A3!s%CdO1S4R!#4Y&!s$KS4S!s,%TO2S4Ug00PXS4VQ1CO1O6!v$,4U!ux&U!#6'&!us&nQ!uL'1pQ3a!$>q$4WQ!sw%XQ4VQ3a!sr2X!sr&X!sr2v!sr+2]!sg&YQ4VQ2Z!sg2Y!sg&Y!sg$S4Z!sj+41!t^0x!t^&[!su&\!t^$x!su2\!su&\!su&]!su,8!su/43!su&^!su&_Q4VQ43!su2_!su&_!uU14@!sr0;!sr&`!sr&a!sr$;!sr2a!sr&a!sr2H!sr0!$D'%4b!sr&c!sr$!x13c!sr&c!sr2O!sr0J!sr&d!sr&e!sr$J!sr2e!sr&e!sr&!$ZV$Q!$Y9+<!s/$F!$YB$!$U[8!s%%yO1S4fO1S4g!zW1h!|u$R4S4iQ2XQ1H!|F$!$/\1!$PT$4jO1S4kO2S4lO2S4mg00ROS4n!$G>$Q1m!vB,oQ4D!$Ff+4b!$HB14p!#=h/!#>$/!#=t$!#=hK1m!yH,qQ44!tD-^!tD3r!#>>A1m!|k,sQ3g!sr-WO2S4t!su1u!#>o/1m!{p,vQ3y!sc-[!tW3w!u,$!xs'xQ4K!sT-d!sT3y!sT$!{1'zQ4<!sT-`!sT3{!#@C$!#@O$!#@I5V!#@'<!sB%!#@'8!sB%!#@':!sD%kQ2lfM!$0A$4|Q2JQ2tQ2BfU!s9&}Q28fX!s3&~Q20f[!s3%50Q1uf`!s3&1Q3cfc!s3&2Q1Pp-0!#@RY!#@G9?g00S0S53!sE7f3O6S54O7S55!#A9+J!#?cBi2W4__p!$=u$W!u%'`Q3Rf1O2S56Q3!$`P-4!s+$Wf0Q1H!$9,%~O2S57!$Az,3S5!#<H$5i2X!$+Q&!$;K$Xi2Y!s8'!tU%Y!#<Z,7!#<~,!#=D$M!#@:=!#d\~!#d\~!#d\~!#d\,!s+$Yi2Z!w6'!$AG$Z!s+$Xi2[!s>'!#Dn$[Q4oQ!#57m4qQ!#4gC4sQ!#4<14vQ4wQ4xQ4yQ4zQ!~tC1O!~t=!sB%!~t9!sB%!~t;!sD%!#L+$!~m,Q!~f$Q!~_$Q!~X$Q!~Q$Q!~J$!~D3g00STS59!}]&!~N'!#KAB!$Nh1!$le&O3S5:!#KC'!~,9!u,$!s1$5S5!yn%X!xr%!y8-!|p~!|p~!|p~!|pe!s+$!|d&!s+$[S5<O4g00T2S5=!#?L%4lQ5<!|qIDQ1EQ4kO2S5>!$H=+4k!#B4$1IQ4l!$H='5?!s/'@!$H=/4k!$H=35A!$H=/!sk,!$H=%5B!~&0!~H5!~<~!~<$-0!#;wZg00T^S5C!#<;N54!}DB!$Yn1;O2S5DO3S5EQ3G!#Uo&TO2S5!#ax&O7!t;<!#=H84O6S5G!tVA!t=&C!#VL+7S5H!#=w+!u:@I!$]c$UBS5I!ss$:!#3f/4j!#3a$JO3S5!#WV'!#>oA!s+$Wi2\4__p!$Ux$\!x&+g00UeS5LQ2`f1!z$$>f0!v[&M!vM$O2Q2`f2Q1KQ5MQ1~O2O2O2S5NQ1HQ3Ug00V?S5O!|B%O2S5P!#XD0!#?f$!s+$\f0!t1$!#S5s!s%2!sh449!#KT/5QO1!s$aS5R!$mW&5SQ2Q!s3$fOO!#Ak$!#=7$!#5I~!#5Ici2]!#?5&!sV%]i2^!s8'!sz%^O5O4Q2`Q2XQ4mO2Q4iQ4tQ1HQ4W!xY&TQ4n!#L9$!#6$G5>Q5@Q5AQ5B!#@#~!#@#,!#e4$!#4o3!#@#43g!#@#<!sB%!$=N9g!#@#>!sD%!#@#Df_!#KL%UQ5?Q52Q3cff!s9&V!#K_^!#Jx-k!#3/H!t:&56Q3m!}~5Q!#JH&!yK%!yi-!z%%!#@D~!#@D~!#@D~!#@Dy!s+$!wH%^!}5~!}5~!}5,!#J6~!#J6F!}-,Q!}#$Q!#H_%!{G~!{G~!{GHS5!$_#$!{J~!{JqS5XO4Q5=!#9g&lQ5X!{^U!#GX~!#GX'!{^;!#GX\Q!#DqKjQ3;Q!#DKQ!s+$!#DC+Q!#Cc%lQ!#CSA!#A2,P!#A2~!#A2p!s+$!yk&!#@r&4tQ5T!#@r$2^Q1HQ2]!#@r%YQ4n!%/e$!#6c~!#6c~!#6c&!wy$!#ei:\!#ei=\!#ei?\!#6cZ!#@dgr!#@dSt!#dL;1S!#dK%Z!$at+3S5!yG%5S5\!yP-!#8b~!#8b~!#8bA!uS%!#A-~!#A-p!#8b&!}W&!#8b~!#8b~!#8bY!#Y7~19O2S5^O3S5_Q3GQ!#Y+F!#XiB_!#Xi3!#:sIq!#:sf!#X32!uW$`!#X33`!#X3'Q!$mu$!#WxD5R!%NZ$Q1op,1SfR!#;S~!#;S~!#;S$2^Q5Y!$#9&g00V\S5aQ1>p,4lastQ2AO2S5bQ1tO2S5c!wh$P!w%$af0!sD$Q5a!sS'!sK%dO!wb%V!#e%H!}6-!#<?5!#<3v!#c^+!}Z/!#V#5!u_&Q5c!u`&dO3S5e!#<I<!sB%!#<I8!sB%!#<I:!sD%!#<I>f\!#U|%fQ5?Q5UQ1u!#L5/!#3]A!}&>g00W9S5g!ud$g!~~1!#oX-d!#bp$hO3S5i!sA1\!sA%jO3S5kQ5hO3g00W\S5l!sx'=Q!sD%m!#p9A!~5%!y~/Q!zO$!z+&S5n!y}&o!z<'f0!s8&pO3!}l%f0!zP&O!t%%!#Wh:!$<@-!#=cJ!$<4~!$<4~!$<4~!$<4,!s+$!#=`B1aQ!#3Y%g00XCS5q!s6%Q11Q14O1Q5cg00XgS5rQ!$Ap'5!$4u%5c!s`$O2S5s!sD$HQ1t!sD&K!sD$I!$5;$!#4'~!#4'~!#4'$5s!#3m=s!#3m=s!#3m?s!#I8D!#3fX!$/TP!#>y?hQ3GQ3=!#3/%S5t!#>pA=Q3;Q5!%9p'5uO7S5v!$JIe5k!$J3G5k!tO0!$J3H!{>%2Af0O2S5w!%L]%tO2S5xO2S5y!{`-a!%/5%AO2!sI&z!{r&z!{r&!#@B-!#5T'p,5Hlas!sW${!tN$!#5_~!#5_~!#5_~!#5_~!#5_AO3!#AY~!#AY~!#AY1bQ1>Q5O!#7i,O2S5|Q5cO2O3S5}!#4z=}!#4z=}!#4z?}!#4zz!~K@iQ5l!#AW%!#}O%j!#M]&!uq,~O3Q5kO3!#@{Rn!vg$|Q5oO2!#@\~!#@\~!#@\~!#@\~!#@\YO6O6!x,%g00YAQ1]!wu'2S60!#JR$61eQ61g00ZIS62!xX$d!sW%ZgS63!xl&1af0Q2IO2Q1IO3O!$C=$V!$Nl%1>!sZ$IO2S6!yH$!s]'f0!sU2!#3X~!#3X+!$c&-!#3d,!#3Xc!v++64!uN&S6!%/e=6!%/e=6!%/e?65!#3E/!$c=$J!#3EF!$Irr5tQ54O7S66!#@B&g00[@S67!#@GU!#4G$m!#N]/2FO1S68O3S69O3S6:Q5lQ3!$?[&O6!#e-O2`Q5wf1O2S6;!zw'>Q5af1Q1tO2!za&<!x'$g00[dS6=!$Ou-!#ec5!#V<,6>!#@K23S6!~p%!#5Nn!$#n~!$#n~!$#n~!$#nR1a!#4@&Q5q!s1%g00\AS6@!#O+$64Q!#O#-64!#F3$64!s[$O2S6A!sD$HQ2!sD'K!~U&!#O#~!#O#1!#4w{A!#4d=A!#4d=A!#4d?A!#4dZ!#4aX!#M^g6:!#M^G6:Q3;Q69!#M^O!#M?-6<!yx&<!yx&!#3x-Q!#Lr~!#Lr~!#Lr~!#Lr~!#Lr~!#LrV!~G{!#I1%d!#Lr%2IQ!#5W%O2S6BQ64O2O3S6C!~m>C!~m>C!~m@C!~m{!#Lr?m!#Lr269!#Lr%!uq+O3Q6:!#LoTpQ1>Q6B!vj$p!}|&!#Lw~!#Lw~!#Lw~!#Lw~!#Lw^60f0O6i2_1E!s<$_!#IG+1aQ6!#LN$S6D!#IR%g00\_S6Eg00]@S6Fg00^HS6Gg00_NS6Hp,1Mg00`bp,1Rg00af!#MM$bCS6IQ2y!$sj$!s1$Q3x!s/%!#D~&!s3&1!s=,bits!s3+hold!s`&4Y!s/&2Z!{z$yO1O3!s$1S6Jg00bcS6KO3g00cjS6Lg00dmS6MO4S6NO3S6Og00f1S6Pg00g9S6Qg00hAS6RQ!s%~Rg00h`S6!$}g$6TO1S6UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO1S6kO1S6lO1S6mO1S6nO1S6oO1S6pO1S6qO1S6rO1S6s!$T~/4j!$S%'6tQ6ZQ6Q!uF$!sQ$uO1S6vO4S6wQ6IQ6FQ!vs$i?Q6v!&Q[$6xQ4T!sW$S!y^$jGS6yQ1IO1O4S6z!s\%g00kOS6{Q3Ng00lWS6|Q!sL&Q!sT-}!t2+!t,$IQ6V!t\'!tW$~O1S70O4S71!sP'{g00mIS72Q6|g00miS73Q2Gg00o1Q1]Q70O2S74O2S75!t9-76!tg'109g011AS77!t:'!s%+!t>$8O1S79O1S7:O1S7;O1S7<Q1I!#\V'3S7=Q77Q6sQ6t!vy1RO1S7>!v|&7?O3S7@O2S7A!u_,!sr%!v^&!tp/B!sJ'!v4/!x%124!x%+7C!x%$!#^<$!$YG-!s2%3Q!tU%S7D!$Xc/7EO1S7FO4S7GQ2zQ6F!uG%HO3S7IO3S7JO3S7KO3S7LO3S7MO3S7NO3S7Og012GS7PQ!~~%!&-c$FAQ6tO2S7QQ6ZQ3xQ3xp,4C344Q!#Yh$3x!#9]+3xf0!$$4O!$=A~!$=A9!#?eP!ug$O3S7R!#?M<!sB%!#?M8!sB%!#?M:!sD%!$M4W!#?M]3|Q5lQ!%lq'!#?&J1>f0!%l7$7SQ7S!#>|-1S!#>yA!$W:~!$W:~!$W:~!$W:~!$W:&1aQ3x!%1[%5OQ2Og013QS7TQ6ZO1S7UO2S7VO2S7WO2g0141S7XQ3xQ7Wg014TS7YQ2`Q!%va'7WO2S7Z!%=&$!%vw+!t-,!%~Z$7[O2S7\O2S7]O2S7^g015?S7_Q3yQ7Z!s+$]g015hS7!sn$3yQ2np-0Q3yO2O3g016NS7a!{L$!t4$2yf0i2`1x!wm$!#X'$yQ2yg0173S7bQ1H!x%%O1i2a1y!sM$!&dR$`S7c!}~%Q2n!~2%O2Q7WQ7\g017QS7d!t6&!s%/1M!tB$!t=&!s19!sJ$!s%$n!tY%87S7e!tg+8ZS7fQ1M!tg&4O2i2b1m!sc$bi2c1n!s1$cS7gQ1EQ1E!tn&1EO2S7hQ7VQ7[Q!tl85O!tlE!sJ$!tl+Q!tg'Q7fQ5O!tb,!t]%!tX'i!x2%!sZ&!x;%jQ7U!yQ%9>S7kg019cS7l!t\,7TQ7T!tT:7l!tN'Tf0O1!t>&`S7mQ6ZQ2OQ7jO<S7nOBOBS7oO<O6!#90~!#90K!$yI$!{/%p!$yI+7[!$yI'7\!$yI'7q!s/'r!$yI/7[!$yI37s!$yI/!sk,pB1!sF$t!#:S^7^!#:E=^!#:E=^!#:E?^!#:E'2sQ7q!#Rl%2uQ2BQ4~Q28Q50Q20Q2xQ1ufb!$;W$7uQ5?Q5VQ3cfi!s9&v!$-p\!%PrD!&$XG!#^EQ!%P2$!&$C'!#^=5!%Ox&i2d!$qs&!#7r$d!#70,Z!#7`,!#;R-!#8J$!#8\$L!tD$!#;R~!#;R~!#;R~!#;Rg!s+$di2e!wl'!t@%eO4O3O6O8g01:BS7wQ2|g01:\S7xQ3BQ1Z!#H$&yQ7!%=<$Pg01;?S7zQ7yO1S7{g01;aS7|!#G_%g01<aS7}Q1>g01=eS7~Q6NQ6sO2S80!#Gu$81O1S82Q6ZO4g01>iQ7yf0O2S83O!#U/%g01?KS84f0O1Q!si&vO2S85O3O2i2f2bs!wo$fO2eQ6G!#I,&6NQ6wO4eQ6EQ6FQ6OQ6zQ7Ng01@HS86!sM&!$Ya$9Q3xp,2Zs!#H|~!#H|~!#H|&1!&Cm=1!&Cm=1!&Cm?1of!$_?~!$_?B!#lpD!$<|+8!$TAIS88!$_o+1K!&aa$2S89!#y<4S8:Q!$_`&!|X-!#IN~!#IN~!#IN~!#IN~!#IN5S8;!}g~!}g~!}g-!&y=$9O2S8<!}r=!sB%!}r9!sB%!}r;!sD%!#SbX!}l2!%E%U5^!#SdA!tn$!s1$!|j~!|j~!|j~!|j~!|jH=!|j&!|^0!|v-!|j~!|jjK!%v6'!|n$>!%dv$8?!|v>?!|v>?!|v@?!|vS1P!#J4$!$7Vs4Q3DO7S8@!#<1H!$j&%!$77,3!$^n$8A!$i\P!$7#&f1Q3SO2S8B!$iX%1!wG&C!wG$!$6f9!'8e'!$uH-8D!t6$!~z~!~z~!~z~!~z~!~zHE!#<f~!#<f~!#<f&2`Q1K!~z$3x!$pm%xQ8>O2O2S8F!#3#=F!#3#=F!#3#?Ff!#i[y!$5OV=!~R$!&We'8G!#V3F5_!#V3'!$\0If0Q7!~i$HQ1HQ7SQ5`!#V8%!#jQ~!#jQ~!#jQ~!#jQ~!#jQQO:Q7wQ!#UC,Q7{Q!#U1'Q7}Q1>!#T<&xO2S8I!%W8$8JO1S8K!#xG&O4Q!#Tx+Q!#Ts0!#xa%2S8LO3S8M!#dB%!#Tu5z!#Tu0}Q7M!#gJ&IO2!t''LQ8LO3!sb3}O4eS8N!se,71Q7L!#w[/!u_Af1O1Q6V!u@7!$2N&3!u1,!s-$VQ!#y4+3xQ6V!$JS'!s,&3C12!tQ%!$zg'!#se%!s6&!#y6~!#y6~!#y69!uv1O3S8!%GL=8!%GL=8!%GL?8Of!#y>~!#y>:=Q5l!#W%+!#y>If0!xR%!$90N!#y5~!#y5~!#y5~!#y5~!#y5+!$U['!#x1,7TQ6VO1S8PO2S8QO2S8RO2Q7X!sS'8RQ!#y-$1K!'H~$!$_]%8S!$VU,8RO2S8!&7E%!s@0!t:/11Q1YO1S8UO2S8VO2S8WO2S8XO2S8YQ7_Q8SQ8T!s+$XQ7!sp$8S!#yC%8SO2O3Q!#y>2!wq$`Q1HQ7c!}W1!#6[$!u#+Q8RQ8WQ!#xn^!#x%'7hQ8QQ8V!#wv_!#wE'7jQ8PQ8UQ7kQ!#w0KmQ6VQ8U!#98%!vp%ZO<S8[OBOB!#vx~!#vx'!#vT$8VO2!#vQ+!s4%H!s1$W!#vQ'8\!s/%!#vN/8V!#vN2!#vK/!se,!#vK$!#81~Q2bQ8Y!#7s=Y!#7s=Y!#7s?Y!#7s6fTQ2qO1Q8\!#vp4Q!#vi,Q!#vb]!$VSD87Q5u!$UWN89Q1H!$ba%S8]!$UQ>!#v-F!#5=$!#8K~!#8K~!#8K~!#8Ks!s+$!wZ%!#uz'Q1>Q3x!'Tn$8^g01A]S8_!&xE$8`O6!#GaE85!se&aO1S8b!#E79!#GQ%70O2!#E;-!#Fb171!#GF/76Q7Kf0!$LH+!sk&5O2Q8LO3O1!sf36!sf1AQ7J!#GG%4Y!{&$L!#Zg$Q4Y!$y<,8cQ7Q!$dD$!$@q&7?O2S8df0!#OK$!#F>X!%L2Q1X!$Nv&!$_M&0O2Q2M!s4'DO!&=E/!$Yeq-0!s%>!#:}26IQ2{g01B>S8eg01BjS8!$P@$1CSS8g!sJ$_O2S8hQ!s?$Q!s:&\O2S8i!s4'SO2S8jO3O3g01D<S8kO2S8l!t,%Q!s/~!s/~!s/~!s/&e!vq'!vz2[O2S8m!s:1XO2S8n!s:1WO2S8oQ8jO3S8p!$S}$Q!wA%q!t2=!t#2YO2S8r!sk$!sf-s!sf'!s/5e!sf1]O2!s7'!x}+!#Sp%2S8t!sz-u!sh'u!sq4!tb2ZO2S8vQ8n!sd-w!s['!uQ>vQ!u}%!sY&x!t?4!s/+x!s/4!u_5!sJ5!se+w!s/4!uA5v!s/'rQ8o!v{0y!sd4!t#+y!sv4r!s/'n!sm&!sk&z!uS=!s/5!sS~!sS'y!sA4w!sA4!vU5!wWk!sn5q!t:=u!t1=s!se4l!s/~!s/~!s/~!s/&!#FD%O3!s$~!s$~!s$k!#I<&g01DhS8{!}b$!s+$!'rC$3O2f2!s2&4O2S8|O4S8}f1Q!sR/!$$W%f5!sb05O2S8~f5!sE'O4S90O4!s7/O4!#w:C1!#kSU!&l#-!'r]$YO2S91Q3p!$na,!#KY&!t0\!&HV,!sr&87O8O8!t%C!%1_W!u>%3Q4fO1S92O2!%1K1!uFD!&?uO7O6S93!#oZD;Q5J!#o&,!tQA!%hcQ!th98O6S9!%h~H!vQ%!+2n%2S95!&C1&hO2S96O3S97!%i6I!t=A!s|$5RO2S98Q3GQ95!y/'!u;:9O6S99!vR~!vR1:O6!vON?O2S9:Q5DO3S9;!v?g!v4&:!v4B;O6!v1~!v11<!v1I91Q5^O3S9<!u~n1!u~B=!u~a!tP@;!z^1!sSA7!w}0!t`~!v2-!sSA<!t`~!t`+<!vBU1!t`L!%5mZ;!um,S9=!yQ;>O6!tQ~!u^,S9>!tQ;?!tQ~3;!w^,S9?!tQ;@!tQ0!xrW!#5g%!%o>&5FO3S9@Q5~O3S9A!#?E+!#9J'6tO2S9B!#?E,!#3cE!sc'7?O2S9CO3!yb$@!yb+O8!s$9!#dT@i2g4__x!#[v$gi2h4__x!sB%hi2i4__x!$8p$ii2j4__x!++s$j!s+$!%{b%i2k4__p!s\%ki2l4__p!s\%li2m4__p!s\%mi2n4__p!+,k$ni2o4__p7!s4$oi2p4__p8!s4$pi2q4__p9!s4$qi2r5__p1!#k7$r!#[?P!#\y$1>f2!+A@%!&sU'f!+@k1!#xk%5Q1IO3Q!%Jy&Q2`f7Q1Hf2Q4l!sf$!%~A$9!$;g%4Q4hO2!%~>+Q1KQ5Rf4O2f:!sU-<!sU&7Q1;!sU67O2S9Df=!sX-?!sX,9!sX09Df@!sN'!sI%9!s{$f7!#aH&f7!tc$f9!sM1:!sM%9!sM+9!t%$!tv,!sM+9!sM2!st$:!u%+HQ1If<O2S9EfE!tc&EfG!s0+I!su-Q1>f<!$,w$9F!#cI+Q1>f=!{q$!t5+=!{C$Q9FO!w_2!s+b!$@:&g!s+$h!s+$i!s+$j!$@R$!s+$\!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!&t{&FAQ2!x,$GQ5ZQ57Q1KQ8>Q1~O2!+M'&!+/Q&;O2!s>%!+H~%!#f9%!yW$!sV%_Q2^Q6D!&um%1S!t-&]f4fOfPfSfTfUp,3DZF!s+$Sp,2DSp,2HZp,2HSp,3HFAO!#l+$!&+f~!&+fu!s+$d!#ia&IO2S9HQ8_Q4YO1S9IO6!yi,!#jt%!z@$J!#j5,9KQ81!yf'Q80!#6+%LQ1>Q9J!s{&MO2!#l54A!#kM0BQ7I!#kM/!$3nF!$65=1I!$3o5!$cO32Z!$cO$8;Q8=Q!$C/~!$C/~!$C/62!+8s%2Z!$C/&9N!#zW<!sB%!#zW8!sB%!#zW:!sD%!$C/~!$C/T!+$$'9O!sVBq!$C/[!&-C$OO2S9PO2S9QQ1HQ9P!$C9~!$C9~!$C9~!$C9~!$C9^9HQ9I!#z^D9MO1S9R!#3t2!$Ba=7B!$Ba3HQ!$B4/!%;m'Q!%;@47CO2S9SQ6ZQ7EQ7Ep,4C488!#5s%7E!zw$!#{1$E!%;@~!%;@~!%;@:!ug$O3S9T!#4Z=T!#4Z=T!#4Z?Tf!$f\~!$f\<!#Jf$EO2S9UQ5lQ9U!#KO'!$fg99T!$fg~!$fg~!$fg~!$fg~!$fgHQ1a!zc$WO2Q7X!s1%!$@F-!xT&VQ1H!sN'S9W!#Hu%!s<+\O2S9XO2S9YQ7_Q9VQ9W!s+$XQ7!sN$9V!$?t%9V!$?tC!|C%!%5G&E!%9]&Q!%5-~!%5-Q7pQ7rQ7sQ!%3o`9!$<%=9!$<%=9!$<%?9!$<%+!%3oE!$;}6!~zC!%k2[!#3-,!#]}?U!%3k1!#3];!zD/!%3]$!#3m/!%3Dn!%_k~!%_k~!%_k~!%_kQ!s+$!$<<2!$;tE0Q7CO2O1S9ZQ6Z!$;q>F!$;q@GO4eg01EFS9[!#@I$O2O6!s$3g01EgS9\!$\7-!%Vj$wQ7OO3O4S9]eQ9]g01Fn!#AK&!sH$7GQ!%WF1!%WX'!%X,'!%Y\&Q!%ZN+!%Ws'z!t8,!%Vv'!s$3S9^f0O4Q!to09^O4S9_eQ9_Q4i!vg$xQ68O1S9`g01H<S9a!%c,$1I=S9bQ3B!'WL$9c!%Xk&YO1S9dO1S9eg01I`S9fO3O2S9gQ7}!,-3$1O3!wm&9`Q!sw%Q9bQ!sj%9!wh$hQ!s]'iQ7}Q4TO1O3S9j!s^=!%Z-%?!%8q%9k!sh+l!tG$1x!si%m!si>3Q!u0%nO1S9o!sg$S9pO2S9q!sj$!+vp$!sm$r!sm=4gO1S9s!se&tO2S9u!se%hol!&Uw$9v!se=3[O1S9w!u5+x!uw$Y!s^%y!u4>4O1!s[+zQ7}!+JF$9{O3S9|Q1SO2S9}O2S9~O2S:0O2S:1O2S:2O2p,2H9Q4iQ9jQ:2p,3H25!s5$mQ:1!s5$1!s5$rQ:0p,3H1!sS%vQ9~!sD$6!s5$yQ9}!s5$2!s5$|Q!$w&$7Q9fO4!s$/!u;-gQ7}Q80!y&2!xc$!$fa'4TO1S:3O2!sL2l!sL-QQ78O1S:4!sL4q!sL19O1S:5!sL4u!sL1:O1S:6!sL4!wR$9J!s<2z!sb06RQ7;O1S:7O1S:8O2S:9!sW$1SO2!s$/S::eQ::eg01J<Q6N!x=$6Ig01KDS:;!$CZ$KdS:<O2S:=g01LlS:>Q2yQ:<Q9eQ6sO4Q6IQ:=Q!s=,hQ:3!s=6kQ:4!s=6oQ:5!s=6sQ:6!s=6wQ7<!s=5!z:':8O4Q2zQ:=!#3v2S:?O3S:@eQ:@Q4iQ2`Q1_Q9!#e~%2!%We33`O2S:AO2S:BO2S:C!sM&8SQ6>O2S:D!s7$!#A:$!#@|$!#@f$!#EE&4YO2S:EQ4ZO2S:F!sB&!+\~'!t%%GO2S:H!|#%:IO2S:JO2S:KO2S:LO2S:MO2S:N!&{M$!t~$!%87~!%87~!%87'_!#DX<!sB%!#DX8!sB%!#DX:!sD%!#PNW88Q8:f0Q9Gp,2FA!#g\%3S:!#>}$!#OL~!#OL~!#OL~!#OL~!#OLB!{eG!{;/!{qM!{e~!{e,9G!#M?=G!#M?=G!#M??G!{e<0Q4~!{_$!&,v&28!&GK~!&zqC=!'_H224O1!#~='S:PO7S:Q!$#k':P!%6sT1Hf0!#t5$:RO2S:S!$c:$!,B^1!%6r32FAO2!~b2!zR%!&FQ~!&FQ~!&FQ~!&FQ~!&FQAO4Q4iQ:CQ:NQ4iQ3yQ:B!#e;~!#e;~!#e;'y!~v=!sB%!~v9!sB%!~v;!sD%!#;]V!%WWg}!'7pR4!$$74W!%Vr'S:U!xt-!#<z~!#<z~!#<z~!#<z~!#<z=D!#GV+V!,3c,`!$xV':!,Pw+:W!s/'X!,3c0`!%p%3:Y!$x\/:!,Pw2:Z!~M~!~M~Q2bQ:B!~M=!sB%!~M9!sB%!~M;!sD%!#G+W7vQ:W!~S\!%MyJ!+r\%!%My-_O1O3S:[!#dP&!#38N8BQ!%q>$!y22!#3@&!%ML/!#dp-!#3C~!#3C~!#3C~!#3C~!#3C5!s+$!#dp'Q4iQ:DQ:MQ4i!#Si$!#=g~!#=g~!#=g&8S!~@=!sB%!%+{9S!~@?!sD%!#=g~!#=g3!&ie+Q8!}UQ6;Q!%m^6Q!&gOA!#S`~!#S`~!#S`~!#S`~!#S`N!|m/!}36!}#~!}#D6>!}#=!sB%!}#9!sB%!}#;!sD%!}#A!&t,~!&t,,4Q5u!$Se-u!#RxT5xO2Q8]!#Rd8KQ2A!%@z'!%A?'!&r=&!t#$!#Rg~!#Rg~!#Rg~!#Rg~!#RgG2cQ:L!s/$!{n$!$Ff~!$Ff~!$Ff&a!}}=!sB%!}}9!sB%!}};!sD%!#;~Y!$XZ6!~42!$w<%}f1!$vt,:\!#G^C!$`?Z!$bh<6O6O7S:]!t#[>Q93O7S:^!sg[?Q94O7S:_!#>u/!$_#F!s+$g!s+$h!s+$i!#4p%B012\!s+$kS:`!wX91K!,g{&:aQ!$YN'4O2S:bf5O2S:!y{$:bf7O2S:d!s3&9O2S:e!sd&!sT$f!$XLW!$XF/S:gf0Q!$Wj&!$V~0p,1xfIp!$Vd2!#3P$!#AI~!#AI~!#AI~!#AI~!#AIf!#6Je!%Bbi!#6J4b!#6J=b!#6J=b!#6J?b!#6J/!&t{7!#6J^!#65D!#mxE!$;y'S:h!#4xB!#6'D!#5dD!#5E,:h!#5Eni!#5E9Hf!&q[%:jQ:cQ:dQ:eQ1Hf!'1+$!#4rfk!#4r@H!#4r~!#4r~!#4r~!#4r~!#4rX!#DR%gQ:K!s/$!~[$!#DR~!#DR~!#DR&!'kb=2!'kb=2!'kb?2e!#DRZQ:`Q!#>1?4bitsfD!#>4~!#>4~!#>4~!#>4~!#>4~!#>4d!|+|f!|+>f!|+>f!|+@f!#MX~!#>4i!,nH%GO2!#><'l!#><~!#><6l!#><l!#>9>GO2!#>62G!#>6f!#4tCC!#>6~!#>6~!#>6~!#>6~!#>6_jQ:J!s/$!~A$!#50~!#50~!#50&!-0m=2!-0m=2!-0m?2h!#>6|holdf?p!#UD~!#UD~!#UD~!#UD~!#UD~!#UD~!#UD`i!|+>i!|+>i!|+@if!#UDYQ:iQ!#PS?!|+%>!#9F~!#9F~!#9F~!#9F~!#9F^:FQ:I!s/$EQ4Z!#9F~!#9F~!#9F&:!,^X=:!,^X=:!,^X?:Ef!$'&~!$'&6!$t6V5F!%K|/Q54O!+HJJ:!%L^0!&s/H:m!#z$'Q1KQ4T!%6#$4TO2S:nO2f!%>k&!,R\&!s?$o!$7?6S:pf0Q4ZQ2]fy!#z9A!#35V!$u7~!$u7~!$u7~!$u7Q!~y~!~y~!~y,4Z!~y=!sB%!~y9!sB%!~y;!sD%!~y~!~yL!$Y^B9@Q3;Q!&i0'S:qO7S:r!#RE+q!$YNVQ:!-I3&S:s!s6$o!&iA=KQ4T!$i}%t!~I~!~I~!~I~!~I~!~IR!#>X%HQ1SQ4iQ2\Q:!$m|~!$m|uQ!+ck~!+ckvS:u!w$&:VQ:XQ:YQ!$R+~!$R+~Q2bQ:!$iK=:!$iK=:!$iK?:Gf!$R+~!$R+eqQ3;Q!$Qq_s!$Qq~!$Qq~!$Qq~!$Qq~!$Qqu!%,02!+eH%!$~F%g01MLS:vQ6NQ6rO2S:w!$^V$:wQ27!%g+&!$~t'!sO&uO2S:!&w7%:x!y;$!sO9~O2S:y!sO&y!+P5%!sO678O2S:!+P^%:z!%>a%!sO79O2S:{!sO&{!#kS$!sO8:O2S:!/70%:|!sx>;O2S:}!sO&}!,hl&!sO5:7O2S:~!sO&~!ul'!%-22O2S;0eQ;0eg01NP!%:3%:;!&^8$O2S;1Q:>!&^F%6rQ27!%+^$!s=0uQ:A!s=6~Q1t!s=578Q2I!s=69Q2GO4S;2!s@4:!sW9;Q3^!s=5:7!t[%2zQ;1O1S;!%;/4;4O2S;5eQ;5Q9fQ1SeQ1Seg01OYQ6NQ;3O2S;6eQ;6Q4ig01PbS;7!%;[,:>g01QjS;8Q3MQ7@Q72O4S;9O4S;:Q2`Q!sT2Q!sO&7Q!'qv$!%9P$!,sS%;;O3S;<!sj&=O4S;>!sjAvQ1IQ8UO3S;?!s]&@O4S;A!s]>=!sO&BO4S;C!t-@:8!t-,D!s]&EO4S;F!teA!'p<01e!'o]';GQ7?O3S;HQ3NO4S;IO4S;J!st=;D!sO&KO4S;L!%1G$;MO2S;NO2S;OO2S;PO2S;Q!%1B%!%Pa$!&V6%8!+Ii%;R!#=S-f1!'X5$;SQ28!#:l[!'IxQ!%|i&9BO3S;T!#:zV!'J$&!#U^$6!+]P3!#;%%!%0/&i2s6__sat!s~%si2t!s6%!#8k$!/+x$s!#f\~!#f\~!#f\&;!'rP=;!'rP=;!'rP?;Rf!$<z\!yfY!%&{,!&'QF=Q9CO3S;UQ3G!$=+,;V!yiP:!$rd$>f1!%t5$;W!|?&X!yo7!#=\$!#hO~!#hO~!#hO~!#hO~!#hOD!#>-'!%yO&9L!x5&YO2eg01S0S;ZQ6NQ7@O2eQ3Mp-0g01T5S;[!#6h&9O3g01TRS;!%O\,g01UVS;]!sK-S;^O4Q!su%;^O2n!vd'20101eQ;:eQ4iQ;>Q;Q!#78+!-+[$KQ1>Q4[Q;;O!+RH%;_!#4%<!%8R-vQ4wf2!#7^%`Q20f5!s3&aQ3cf8!s3&bQ1PQ:mQ!#d7$]Q4[fK!#Xl&i2u7!#5f$!wZ%ui2v!s7&!wM%vi2w!s7&!{J%wi2x!s7&!sj%xi2y!s7&!,-5$y!sN'z!s=&!x,%z!sv'{!s=&!xh%!&q=$u!#6q~!#6q~!#6q'!%DY=;!%DY=;!%DY?;_!#6q~!#6q8r!#6qQ!$5^$;;O2!&::$!%aw+!#6sOs!#6s'!{o+!#`x>\O2Q4[fz!#`u~!#`u~!#`u~!#`u~!#`uK!#6~+J!&1O+I!xK,O2e!#6/&<!#6~'Q!#6y+=O3Q!#6t-Q!#6o+=O3S;c!#6o+c!#6o5>!#6o$AQ;P!'>v/2`Q:a!t]&3xQ8U!#6s'd!&1V'!%=>$;d!#3X/;SQ20Q!%7}%s!s+$!#D\~!#D\~!#D\2d!#4i=d!#4i=d!#4i?d!#4i~!#4i7!#_2K!#4i$|!#4i%8UO2S;eO3S;f!#4o\!'Y/&Q3~!yl,!#_SB!#D_~!#D_~!#D_~!#D_~!#D_>8^Q8`!-E/'1IQ8a!#4g+5!xB,!#4g,?!#4g6@!#4g<@O3S;g!#4g+g!#4g5A!#4g$CQ;O!&?o/!#4g'8c!#4_%h!#4_-:EQ;h!#42;!#4+/!#3r-[Q2_Q;`Q20Q;aQ5?Q;bQ3cf;!'7W$!#Df-ZQ2]fO!#<]/v!s+$w!s+$xi2|!#C^%!|8%|i2}!#Sa$!x'%}i2~!sG&!y8%~!sM&30!s=&!|j$3!sC%x!s+$y!t/-!#Dm%!#6k~!#6k~!#6k'!$E,=;!$E,=;!$E,?;h!#DV~!#DV_!&XX$!#DC`Q:o!&PO,!#DI;!#~8${!#DA~!#DA~!#DA~!#DA~!#DAK!&@x&!#6`'9M!#TI%K!#6X17=!#6X6B!#6X<BO3S;i!#6X+i!#6X5C!#6X$FQ;N!#6X%2Z!#DA22Z!#>M%j!#6c%kO2S;l!#6f+2\Q;k!#DG5!,et%!#DG~!#DG~!#DG8k!#4Z=k!#4Z=k!#4Z?k!#DG~!#DGfqQ!#D<$m!#a}1n!#D?Ys!#K,-o!#DB~!#DB~!#DB~!#DB~!#DB[S;pO4!~s&1!x&$qQ8_!&+T$;r!#4v-1>Q:9!sJ&s!#Dc':9!#Dc-S;t!#Df'D!#546E!#54<EO3S;u!#54+u!#545F!#54$JQ;MQ!%~q%!tj&!&O6$;GO2S;vO2S;wQ;RO!&hR&!#t,$2S;xQ!/vX%1V3S;y!&7s,;vO1S;z!&7k$3NO3S;{O2!#4>/!#42-;SQ2Jf4!#b\%|Q28Q!$K/o?Q:P!$J]-!&@f[!#]Y2!v@$}O3S;~!~R'<0Q;V!,SDK3RQ:!vx,!#tC&!s~$<1O2S<2Q;X!#@K0f0!%q|-!s{%5i31!#Ga$3pB213!#tZ%!s+$!#9Q%i32!sH%!#G[$!s+%1!xp$xQ;{!w44!&P7O;}Q3GQ9!,p7&!uq;Q;x!&C=&g01W3S<3!yK';vQ6!$T`~!$T`~!$T`';w!#;E=w!#;E=w!#;E?wf!$He~!$He6!#}+,<0!#|LR<!#|=>!s+$!#:O~!#:O~!#:O~!#:O~!#:O;!#EF~!#EF~!#EF&!#;}$;v!&iG$<!%8l$S<!,N%=<!,N%=<!,N%?<5f!$$[~!$$[d;~Q3pO3S<6!#SF]!$$X%Q<!/n7$!#br:!$$S~!$$S~!$$S~!$$S~!$$SHQ7Yg01XBS<7!,&2+Z!#E5%!&D2%!|8%8Q7a!$=6%<7Q7TQ1Kg01X\S<9!s`+!sX+!+0R$!&|%'<:!+nK,!#=I~!#=I~!#=I&<8!#32=8!#32=8!#32?8!#=IZ!#Bf`5~Q3GQ3p!#BfB<8!#Bf&S<;!yX-!#mn~!#mn~!#mn~!#mn~!#mn89!$JZ&;vg01Y>S<<Q68f0O2S<=!$J^$<=!#;?%7UO2S<>O!&Uy$WFf1g01YhS<?!sj+Q!se%!}q$@O2S<A!sh$@Q<>O2S<B!#KE$!s<,4O2O2S<CQ7_Q<AQ<B!sB,!#<[%!+&P,OO1S<DO2S<EO2Q7bQ<AO1!&le@<@Q<@!#3\%!t_%FQ<>Q<E!+,R9>!+,RE>!sV'!+}T31!zb&!+}T3<GQ;v!uE$!sZ$;vO2Q7UQ<DQ7n!++O$f0O4Q<C!%3^~!%3^~!%3^'!xv1QO2S<!/Od%<HQ8dO2O2!#5[<!sd2VO2S<I!sd&I!sd-!#5}8!sd2[O2S<J!sd&J!sd-!#6G:!sf2`O2S<K!sf&K!sf-!#6iX!%C17!'ac-2O2!%ij/<L!${2v;~Q!'OA-S<M!#p/A5Q3;Q<!/s5&!#X$D!swI;!&qk&!#DbIg!v_'!#Wb$>f0!#W_%N!${s$Hf1Q1>Q<N!#?Z%!'G9$!sT%<1f2!sJ%2Q;W!$MY7gf0!xd&lO2S<Pp,2FAfj!#qb~!#qb~!#qb~!#qb~!#qbHi333Hx!y@$33O2i343Hx0pB0134i352!s2&5O8!$ax2Q!&rW$!yP%QO2Q;Y!y<%!#b=&Q!#b8/<QO1S<Rg01ZOS<SQ5aQ7?!sd$O1!#bJ%!#ru%!#dG/HO4!#dn4I!#dn<IO3S<T!#dn'<T!#dn5J!#dn$LQ1S!#r|2;l!uV,8UO2S<U!uC6f0O1Q!u:%8UQ1IO2O1S<V!u=-!yA$!#sL$`!#sO$!#=C%!su59{!+2|$3NO3S<WO2!#9k0!#eD2Q;|Q2!#QMY!,2|ErQ;n!,2RN3tQ;!%/s1!/[D/!#cX6p!#cN1<UQ<W!#Gf`!#fd$;e!#GfCU!#Gf&Q!#cI+2ZQ6VQ:uQ;pQ7YQ!#NB-V!#NB0!y%%X!#NB4Q!#N=5<:!+E`%8Z!#N,~!#N,~!#N,,X!#N,=X!#N,=X!#N,?X!#N,~!#N,B!yEFX!#N,+!#6G$!#N,~!#N,~!#N,~!#N,~!#N,G2ZQ!#Mv02ZQ8PO2S<Z!#Mv&Sf1Q!#Mq'2Z!#L-%[!#MQ&ZO2S<\!#7J%!s<';j!#Mg$]Q7_Q<[Q<\!sB,!t3%!#L8,8UO1S<^O2S<_!#Mg%[!#MgH<FQ<ZQ<_!#M\_<G!t^$Z!,KY&ZO2Q8PQ<^Q8[!#M'-]!#M'~!#M'~!#M'/p,1SQ!#Lz->!#LzE!s[%!#Lq,>!#LqE!s[%!#Lh,>!#LhG!s]%!#L_,>!#L_u!#LCx3qQ!'t^M!#KG$m!#L@K!tIA=!tIT!'XY,!#LjU9P!#L`/9P!#=x%`!#L`+f!#L_,8C!#L_<Pp,1S!#LT~!#LT~!#LT~!#LT~!#LTJp!#LM%pB013!xw$!#L@';qQ!$1X&;tQ!#Hq87}Q;sO1S<aQ!#I\/!#Ks2D!#Ks6K!#Ks<KO3S<b!#Ks+b!#Ks5Le!%1@3g01Zo!sw-!%,=$!sz$O2S<cQ;9Q6IQ<cQ;=!s/'@!s/'B!s/'E!s/'I!s/'KQ2zQ<c!'3%3<dO4S<eeQ<eQ6EQ:;!s%$<Q2yO2S<fQ7lO2S<gQ<gQ:;Q!s7$p-0f0!sM+p-0f1g01\8S<hp,3RNGQ:>Q9`Q7lQ!+yb,f1O2f0O2O1f!,a?$361si371k!zG$12a!#@D$136137!s:&?!s:&2a12c!z{$?S<iQ:>!tX%Q:>!tS%!,tW$O4Q6ZO4S<j!ul$g!sN7xQ4TO4!'^}+S<k!sS=vQ1IO4Q6VO4S<l!sN=sQ;G!tK+m!sN<7<!sv&!tK,n!s{?7C!s{+o!sN<:8!ts/p!xU$gO1S<qO3S<rO3S<sO3S<tO3S<uO3S<vO3S<wg01]=S<x!wy%!'t7&Q!,u;$7Up,3FpF!#f9&UO2S<yQ<;!#>R/;S!$7{E!#8y[!%+7'!#|UGTQ3p!$n7$!$~C+6O3S<z!#:],!$7bE!'jm+6tO2S<{!#P3%>Q<{!1AT%>f0!+=n$<|O!'j|/2FA!'j}/!#Rw/O:Q!|-5!,XM%O2S<}eQ!s&'6EQ<gQ<iQ<kQ<vQ!wj'Q1>Q1q!%];$<~Q11Q18O1S=0Q4\!#QW'7!-$G'O1S=1p,4FpSs!x6&=1O2S=2!#Mvf5~!#MvB!#Sa,!#zE'!#N0'=3g01^HS=4!'uS$NO2S=5!-1H,NQ1IO3S=6O1S=7!s<%!sQ%!-`]$NQ1qO2!1J@&!sf%8!-77%000S=9g01^iS=:!sG-;Q1OQ!#[J'=!0T3%=8!sE$!#>;&S=<g01_PS==!sa->Q1H!td&2S=!#K3$!s7$!sl%K!sl$!,dI,S=@g01`7S=A!sl-BQ=!-Z0%Q1q!uX$!sT'Cg01`]S=D!sT-E!sT,=8p,1S!sU,FQ1q!s>%!s+$4Q!/|<%Q!vJ'!s7$!vI'4[!vI$!sK'S=G!vH,Q=:!sc+!v<0!0Cv%=G!v<0Q==!t:,!u}/G!u}&G!u}0Q=A!sU,!uC'4[!uq-Q=D!sH5=GQ3x!sH+4[!s:&2yf5!{1$oQ!1EE%!th$Q1OeS=HO1S=IQ!$Tu%Hf0!sD&S=Jf=Q!sE%K!uV+f!xk%f!xj'S=L!%&LG!#O$1!+U;%!+\s'o!+`-0VO2S=M!s:1U!+a>&g01aCS=N!s1&!%CT$!-B~'=OQ8tO3g01bM!sH%c6!tC$OO2!+cP$=P!#=\&Q8kO2!tZ4!+d3&!t0$Q=OQ=MO3!tZ1T!+br+tQ!sv3!#3+%O3O3S=Q!#qA1!s+&|f2!#q@+!+TY+~f3!+T$-S=R!#L<w!$I5$!+Ji$yO2S=S!#9%G=SQ3;!+SY+O7S=T!#LJ+!tn:!s=9!+SfV5!-]{2S=U!$W?O!+TN&!y@'VQ3{O3!-lk3:Q95O3Q=SO3S=W!t<'!+V1C!wP]!+H$J1!wE2!wBZ!vTK=V!v963=O3Q9!'Bd+!v6/!uwV9@Q!+C/-5FO3S=X!#@OM=XQ5~!#@O-9@!$QF%=!+y8$!#Rh+O8S=Y!&=D[jQ!#4q12`Q:f!&<}$!#5a&ZQ=6!+@O'S=[!#:Q&>f4Q3wO2!#9P'f3O2f6O2S=\!#7T'!#6`'!1b5$f5!#7L&!sn'f6!sf,4!+?]$!sc3>f4!#@v$=]Q1>f5!s3&^!#Bk'=^!$lx,1>Q=]!vF%!+>81S=_!s5/!#U--!s+$!+=c/f0f9f@p,1Sf:fAf8f?f7fFO9!#CX,!$t>;!s+$!%9z$!$`S$>i382r0pB2138i392q!s2%9i3:2H8!s2$:i3;2H7!s2$!#SK$=!sb%!s+$@i3<1r!sC$<i3=1q!s1$!sH%A!s+$B!s+$C!tD-E!#E<8!,Hb,O2S=`eQ!s&'!#EA+lQ<u!%/I/!#O46f0!,G7%!#u\&S=a!#Ev'p!,vN'Q6VQ8Pp,3FpS!,6j&PO2S=bQ<Y!$jT5!#JaW!,QnB!%'L$!+5eR8H!yx&7S!$`E$!+5YA!#IZ2!$~}&!wL6!,+X$O2S=ceQ!s&'!wG,mQ<tQ!#NN3!$Y9$!#NN'!#NC~!#NC7~!#4rG!$Kd$!#N&W<N!~3%<OQ!#Mfd<R!#Mf&=deQ!s&'!w&,nQ<s!%&,/!{K=!|?,!{P%!#NE+<~Q=0Q4Y!#N2'!#M}+=2Q=3Q=5Q=9Q=;Q=<Q=>Q=@Q=BQ=CQ=EQ!#I/4!1hb%!#I/+2Z!#I/+2]!#I/$!1i/&=e!#I/0!sc'!#I//!0L7%=e!#I/3!t:+!#I/-e!#I/%e!#I/3!sU+!#He&2]!#I/1!sH4=eQ2Z!#7t+]!s:'yQ=IQ=JQ=KQ!#H7=!%,v;!#:P0!#Ec,!#E/D!#Ca[!#BsP=V!#W#$5lQ!#BJ6!#=Gn=ZQ!#=%02OO2Q!#<p,!#;;Q;fBp,1Sf<fCf:fAf9fH!#;;/}!s+$!%0v%p!%0kD!#;G%!sP$!#;/$!st$3:p!#;/9!s>$<p!#:}H!$~|&!}p5!+@d-O2S=feQ!s&'!~`,oQ<r!#6d4!+@/%!#6d~!#6d>!$n@17CO2O3S=g!#DnNg!#^?'!#^1\7CO2S=h!#BD+h!yr%!#7?d!++&%O2S=ieQ!s&'!w],pQ<q!$6n+!#?;5!$1>$!#?;'!#?0o!+MoB!$~@$!#?0R9QQ1KQ<`!#?$R!#ns&!#:|5a!#?$'jeQ!s&'9[!vc%!+/32g01c_S=k!sl&!#mb$<gQ<jQ<wO3S=lO3S=meQ=mQ2nQ2|!#g^$=nQ=l!,e0$=ng01deQ6Hg01elS=oQ6pQ3!so$3M!s/,72!s8,2zQ3M!#m|&S=pQ6IQ7zQ:<O1g01gBS=qQ6vO1!s>-Q=q!,g8'1S=r!sA270!sT2!sG4FO1Q2z!s9'!#oI-S=sg01hG!%pC02!0;r<!-aQ&!0`H$S=t!-aO+!s$5S=uQ:?Q;4g01iSQ2yQ6JO2Q<dO5S=vO7S=wQ!w+%xdQ=xg01j3p,2fxQ6HQ!vk%=pQ=s!sk%Q<d!+#q$JQ6KQ6LQ6MQ=uQ7}Q=uO1S=yp!-AO$k>S=zg01lQ!-cb&2!u76!s/32Q!uBC{O1S=|Q6IQ:<Q6Q!$;'%!s4$:8!s=-T!s=+6QQ6U!s40V!s40W!s40X!s40Y!s40Z!s4,s!s=-\!s=,!u`+!wz-!-f71=}O1S=~!sX&74!so-_!so,v!s=-a!tS0b!s40c!s40d!s4'g01mZQ:5Q6!#`;$ZO1S>0O1!#_f$!sF$nbg01ojS>1Q:6Q73Q1FQ:5!-yn$!sw$:3!t$-h!t60i!s40j!s40k!s4+:!uR/m!sK0n!s40o!s4+7<!s=-q!|?%!|<$3!s$aS>2Q6Ig020VS>3g021\S>4!%z}%6VQ=~!%~{$>3Q>4!#v$$Q6Z!+/<$2zQ>3!#b?%>5Q6RQ:7!u#%!&%E11!0GRR!s%~Q!0G^JS>6!sIE7!s?;8O1!&+1711Q>7O1S>9!&+981Q!tE$!&+>6!vd5>8O1S>:!tF/;!sa+!&+Q7!sF-!&+Q-11Q!sm$!&+V6!tx8S!sp8!#Mg&!sB8T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=%;!#6-E!s$Q!t8$8Q7@!s/&;<!s/'?!sA'=!s8'D!s/'H!s8,2zQ;8!#6`&<!s~1!$2u$;8O2S>=Q!&25$!sw%7@!#7C%=O1O3Q>!#91$;Q<gQ:<O2S>>Q:>!s4%Q<oQ7F!v1%!s=0n!-}N+!sB4lQ70!s=6k!sY>jQ6v!tc&>!#:S/9S>?Q9^!#Fc%2nQ:;g022bS>@Q2|!+M[$2S>AQ:>Q!s9,Q!s[$O4S>B!#Fi$>Ag023k!#Bw+3N!#Bz%=vQ!+NK&8Q>BO3dQ3OQ2nQ9`Q=yO2f6f5f4f3f2Q62Q=nQ=l!s+$!#HF+f0O3i3>1lpB013>f1Q=wf0O6ONQ7wg024lQ9cQ9`O2S>CQ>CQ2`g025XS>DQ6Ng026]Q>?O1S>Ef0!+F@$7xQ9cO1S>F!$:-$g027aS>Gf0g028hg02:0Q:?g02;8O2Q>!2B4$72O3S>HQ!+KO&f!&cG$!+KX$f!vF$IO3S>J!#V7+3<!t\%<;!$9J,>?O4S>Kg02=?S>L!s@$3RNGg02>GS>Mp,2fxp,1RQ!#F3$Q=zO5S>NQ!sA&f0!+HH'g02?H!uT$O2O1S>Og02@JS>P!+H#$Mg02AQ!sF%3S>Q!sp$O4!#lW$S>Ri3?1R!vu$?S>SO2Q7wQ>CQ>S!s/'CQ2`Q!tq-Q!tT3={O1S>Tg02BTS>UQ>U!%?`$zg02CVS>VQ6Z!2I<$O3S>WQ9{Q>VQ6VQ=}O2S>XO3S>Y!te&Q!+OK,f0Q9pO2Q7}g02DSS>Z!/7L&>0!ua%[!+SU0f0Q9t!sW'E1S>\!/7p&!sa,11Q15!vI$!sh$]O3Q!xp'Q>Gf0!|E$F!+Pj,zO1S>^Q9f!~Q%!sB+3w!s:511Q16O1S>_!sB0p!s/'t!}4$FO1S>`!}7-!ym'aQ!yN0=!wj%i3@2R'!wh$@S>bO2S>cf0!wa$R!wa$D!yg$Ef!+NY%>FQ!z_/3!z_$>!#bR'!zQ+Q>K!xE;1Q>OQ!yA0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q>TQ>UQ>WQ7}Q;qO1Q!|T%d!s_&S>e!$Wc'!sj<!+Th'=|O2O1Q!#37'Q>5O3!tQB>!tQ$!t>'!v[%ef0O1Q>e!/hb%;qQ2y!sf;?!u9/!s^%X!tC+!#mD$f0Q2Z!#Zf$!tS@!#3A&g02EQS>fQ7x!+cX$xf1O1!~~&7xf2O1f1f0!+d#'<<f3f2O2!s/%1!#4L$g!#f~%!sI+!#8-$!s/$0!&/~$!ss$3O1!sA$!$8\&>hQ>g!sB&4O1!t$$!sB&g02Eof2!tJ%f0!$aW/!s-%0i3A2b!$MT$Ai3B2b1!s2$!$Pf$cS>iQ!uM4>h!zj$A!s+$BpB1!sO$jf0Q68Q9bQ68Q=u!+_o$>kQ=!%+0&=u!-C8'<<Q68Q>k!uU$!sV$yO2O3d!0?Y%ES>l!|7'!su,g02FSS>m!s7%O2dO3Q=yO3S>nQ62!#=g$Q9!z42!#:l+f0!#:k,o!x7+A!x70i3C1b!uw$Cf1Q>kf0!xq3!#;e,>k!sx-p!sx+@!sx0Q>iQ!v:2{!v:&qQ>T!v:'{!v:3q!v:+>T!v:2r!v:1{Q9fQ!v5&{!v5%>TO3S>s!v5&>T!v54!t|,Cf0!t{,!up,q!up5!sZ,BQ>q!{c0G6Q>CQ>bfCQ4i!|A;C!v61!#<'-C!#<\$>[O3S>t!sA3tO2Q>]O3S>uQ>FQ>a!sD,E!#6C6=S>vO2S>wO2Q>lQ>nQ4!sV$>k!u~4!xv,E!tl0!v#%Q>rQ>s!sd'q!vd>F!vd62Q>Tf0O!$Wx$EQ=y!s3-4iQ>tQ>wg02GPS>x!uc,bQ9cQ9o!xB&!s2$!xB$S>yQ>FeS>zO2S>{!#Ba-GnS>|Q>2Q>z!#?B$Q>[f?Q>zO1!#Fh%>[O2S>}!/x^$9`Q>{!w2$!y6'[Q9!w8&f0!s?$!uu'}Q9afD!wc$f0O6i3D1ApB213D!u8$uQ>vQ!u35s!u3-s!u3&~!u3$?0O2S?1!#8N+!u-%?!$1r$1!#At$I2Q>1!#At&1a!#At'NO2S?2O3S?3O1S?4f?Q?0!uY+?4O2!uV+?1Q?4!uV+?4!uV0]!uV+=:!t',!$j[&X!t>15Q2e!1D0+?2O2S?6!#wF-S?7!$k8~!$k8nQ!0jL~!0jLv!s+$d!#Cv$?6Q1HQ?2!w^&8O!-SM%Q1p!yB+MQ1E!wj$O2S?9Q2y!x}&!#=}&!xh&2V!sa&?2!sJ/Q?9O1S?:Q7}Q!#I5'!$]J$!s^3!t&-!sV$f0!sJ-!zN&:O2!sm,!td$g02J8!s7,!z0&?5Q!yY~!yYr!$qk4?6!$qR<!sB%!$q98!sB%!$px:!sD%!%dN~!%dN3!$9^:!'9^1!+>PQ2`Q:af1O2!+>W7f0Q?8Q?2fkO!$mst!%#p~!%#p~!%#p~!%#pQ!s+$dO3O6!#Tu+g02JaQ1FO1!~0$K?!#9#'F!~0~!~0~!~031!1pa=1!1pa=1!1pa?1L!%2-~!%2-<!$U|%9Q2yQ1F!'e='!$c><L!$c+&!xw-!}A~!}A~!}A~!}A~!}AE?3g02Kb!#<8~!#<8>!%o_z2j!%-d=j!%-K=j!%-2?jf!%oI\!,oz8!%Sd8!-6j,!-6d290!-6I0O!-6KC!+/%D!+?/E!~uF<!tm$n!~u-!$^\W9=Q93!sd]>Q94!sd]?Q99O!%0lC87Q:hO!,x7/!$EfX!s+$!'rSE2yQ:jQ8!,u?$If6O2S?;Q!$K?%!s6&<f8!#cK$?<f:!s0+<!s0&;Q1Hf6!&5P%!$FR1!s+;!$Fj=!#BQ$!s+$!'s@64bits!'a#9f?!+%A5!$F=$!#8u~!#8u~!#8u~!#8u~!#8uG!#Bg~!#Bg~!#Bg0!#RT-!':3$S?!2L{=?!2L{=?!2L{??=f!%?e^!#N%m!$MDC!$mP9!#5J<l!%WYH=JQ!-ks,!w4%!#3[-f0!#Ne$!s_%!#DJ~!#DJ~!#DJ~!#DJ~!#DJH4O6i3E2BmpB213E!#cB%t!#cB$!s:$Df;!%;p&i3F3Hm!%\_$!u_%E!s25i3G4__rc!s4$GpB0!s:$H4Hinv!s4$!/v2%n211!v^$!%AC/012Ei3I3Hfr!sS$I!sSEJ2H!$%G$J!sRC!sL$@!x6+!sL-12`000i3K1e!u-$Ki3L5Hacc!uc%Li3M4Hac!uK%Mi3N4Hsok!s4$Ni3O3Hfb!s3$Oi3P3Hv!s3%Pi3Q5Hpin!sk%Qi3R4Hsc!yE$3Ri3S3Hs!sx%Si3T3Hsz!s3$T!$'P<!#pW,7}g02M0O1!#p^'!#jw'0!sC%NEO1!#mR90Q>y!#mR%!s>3~!#mO%!$&E=>^!#h{+>^!#pL$!$&I3!sF&3w!sF5>_!sf-_!sF/>y!s/'~Q!$&Q5!$&N7!xC%O2ei3U2D!$^|$Ui3V4DZ4!s4%Vi3W4DZ24!s4$Wi3X4AmF2!s4$Xi3Y4AmZ!s4%Yi3Z4AmS!s4%Zi3[4R1!s^&[i3\4R12!x,%\i3]4R1!&jY%]i3^4R1!3=W$3^i3_3R!sA&_i3`2R!tW%`i3a3R!td&ai3b3R!t'&!yG%!}W$3\!sy%!sq%!sj%!sd%!s]%!sV%i3c4AmZ'!s4$ci3d4AmS!s4%do").
Qed.
End W.
End FXG.
