(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Cl5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(*                      , zlib 1.4 (minigzip ASan): the repeat codes' bodies and the fill. 16: its direct entry
   +0x19c4 reloads t6 := frame 496 (next), its PULL arrives at +0x19c8 with t6 = next; +0x19c8 stores t6 to frame 496,
   DROPBITS(here.bits); have = 0 is "invalid bit length repeat" (+0x3c08); else len = lens[have - 1] (lens through
   frame 400, its shadow byte), t6 := frame 464, copy = 3 + BITS(2), DROPBITS(2). 17 (+0x19a0) and 18 (+0x1a1c)
   reload t4 := frame 496; their PULLs arrive at +0x19a4 / +0x1a20 with t4 = next: len = 0, DROPBITS(here.bits), copy =
   3 + BITS(3) / 11 + BITS(7), DROPBITS(3 / 7), frame 496 := t4 (+0x1a3c). The fill (+0x1a40): have + copy > nlen +
   ndist is "invalid bit length repeat" (+0x3b08); else per element (+0x1a4c, lens through frame 400) lens[have] :=
   len (its shadow byte), copy--, have++; at the end (+0x1a90) have's shadow byte (through a4), have stored (frame
   208), t4 := have, t2 := s11, t3 := frame 496, and the loop's check: the head +0x1710 or the loop's end +0x1b18.
   The 1.3.1 text was        's (          ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Cl4a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_Cl5a () := KReplay.lz_vm "#$OZC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E16MemRel4cellC<!shT4D17b3DUA3Tr23D6A6Segs6a8s6a_segs!uF<3add!uG@2!sD=8positive!sKI1!sKG3!tx=mul!sC=sub!sC=pow!tJ,4Init9Datatypes3nat!u6/!sE71C;!wYa7LayoutA8amem_rng!xRdJ6A;InflA_Tab1aBia_shadow_of_range!v,<>pow_pos_nonneg!{Q>eI!v515Logic4True00!s^<:pow!t&'4!sJ&9micromega9SatDivModCZ_div!sP&!t[C3div!stCmod!stJ6modulo!uU83and00K!sA72eq01I!yA;:comparison!v<>7!sL%!vy-!}'60!zN<4list02I!v%5:ZM!s1';!tB%!yn$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK7!sOK2!uFN1!vfB!x;=!sF%!vZ76VarMap1t03!sD@!wj7!sD,!t$75Tauto8GFormula08I!v1C7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!yu8!sp2!#8&<!ur%!y:=6option!z08!ut35!sJF3!uJI3!uJE7!#=I=N!t~8!sg2!t2F!vyF4!z4<8B!uk&!sH6!}c-CZ!sT$Checker_sou!zi?bool!#5q>!sF$1I!#7`:0!tZA=!tZ0!sR6!}s&4find!#>OcShadowA3SHB!srk9!#>?'C!uy76eq_ind!#E4f9!t@%Sym=!#?[+divK!#<>;1!#;V<div_pos!#6J?!se=;le_lt_tran!#Fc<Bdiv_le_upper_bound!}AD!#9d%!|7?3Pol!|{@!sG$!shD!#6[F1!#Hr?!#3_I1!y-88!y-%_r!wiAmul!se83not!u7F7!}M85Fals!#Dz>9mod_smallK!}s@!#>4/3!vK,5Lists7ListDef6Forall02I!#NcXSymEx28sidecond00C!snac_denot!slY9!sl%Tac3mkEC!#5l:3app!t/c6NoVals!smc2F0!uadF0'K!x'i1K4ELinuxProcessSemantics5Riscv5Instr;branch_!sX$2!tHY:!tH%Expr4e!#?x$!sni1!v$j5!snj3!sn`6region!uL[!v<4:!snj3!snj;!snj9!#A7A2C!t6c2ed!#]\_<cell_read_at!#T2<of_nat!#BG5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkre!#;:88!t_%fl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Gd;3nat00!#GC9x00I45stdpp9bitvector;definitions2bv!sc4!#M?40C8!yMT8PropExec3rdn!zyezw!#O5C1C!#8G9?!s<26BvBase=bytes_le_to_Z!v`9or00!#H$p<sh_apart_sub!t%q6sh0_r!#G%K4!#CeE6!#Dk<add_0_r!#_79x!wUUZ_to_le_!w]$!z0_@!xG+!sy&!#DfB1!#Cv_9scs!#Cwh=!t^%_o!#5m$!uy^4getrK!~YD1!x+8!#g/$1!uDc7pins_ok!#UO<prod00I!#<-h!#V?=!t6$1!#43dvv!v2c8vb_go!#HBe8f!soj7rg!so$I!#Cjf!#MO`7flat_ok!#Lb<snd!t0`6sok!t/@fst!#4eJ>Riscv!sE+8store_ok!wWc>symex_!su'!#:62Peano2l!#Sc54Znat5Nat2Z6inj_leC!~_@;bv_unsigned!#?jA7!#C4%!#C{<to_na!#5Wc8!zK&!{<W4LibA5ExecF6acc_in!ska<rng_acc_litZ!#Y:Aod!sG<=mod_pos!#]5$!sMAneg!sM25!#Da$PreOmega1Z;div_0_r_ext!sL>mod!sL+!wZX7!wZ%F7accs!{<\!sl'8run_accs!#PX_3cfg01C=!xDU!#|Q2:!#|Q$Cl5a3FXG5icl_F!#5X_5aview0!#XWc4RVal!skc;entry_state!#5B;6length!xGa<symexF!#lP$!$-_m7s6a_rom!yF`9sym!u{%!#V{k@!#\KF5aluop07!tBj<!snj4!#=y`s!yk$00K!slg1I!xGj!#?X`3runC!x@@7Prelude5bvmap!#@m`reg!#6I\!v_+_reg!#C|c6reg!#;hX!#Dk0chang!#\EZ!sn-sr_pins!v9`5sr_i!#DNainv_ok!z[V!#>w,7mstepsF!#Y,`4mkst!uC`4s_pc!sh`9mem!#R8^!w_+_log!v'V7CatExec6wbytes!$5q=N00!#Fk@5bv_eq!sJA4BvWf!#vJ;!#z%$!}rar_ge!vjZ!#7u-zalu!slV3J6S7InflMem>zalu_srl!#w+$!tbd6szwrapC3!w#%7tactics<f_equal_hel!#6<]Aux>!t/%32!u#&!$A_e!#D4'4a7icl_B16!s}p2a8icl_m496!#Bd;4neg!$Ex=eq!sC=8eqb_spec!#YW;7reflect00!{<89False_i!$%l7!#a@2:!sJ<!$8Y$2!#Hfu6icl_FL!tlF!tL}E".
Local Open Scope Z_scope.
(*                speed helper (proof search only): try first the footprint fact over the access address's base (the
   leftmost atom of its sum,          's base17 finding) *)
Local Ltac acc_base A := lazymatch A with ?X + _ => acc_base X | _ => A end.
Local Ltac acc_pick :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?A / 2 ^ 3 + ?c), ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG (X / 2 ^ 3 + c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (X / 2 ^ 3 + c) len _ n); [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?A, ?n) =>
      let X := acc_base A in
      lazymatch goal with
      | H : rng RNG X ?len |- _ => eapply (rng_acc_litZ RNG X len _ n); [exact H | reflexivity | lia | lia]
      end
  end.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

(* the code points: the fill, its element loop, its end, the two BAD sites (           1.4) *)
Definition icl_F : Z := (addr! (AddrA.f_inflate + 0x1a40)).
Definition icl_FL : Z := (addr! (AddrA.f_inflate + 0x1a4c)).
Definition icl_FE : Z := (addr! (AddrA.f_inflate + 0x1a90)).
Definition icl_X16 : Z := (addr! (AddrA.f_inflate + 0x3c08)).
Definition icl_BF : Z := (addr! (AddrA.f_inflate + 0x3b08)).

Lemma land3 : forall a, 0 <= a -> Z.land a 3 = a mod 4.
Proof. intros a Ha. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land7 : forall a, 0 <= a -> Z.land a 7 = a mod 8.
Proof. intros a Ha. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma land127 : forall a, 0 <= a -> Z.land a 127 = a mod 128.
Proof. intros a Ha. change 127 with (Z.ones 7). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the repeats' direct entries: next read back from frame 496 (16 into t6, 17 / 18 into t4) *)
Section Ent.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA x : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis C496 : cell s6a_segs M (FA + 496) 8 x.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.

  Lemma icl_r16_t6 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_R16) M s6a_rom) (mkst R' (zw icl_B16) M s6a_rom)
      /\ getr R' 31 = zw x /\ (forall q, reg_in q [31]%bv = false -> getr R' q = getr R q).
  Proof using H9 HFA Hx C496 FpF.
    unfold icl_R16, icl_B16.
    symF_open s6a_segs (CFG [] [] [] [icl_B16] []) 10%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
      [(32%nat, 2^59); (33%nat, 2^64)] NoRegions [FA; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19c4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R16T" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. split; [rg HR (31%bv : reg) ltac:(reflexivity) | fr_done Hfr].
  Qed.
  Lemma icl_r17_t4 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_R17) M s6a_rom) (mkst R' (zw icl_B17) M s6a_rom)
      /\ getr R' 29 = zw x /\ (forall q, reg_in q [29]%bv = false -> getr R' q = getr R q).
  Proof using H9 HFA Hx C496 FpF.
    unfold icl_R17, icl_B17.
    symF_open s6a_segs (CFG [] [] [] [icl_B17] []) 10%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
      [(32%nat, 2^59); (33%nat, 2^64)] NoRegions [FA; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19a0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R17T" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. split; [rg HR (29%bv : reg) ltac:(reflexivity) | fr_done Hfr].
  Qed.
  Lemma icl_r18_t4 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_R18) M s6a_rom) (mkst R' (zw icl_B18) M s6a_rom)
      /\ getr R' 29 = zw x /\ (forall q, reg_in q [29]%bv = false -> getr R' q = getr R q).
  Proof using H9 HFA Hx C496 FpF.
    unfold icl_R18, icl_B18.
    symF_open s6a_segs (CFG [] [] [] [icl_B18] []) 10%nat (@nil bool) [RVal (EVar 33%nat)] [(9, EVar 32%nat)]
      [(32%nat, 2^59); (33%nat, 2^64)] NoRegions [FA; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a1c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R18T" G end.
    exists R'. split; [symex_pc_lit; exact Hms|]. split; [rg HR (29%bv : reg) ltac:(reflexivity) | fr_done Hfr].
  Qed.
End Ent.

(** 16's body, from +0x19c8 with t6 = next *)
Section R16.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold bits cb i lv x : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H13 : getr R 13 = zw cb.
  Hypothesis H6 : getr R 6 = zw bits.
  Hypothesis H17 : getr R 17 = zw i.
  Hypothesis H31 : getr R 31 = zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hcb : 0 <= cb.
  Hypothesis Hbits : cb + 2 <= bits < 64.
  Hypothesis Hi : 0 <= i <= 316.
  Hypothesis Hlv : 0 <= lv < 65536.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C408 : cell s6a_segs M (FA + 400) 8 (S + 168).
  Hypothesis C464 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis Clv : 0 < i -> cell s6a_segs M (S + 168 + (i - 1) * 2 ^ 1) 2 lv.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma icl_r16_body : 0 < i ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B16) M s6a_rom) (mkst R' (zw icl_F) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb / 2 ^ 2) /\ getr R' 19 = zw (bits - cb - 2)
      /\ getr R' 13 = zw ((hold / 2 ^ cb) mod 4 + 3) /\ getr R' 7 = zw lv /\ getr R' 31 = zw (S + 108)
      /\ (forall q, reg_in q [7; 11; 13; 19; 20; 31]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H26 H13 H6 H17 H31 HFA HS HSa Hh Hcb Hbits Hi Hlv Hx DS AmS AmF Zs C408 C464 Clv W496 FpF FpS
              FpSs.
    ltac2:(KReplay.run1z (kr_t_InflA_Cl5a ()) [] "#3Jqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000LS11p,1iO2p,3Clvf0O1g000jg001lS12p,1Mg003@S13Q13p,1Sg003]S14g004;S15Q!s%$g004`S16!s4$6!s7%5ES17O1O1S18O1S19O1S1:O1!s$%S1;O2S1<g005jS1=g006GS1>p,1iQ14Q!sa$2S1?g006dS1@!s;$5Q!sy'A!sK/BO2S1CO2S1Dg007AS1EQ1Eg007`S1F!sW%Gp,2lvO5p,3AmSg008?p,1S!s}'5!u1+!s%46!s%$!tF&HO1S1I!u<'!s:%J!s1,KO2g009PQ!tX$;3S1LQ!tz&!sj,MO2S1NQ10Q11Q1AO2S1Og00;[S1P!s9$MO2!sD'@!se$!sX$QO2S1RpB1!x0$S!s/'TQ!s\&!so$Ug00<7S1Vg00<SS1W!sf%f1O3pB0000i202HapB0120S1XQ1UQ1V!si'!t1$Y!t$%pB1!sI$ZQ!u:,!v++!u}$[O1S1\O1S1]O1S1^O2Q1O!sq'^!u:3^O2S1_O2!u-'`!s/%!tO'!tw%^!tw,!tq%!tn1!se+!tk%g00=7S1a!x7%!u3$b!sQ%p,1SO2S1cQ1Y!s8%g00=hS1d!sR-e!st-!ta$fQ!wu0!s%%!z{$g!x$%hO1S1iO2S1j!ua-i!ua3!sH$k!ua,l!s/'m!ud1i!ud3S1n!ug1k!ug1S1o!tq4IO1S1pO1S1qO1S1rO2S1s!tl-r!tl3!sH$t!tl,u!s/'v!tl1r!tl5w!tl1t!tl3xg00>ES1y!|i5!}q,zO1S1{O1S1|O1S1}O2S1~Q1c!s|'}O2S20!w|+?6S2!x>$!s@&2O2S23!x#024!v4-!~r%25!uy-!s<'!u~'B!us+26!s/'7!us1!sY%!ux428!ux1B!ux229!|<15Q!u[$2:O1S2;O1S2<O2S2=!tk,2<!wf2!sH%>O2S2?!tk'@!s/'A!tt02<!to5B!to0!sn%C!se'D!tu'Ep,2Hhg00?VS2F!|B'4holdO2S2GQ10!s5&!si&HO2S2IQ2FQ2GQ2HQ!s['Q1DO2S2J!u9$D!}X$O2S2Kf0!sO%p,3Hlv!sU+!#7'$2S2L!t0$2lv!y<4!s%42;!#6m-!#6j'2MO1S2NO2S2OO2S2P!tk$LQ2OQ!tM%LQ2Op,2Hx!tL-1xO2S2Q!tK$1x!uR&RO2S2S!se$QQ2R!se&QQ2Rf@g00@1S2Tg00@KS2Ug00A1S2V!uq$AO2O2Q1OeS2WO1S2XQ2@fCQ!s3%YQ26fG!s3&ZQ1ufJ!s3&[Q1lfN!s3&\Q1`fQ!s3$Q1Sp-0p-0g00ARS2]Q!s%$g00B0S2^g00BPS2_g00C<S2`g00ChS2a!sI%DQS2b!s1%E:S2cQ2]!#8a$2dg00EcS2e!s9$E!s%'GO1S2fO1S2gO1S2hO2S2iO3S2jQ!sz$Q!sW%2fO2S2k!s4&1FO2S2lO3S2mO3g00FLS2nO2Q2^Q2_Q2`!sb'b!s+$d!sk'gO2S2oO3S2p!t+01GO2S2qQ!sy%rO3S2sQ2nO2g00G8S2tQ2_O1O3!t:$GXS2u!s7$g00H8S2v!uf%HVS2wQ2]f!z9$xf1Q!s5%3O2S2yO4g00I4S2zQ2]!sa$IRS2{g00J6S2|!s;'JaS2}g00K@S2~Q2~g00K`S30g00L@S31Q!sQ&Q2}Q!sG$Q!sB%dS32!tU%MOS33!uK$1O2S34g00N2S35g00NYS36!sA$!#5]%2S37!tg$O<S38O7S39g00O\S3:Q2~O1Q2{!t?:P>S3;!sB;bS3<!sB7f5O6S3=Q!u=9Q!u8$Q37g00QFS3>Q!u>&!}P+6!s%-zO1S3?O1S3@!}@&3A!s,%BO2S3CO4Q!uH%DO7Q!uEAQ!u@9!tuB4Q35Q!vm&7O2S3E!tA+F!saBEQ!wU$QmS3G!s7$!u^%AO2S3Hg00RPS3IQ1h!z1$!s{'JO7S3K!uA~!uA%6!y0+L!tI+MQ!x>:6O6O7S3N!td+!tM[>g00RnS3O!s7$O!vD'!v6%;O2S3PO3S3Qg00SQS3R!{Q%T4S3S!yJ%!yB-!u5&TO3Q!v}&HQ3I!s>%3S3UO3S3VO3S3W!uW&!tmBW!v<$!sp/]!w_-O7O8!s$%g00TW!so+30O2S3Xg00U9f0f2Q2Tg00UkS3Yg00VKS3ZO2S3[g00VkS3\Q!s>$WEf0f2O2Q3ZO3dg00X1!uM$1f!t@$S3]i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__p!sP%7i284__p!sP%8!#8^$Q!#8Y&!#>g$f!w,$^Q2Ff4Q1Pf2Q3BO2O2Q2F!sG&2O2S3_Q10f2Q1k!sB15O2S3`f7!s:&!#=[$3Q13f4!x`$Q1=Q1>f5!#Am-!~8$aO2S3b!#@<$3b!#>%%!#Bf-!s+2124!s+$5!s+$6!s+$7!s+$8f0!#>=$FAQ1tO2S3c!#=7'iO2S3d!sB$p,1ip,1SfVp,2Hip,2HSp,3HFAO9i297__arith!w6$9i2:8__sat510!s8$:i2;!s8&08!s8$;i2<!s8'5!s8$<i2=!s8'3!s8$=i2>!s8'!sn%>i2?!s8%49!sn%?i2@2H4!wh$@i2A2H!x8%Af1f0O2n200100001012!s/$00i2B1a!sc$Bi2C2H!xM%Ci2D2H!xg%D!sc=!s^'E2H!#Cm$Ei2F1H!s1$F!s]EG!u4'7!s8$G!u:'H!s>'9!s8$H!ud'I!uv'1!s8$Ii2J!s8'2!s8$J!vH'K!s>'4!s8$K!vr'L!s>'6!s8$Li2M!s8'!tR%M!s+$;i2N!s>'!tR%N!s+$:!zY'g00XPS3eg00Y\Q1DO1S3f!z?&f!#L=&!#:C'[!#9|$gO1S3hO2S3iO2O2g00ZnS3jQ2]Q3f!|U$!{\$3ef0!sq$f0Q!sP%i2O1z!vs$Of0!{y$dQ1D!#P:$3k!#E~D!s%36!s%C\O1S3l!#F[6!s$?S3m!s,%nO2S3og00[J!v:$O6!uQ+Q3o!vE&oQ!u}+\fS3p!~O'd!#IU&!vd$p,2cbO2S3qO2S3rO2S3s!se$r!#GI$3tg00]A!sZ'3qQ1NQ1TQ1XQ!#Uv'!w:%u!#LH+3h!#LH'3i!#N0'3v!s/'w!#L:/3h!#L:33x!#L:/!sk,!#L4%3yQ1a!wi,zQ2J!#UE'Q3k!#U413{Q1bQ1fQ1jQ1mQ1nQ1oQ1sQ1vQ1wQ1xQ1~Q24Q25Q27Q28Q29Q2=Q2AQ2BQ!#MF%Q!#Lp/G!#LR2!#KH-G!#KH1!#J}-G!#J}&Q2XQ2@Q2YQ26Q2ZQ1uQ!#J;$O!#J;$3|Q3vfR!s3&}!#J>$!#8[&!#GA$Q!#G8%Q!#G3&]bS3~Q2]O1f1Q2xO4S40Q!#Fz%!#@J;!#>dCQ!#BC+41!#AAZ!#@\;4O6O7S42!t#+41O8O8Q3XQ3]!~q$!#49$!#4,$!#6k$!#6}$5!#;{$!v5,!xk$f0O2S43Q2FQ3_f3O2S44!s@&2O2S45!#:H?7!#:<%1SQ1kO2S46p,1S!{b&fBp,2HSO!#96$9i2P!#9l&!tq%P!#4v,<!#5~$!s+$>!s+$?!#9&$!#8|70!#7`2!#8q$!#8k7!sR9E!#8`7!sR6!#8T+!s+$H!tp-I!s+$J!u0-K!uB-L!s+$!#7d%!s+$!#7X%!s+$P!~t03uQ3wQ3xQ3yQ3zQ!}5EL!#47,47!#3N'!s9+8!#3S&qO2S49!~5&4:!s/';!#3V-!s\$!#3X34<!#3X0!sp$=!#3[/4>!~gS49!~g>!sC%!~g9!sB%!~g74:!~g$ufM!#Uo%lQ3}Q3vfU!~j%4?!~j1!~m:Q!~h-!s6$2yf2!s;'O4O4!~wC!#36]!#LC$8O2S4@!#3A'A!#Kv+FO8!#3NB!sU-!#3pT=!#Q4,3FO8S4B!#3ZO6!#3`22]Q45Q3^!yD%!#3U%3O2S4C!#H'+!s6$Df5O2Q4D!#9u/4E!#G?@f0Q46!zt$p,1SQ3qf5p,3Hcb!#3v$!#An$9i2Q!#3v&!#F-$Q!}0%!}N-!#3|~!#3|~!#3|[i2R!v2'!x;%R!s+$QO4g00^@Q3r!#cQ+g00^e!#@U+!#A;'!#4f]47Q4;Q4<Q!#3@C!}fE!}l13Q2yO4!#=]%!}a{5Q3H!}V+F!}#D!~XL5!#Wx'1S4GO2S4!t5,I!}P0!~gF!sW,!}|f1OQ4CQ3_!}U/Q!}UU7!}U6!s+$!{Kx!s+$!{?&!zm~!zm1!#V|2!s%,!#fl7!#hB$!#M=R!s%~!s%&2M!#MhA4JO1S4K!sLAO1S4L!s?;!t00S4NO2S4OQ!#kW&_QS4P!s1%`:!vC$7g00`[!s9%a<S4QQ!#_&-Q17Q!s9&1O2O4S4RO3O2S4S!w71!#l@&2hO1S4TO2S4UQ2kO3!s'$S4VO3O3!sY0!tc'Q4SQ2l!sE>P!s+$RO2Q4U!sM42d!tP31EQ4TO1S4WO1S4XO2S4Y!s`8!y:%MO2!t7'Y!tV@!t/%4WO2S4Z!sw7!u$,U!soAlQ!v,'!s?4!s^%!s$3Q!#o>$!#n@&!#7P7!s+&wQ2]f6O2S4[f4!#B>+f2!sA&5O2S4\!#7q$y!#BT~!#7q,]Q!#maCa]!s?7O5S4^!#7G+!tCF!#ex,2;O1S4_O3S4`!tY+a!#82F!#8I:!u>CQ!t{R7!te+b!te_F!#:RM39!t8G!#m@L{O2S4c!u>+d!tYN!#GnP41!#T`:8O6S4e!#r?~!#r?%zO2S4f!ub+g!t_;9O6S4h!t_]!#WB;:O6S4i!#Jk-!#shB>Q3R!s2$7Q3E!#nm+8!s$1!#@QLi2S4__x!s:%Si2T4__x!sB%Ti2U4__x!#@u$U!#@{%B0128i2V4__p!sv%V!#=c>1UQ2!#Kr%!#R|-f4O2S4j!#A\/!#TB&f7O2S4kQ3`!sE10Q11f8O2S4l!sO&!s3$m!#n$'!#5a$nf;!#nP-9O2S4of=!s:%4of?O2Q1Pf8Q1=f9f8!#m~A!s+;!#CN6S!s+$T!s+$U!#C`$!s+$8!s+$Vf0Q3cQ46Q2H!#n;$!#Cv%!#ni$!#JN'f1f6f7fF!#D0+h!#n[-A!x8$!#D;~!#D;,O5!#Yl`!#D1$!#C}+!#D=-!#c{5H!#c{>H!#c{=H!#X:/6Q2YQ2@!#c{-Q3|Q3vQ!#cmA!#cSbEQ35Q!#::,p!#6;C!#bt,p!#bt[0f0!#jh$4qQ44!#w?$2>!{=4!#bg4!#b[0A!#b[/!x{-!#bO~!#bO~!#bOaO5O4Q2FQ3sQ3tO2!{paa!#Un+O2S4rQ2GQ4=Q3s!wk/S4s!#MY6!|NK3\!x}$=!s%$?!$,P$4tQ14Q!#KJ$uO2S4vQ13Q1=!$L9&4KO1S4wO2g00bAS4x!s8&yO2S4zO3S4{!#b_>{!#b_={!}K;4:fK!#bI%|!}X$\Q1lfS!s9&}Q3vfV!s3&~Q1S!}`7!#Fy$1O2S5!}j,!}SAR!s+-S!}e'TO3Q3HO3!$,?%!vA$51O3S5!v/$_S53!$-7&R!sZ'!sP%wO2!s],yO2S54!#<}'!}|A!sn$!wq/>f0!#N]-AO2!tW$!wo%f0!t:$!t2$O3!}}%f0p,1iO!t&%9i2W!#]9&!#{q$W!s+$R!{>-!{P%!}rK1!}rN1!}rN1!}r~!}r2!s+$!#:c%!s+$WQ4{Q!#}?$4v!wH-dQ21f0Q4N!w;'4tO!wn%Og00cFS55!sZ5f0!sR3Q!sM&t!sM+f0!sE/2T!sE%O2Q1dQ4v!sf$g00cdQ4tQ4u!#Yl`rQ!#3?_g00dES56!uV&4uQ1!{i$7O1S58!~]>!sC%!~]9!sB%!~]9Q!~V-Q!~O$Q!~H&!~E2!#RL%Q!$AU+d^S59!#=1T51Q53Q34!#GV&6!}Y;Q57g00eBS5!#rY%f!zj%!#;V$!|h~!|h~!|h~212WO3O6Q21!{<$N!{<$e_S5;!s6%!{?~!{?E!#J8'Q4v!$+]$!tr&O2S5<!{??<!{?><!{?U!#cuCg00fBS5=Q2l!#d$,lQ4U!#[r%S5>O2S5?!#dL>4wO2Q2oO3Q2l!#\Q3!#\S9!#l}&2!s6&4\f6!#wk-!#x++wQ2]f4O2S5@f3!sT'[!sT1!#\mD!#lRL9O2S5A!#Gr&5B!#YCZA!#Z`L!#Uo'gO2S5!$JK&!#YTEF!#XRZe!#UHG!$K}'5!$K}E!#zw^!#X3^9Q!#Wp0!$IjZQ52!#A}'!#7y?2!ww$!#B_$NO!s['!#X[2!#r+QS!s+$T!s+$!#XA/!s+$!#X9?4jQ4j!#Vt%7O2S5!#rT%S5FQ3_Q2Ff9Q1Pf3!$G7&4kQ2FQ5Ef<!#WB$5Ef>!$Fv/!#DL&7!$L/,5G!#DO+S5H!#5+$5H!#5+%!#Wi~!#Wi/3!#{#,!#Wo0p,1ifCf5f_p!$G>$!#tv'!#Wg%@!wF$!#<>~!#<>~!#<>~!#<>-4zf0O!$Ex$F!#F&-!#N|-!$E9&2:O1S5IO2S5J!#JH%S5K!#Ui$5L!$Ea,\O1S5MO2S5NO2S5OQ1CO3g00fnS5Pg00gOS5Qg00hWS5RQ!$va'i]p,1Rg00j!#9i$^Q2]!#]K$!s1&!$%7%!s>&cb!s>+bits!s3'1i!s0+x!s0%Q1<!s/'3!$kZ16Q16Q4GO1S5S!#uP'5TO2S5U!t7+lvQ2t!~}$!#po4S5Vg00k>S5W!uY$lES5Xg00mHS5YO4S5ZO3S5[g00nLS5\Q3Zg00oTS5]g010FS5^!$bl,!s%m4XO1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{g011NS5|Q11O1O4S5}Q2^Q5Qg012VS5~Q5^Q!se$60!#|n36Q15!wm%6!#zR062Q4XQ!vc+!t9$63O1S64O1S65O4S66!t6+3^S67g014fS68g015lS69g0174S6:Q65Q!s4$8<S6;Q2<Q6:g019DQ5{Q5IO2Q5|Q4yO1O2O2Q5MO2O2S6<!$z6$6=Q3n!u,$6Q!$Ka%6>O3S6?Q68Q60Q62!uK0!$L`+S6@O3S6AO2S6B!tx%Q5~Q!sw&EQ1FO1Q!vT,6C!sJ-!vG5p!v:/D!v:,!v,%EO1S6FO4S6G!sl'\g01:LS6HQ5]!t5'!t=/I!sO&67!u?$<!$la%3S6JQ!u'%K!t_-!sE%G!tC'!t>$LO1S6MO4S6NQ2tQ5QO1O3S6OO3S6PO3S6QO3S6RO3S6SO3S6TO3S6U!#IF;!$M~$5IO2S6V!$M~+!wg$!$AQ$5J!$M~'6W!s/'X!$M~/5I!$AL36Y!$AL/!sk,pB1!sF$ZQ1aQ5LQ5NO2S6[!sN'LO2S6\!s4'!sB$!$HO%Q5O!$N<16^!#KUZyQ!#6g&6_!t+'KO2Q2CQ6\!t21`!#L'5!vS&!zh$a!vS-!%&B+!u0%b!sk'c!s/'d!vV1M!vV5e!sH&6]!vN1f!#MI@!#U]&!#9Y$1O!}k$g!#MB=!sC%!#MB8!sB%!#MB06cfF!#`l$6hQ2@Q4|Q4:Q3|Q1uQ3}Q1lfX!sE&iQ6Wf[!s3&jQ3vf^!s3&k!#aM95!#l/D!#Hy+!#VFV3E!#VF1!#E7BQ2!$dF&0O2S6l!#[c%1!vy$Q!#Vc&!#Br-!#`k$fgO!sn%9i2X!#`m%2!#?s$Xi2Y!#a#&!$a&$Yi2Z!s8'!#>r$Z!#?C,!#?U$!#?m$!#@3$!#l,~!#l,~!#l,O!s+$!#B7/i2[!vD'!#oK$[!s+$Zi2\!s>'!$;q$\!s+$Yi2]!s>'!#F,$!xT%X!|2+g01:lS6mQ5ZQ5{O2S6nQ!s4&!#7P%2S6oO3O1eQ!#B/'!sE$}O4eQ5PQ5QQ5[Q66Q6Tg01<0S6p!sM'13!#BB$62O2S6qQ4XQ1<Q1<p,4C408!#bP%1<Q!#bw+<f0!#bP'!#7N:6VQ6XQ6YQ6ZQ6[Q!#5Q[6_Q!#5%76aQ6dQ6eQ!#3oB!u&'Q1<O3S6r!#3i>r!#3i=r!#3i6Q!#3b9Q6iQ6WQ6jQ3vQ!#3MF!~lAQ!~l$Q!#leR3f0!$tn$6sQ6s!#lD/S!#lD&!z%%!zG%!ze%!s+$!~1~!~1~!~1|!s+$!}}&!s+$!}q&!s+$!}e'21!y}$!#Lu$=Q14Q1{O1S6tg01=:S6u!#He$6vO2S6wO2S6xO2Q5;Q1<Q6xg01=ZS6y!#TG,<O2S6zQ10!sH%O2S6{!#Th$!s<+!t<+6tQ6tO2S6|O2S6}O2S6~O2S70g01>ES71Q6zQ6{!s+$~g01>nS72!s4$zQ2Tp-0Q6zO2O3g01?TS73!zn$]Q10Q2]f0i2^1x!w]$^!s9%!#4D$@9S74Q10!wq%O1i2_1y!sM$_!sS%S75!}1%!#nX%1<O2Q6xQ6}g01@WS76Q!#X/41@!tB$!t=&!s19!sJ$!s%$T!tY%A=S77!tg+A`S78Q1@!tg&4O2i2`1m!sc$`i2a1n!s1$a!v[$A!tk'AO2Q6wQ6|Q!tf9=!tfF=!tf/Q!ta'Q78Q1=!t\,!tW%!tR&!x%$!sW&!x2$79Q6vQ!yN$BDg01BiS7:!tV,6uQ6u!tN:7:!so'uf0O1!t8&^Q4XQ6tQ79O<S7;OBOBS7<O<O6!#7f~!#7fV!#F%%!{+$7!%=x,6|!#F%'6}!#IV'7>!s/'?!#E~/6|!#E~37@!#IV/!sk,!#F-%7A!#91470!#8{=!sC%!#8{8!sB%!#8{&7>!$c[%6hQ6cfI!#E3$7BQ2@Q2\Q4:Q3}Q1uQ4?Q1lQ6jQ6WQ6kQ3vfa!sQ&C!#E^\K!#dXe!#9p'S7D!#:HC!$3a-!#iK$!#:LB2FQ6l!$2}$1kO2S7EO2S7F!#5_,3f1!#:g$7GO2S7HQ10Q7GQ2>!#bk/!#:z'!$3#$2S7!#8T$9i2b!#FY&!tK%b!#7X$!#7j,!$ay-!#8`$!#8~$!#;<J!#aX~!#aX~!#aX?!s+$!#;<Ai2c!vz'!xM%c!s+$bO4O3O6O8g01CHS7JQ2ug01CbS7KQ3IQ1{!#WL%7LQ7LQ2FQ3\g01DES7MQ7LO1S7Ng01DgS7O!#aX'1EgS7PQ13!#F|%60O2S7Q!#F9$7RO1S7SQ4XO4g01FkS7TQ7Lf!sJ$UO3!#Gq'GMS7Vf0O1!sl'5O2O3O2i2d2bs!wL$dO2!#Gp166!#Gp0BQ6S!#GA&C!s~%HJS7W!zp$!%%l$3!#GO$2!$}0$7XQ6>O2S7YQ6qO2!sN%!#HH%@O2S7ZQ13Q7XQ3nO2!{=%!$+K$1H!%Su%K!%2J%!$\J79O1S7[!#^Z/7\Q1DQ6qQ7Zf4p,3AmF!#8<~!#8<4!$_98!#8H-!#|89!uf%D!#8@%D!#f5'KO2S7]O!x\$^!#7A>^!#7A=^!#7A-6c!#|E%6hQ26!#I>F!#|Q?!s%%^Q2_Q!#|R2!$[z'lO3S7_!s=&4YQ4Z!$Y_'O2S7`Q!#|h2p!#|U+S7a!sE&!s/+!#}A'!sA,`!#||-!$Zh+!$ZY;!#}2&8!#|k%7O2S7b!$ZY$!#|m&8!#|m-S7cf!so14\f4!sd&8O2S7dO4f3!$vcN!#}FK61O2S7e!#:/'f!#}FY!t?G!$<?-7!$[%0:O1O3S7gO3Q!$<?/!#{zAa!#[\+BO8S7h!$Ys\!$#VU5SO2S7i!vZ+jO8S7k!tOZ!$%`D!w%G!%Eo-\!%JP-7l!uVM!y2'3?O2S7m!$&-'O8S7n!tt`7mQ53Q3V!xNJ39!$$dY4iQ3!$&R~3F!$Zy:;O6S7oO7S7p!t&[!$[};<O6S7qO7S7r!#E\`!$,u$!%L`O!%ND1KO2S7sO3S7t!$'G9!$'Mdi2e4__x!$'O$ei2f4__x!$'W$f!s+$!$'iK!s%%!$[s$6O2S7u!#G0'Q1=f2Q!#|o'!#lr$4m!#Lv&!%>W%Q4n!#g5%:O2S7w!sE'xQ4mQ!#n_&f9O2S7y!#mU/7z!#g`%8Q3aO3!sk&!tR${Q2Ff>Q1Pf7Q3BO2S7|!#@V%!t4&}Q2FQ4lfAO2S7~Q!$]q';O2S80fCO2S81!#=x$f:!%ME%:!#IN$8!%MH&;Q!%MH0O2S83!#>G$8!sW'KO2S84!$^OY!s+/!$,pHe!s+$f!s+$!$,|DQ5LQ5O!$-&%!%N>-EfPf6fZfafg!$-09E!z%$!#_xt!#Kb~!#Kb~!#KbcS85!#hn~!#hnh1P!#I|%qO2S86!#FU=!sC%!#FU8!sB%!#hm~!#hm=E!#Ad,!#6p&6!}q$7O3S88!#=j&89!#tsEPf0!#i0$!sh%:O2S8;!#U4+2FA!#i1~!#i1~!#i1~!#i1a!|4~!|4kQ7Z!#S8'7\O2S8<O2S8=!|??=!|?>=!|?~!|?C!|92@O2S8>O3S8?!|X6!uc%@O3S8A!#r`K1P!|S&@O2!s0%!sm%!%|Z$!|Z~!|Z~!|Z~!|ZnO<Q5Of0O6Q!#[T'!#\V%=O2S8C!#[M$8DQ7R!#[M&Q7Q!xs&EQ13Q8CQ3nO2S8FO2!#\w4B!#\w0CQ6R!#\w-Q7JQ!#_:,Q7NQ!#_$'Q7!#]301O2S8GQ1QO2!#\e$1!$9$&O4Q!#^r+Q!#^m%11O3!#]-%d!#]6,J?!t,&!#ZC%Q1Dp,2Zs!#3[~!#3[ic!#3C=!sC%!#3C8!sB%!#3C\!#Il&!#l=T!#OER3O6S8HO7S8!%D,,1!#LVG7S8J!tw'FQ6l!yE%K!#Ih%!s3$L!#Gq37S8M!$wX,2HSO3S8!|e%!#=G~!#=G~!#=G~!#=G~!#=G~!#=GD0Q11!#Nj%O!#=:>O!#=:=O!#=:b!$kn@!#^xF7s!#<bA!tt$!s1$!{F~!{F~!{F~!{F^!$I%/!{R-!#Eg~!#EgS]Q3iO2S8P!{F?P!{F>P!{FY1S!#~^$!#9=r8HQ3JO7S8Q!#eRH7t!#fB23gO1O3S8R!#eZ'!#9_F!#9\'f1Q7EO2S8S!#F?%!#3H$!%td2!#9a%f!%;s%p,1SO2!#9g/T!t3$!}G~!}G~!}G~!}G^85O:!#FW'!#E9@8FO1S8U!#Dz?6o!#Dz-!#Fb2C!#Fb0GQ6QQ!$EH5DO2S8VQ4XQ5UQ5Up,4C464!#G4%5U!zU$!tC$5U!$EH~!$EHx!uI$O3S8W!#3d>W!#3d=W!#R@~!#R@O5TO2O3S8XQ53Q8X!$E^V5TO2S8YQ8Y!$E^~!$E^~!$E^~!$E^r5UQ!$E3&!s1$Q!$E--5UO2S8ZQ10!sN'S8[!$E-$!s<,}O2S8\O2S8]Q71Q8ZQ8[!s+$\Q72!s/$Z!$Df%8ZO2O3Q!$Da2!v[$^Q10Q75!{s%!$@$%5U!$D2&Q!$?j~!$?j]7=Q7?Q7@Q!$>S68]!~-?]!~->]f!$>S;Q!$>LEQ!$>E~!$>EF!~W+S8^!sVA8X!$>EU!$>03!#39$_O2S8`Q10Q8_!$>05Q!$={&!s+$!$=o~!$=o~!$=o~!$=oY!s+$!$=c1!#]3E7QQ6DO2O1S8aQ4X!#>{8!#_6$F!$<f$!v=$!#?'5G!#?'0IQ6P!$Ng&1O2!sx&6oQ6oO3!sb3I!sb1KQ6!%A1&13Q1<Q5OO2S8b!tb$!#`t&8b!%KQ$8c!#r&%d!#i+$f0!$<}+!#?c~!#?ch7WQ!u/'Q8b!#|o$e!#4`>e!#4`=e!#^ec!$;rG!$;2+eQ2]Q5!~Q$f!$;i&!%o:$S8g!$;K&8h!s^34Y!sS-!sp%j!%qN,FO1O2S8iO!%o:+S8j!sk&!s/+!st'g01KTS8k!sv$Q!s+$x!%/=&8lQ4Y!%r,2dQ4ZO3Q8g!t++!t%38h!$=%E!$<C3!$=-&4Q7dO4S8mf3Q4\O4O4S8n!#8@B!$;_~!$;_/!%:$$HO2S8oQ!$;W;7hO8S8!$3iC!$:+}!$9G,!%o\$S8q!$8j_37Q53!%TX/8o!%TX%UO3S8r!#;t's!t6a4Q35Q8o!su+t!suBg01L=S8u!t9U!#Ug%L!$6gH!xt%LQ8@O3!s^$!&F]&!%=3[4i!#?>Ao!%?N08vO7S8w!t<C!$;}D!$;CD!$:a,!vxW!&aR/QQ37O3S8xQ3HO3S8y!|c-LQ87!|M-!wGI>!wG%8x!$:z?!%?Kee!s+$!$:lW!$:b15!$:b/!$:V&S8zQ!$:C'7u!$:9/8{!$:9%5!$8z%8!$8z1S8|O3S8}Q4o!#=l'f6Q1KO2f8!#wR&f8Q7\O2f6!$<&$Ff?Q1Pf;!%@{&!#p'$;!%q<'!s}$!$:j,<O2S90fDO2!#>w+!$:h$;Q1;O2!sG%!&u,$Q13f=Q62!t#+!s5$@O2Q91!$:\e!#G%'!s+$!$:bq!%rX,2FAQ5O!$:b5DSp!$:g8F!yl$!$:g~!$:g~!$:g~!$:gY!#Eu&1O2S92g01LaQ8bO1S93!$$65!zA$4!#FK$95!$$6'!$$'$94!sm&6!$$'6K!#G^0!%6p'!#Gc%!#GX%!#I{?f1O1Q1G!#Io6!'$G$3S97!$#m2!$%8N8G!t/0!ss5g01MBS98!#Kq@D!sl&S99!so3g01M\S9:Q!':O&2S9;Q3p!sn&99Q7TQ7LQ9;!%j{$!uY&Q9;O1S9<!u]&f5!uL&2!uo%!$wR0u!&~{$9=O2O2S9>O!#7y$\!#Y2$!sh%!v:';!sf%9>!#KE~!#KE3!'0R%}O2Q1OQ2!#ks%!u<'}O2S9?!#4s&S9!'0+%!'1w0}!'9@?!se,pB1120!#L_X!#L8$!'//&9?!vn%A!#La=!sC%!#La8!sB%!#La97BQ9!#ZCG!#;N6!%rx2!#I_55!s644\O4S9B!%]v-!sH03Q5@O4!&W6-S9CO4S9D!%~`e!#fz$2!%WZ+S9E!#BIC1!#Fjc>Q!$]9+9F!#J-Y!%_5WI!%Z<+8S9G!#E,d!$Y$S7O6S9HO7S9!&;@,;!w0<!x2F!$_G-|!&~87!#DGa7!{S6!&'q$NO2S9JQ8LQ4n!s%$!'Ba%Q7uQ2FQ7{f!&tS%7uQ10f6!}s&!#A/i!&+g$!%[E8lvf@fAfFf6!#@K,O!#=W$!#b#z!#nN~!#nN~!#nNc!s+$!#b#&3Q9<g01NY!#<J&!#_8~!#_8h2L!#9B=!sC%!#9B8!sB%!$>dd!#9<=!#86D!#77D!#6bD!#5af9!$?f0!#4#fS9K!vA643Q4jQ5FQ4nQ2FQ3`f9O2S9LQ4n!#3ZdS9M!#3]BE!#3[0!|U%!#z}~!#z}~!#z}~!#z}YS9NO3O6O4O4!$-N&92Q!#Lw$!#JW@96O1S9O!#Kc9!#MT&M!#nT@NO4eg01OfS9!#M=%O2O6!s$1g01PGS9Q!s^-!%]z%}Q6UO3O4S9ReQ9Rg01QN!#N'%!%^f%N!s/'!%^V&!%_%+!%_[&!%`R'!%a#'!%c&&Q5}!%^b+!s$1S9Sf0O4Q!td09SO4S9TeQ9T!#LM&KQ4_O1S9Ug01R\S9V!%jr$1S]S9WQ3I!'Z&$9XQ14Q3?O1S9Yg01T@S9ZO3O2S9[Q7!$cX$!&[7$!wP$9UQ!so%Q9WQ!sb%1:O1S9\Q!s]']Q7PQ3nO1O3S9^!s^=7[O1S9_!s^$S9`O2S9a!t@$!}D$!se%b!se=5SO1S9c!se&dO2S9e!u#%cb!sc%f!sc=4GO1S9g!u&+h!tG%bits!sb%i!uf>6!%4b%S9j!sg+k!sg$1i!sd%l!sd:5M!t}&mO2S9n!sZ%x!sZ%oQ1VO2S9pO2S9qO2S9rO2S9sO2S9tO2p,2H9Q3pQ9^Q9tp,3H25!s5$bQ9s!s5$6!s5$fQ9rp,3H13!s5$iQ9qp,2H!sC%lQ9p!sC$7!s5$oQ1Vp,3H31Q9Z!&&+$!s$'!u7-[Q7PQ7Q!xs2!xT$!%Vy'3nO1S9uO2!sL2a!sL-^Q5wO1S9v!sL4e!sL1xO1S9w!sL4h!sL1yO1S9x!sL4k!sL$n!s<2n!sb063O1S9y!sb&1VO2!s$/S9zeQ9zeg01T\Q5Z!x-$2^g01UdS9{!#s^$VDS9|O2S9}g01WLS9~Q2]Q9|Q9YQ60O4Q2^Q9}Q!s=,\Q9u!s=6_Q9v!s=6cQ9w!s=6gQ9x!s=6jQ5{!s=55MQ9yO4Q2tQ9}!#3M2S:0O3S:1eQ:1Q3pQ2!'\@+FAO2S:2Q3c!#IJ$!#Ax%FQ48!#TK$cb!'_<$:3O2S:4!sD&!se&!|R%2S:5!'^3$!%w7$!sU$6O2S:7!sU&3d!'2t$i!%p:&!'RT$:8O2S:9O2S::!sP$!#Bd$!%RF4!%;B&!%re$S:;O1S:!t5$=O2S:>O2S:?!sb&!$4z'!sB%@O2S:A!sB$P!}'%:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2Q3pQ!v2$!#Fd~!#Fdh:2!#Fd=!sC%!#Fd8!sB%!$?M]8JQ8Mf0Q3c!${w%3HFAO3S:!$1O-!$[|~!$[|~!$[|~!$[|l!yr/!zPM!$Fyv!$eh>3!$eh=3!$ehHlQ4?!z>$iQ1u!$eh~8H!#Z<SqO!%:],:JO7S:!$<d+:J!$SQT!%Rp$tO2S:LO2S:MQ10f!'s83!$SS32FAO2!}A2!z;%!}A;!z;%!}A~!}A~!}A~!}A?O4Q3pQ2IQ:H!s/$!$\B$!#XY~!#XYg!'N,i!#XYd!#jl7!#j4&1Q9CO4S:O!#Xkd!$3WD!#g+EN!#XI5!#XGW!#eB343Q4C!&sH'S:PQ4jQ!$$;'4O2f7O2S:QQ!&t20!#XEK!#ds,!#X5'!&jd$!#X51!~y%!$r@~!$r@~!$r@~!$r@~!$r@~!$r@C!&tuo!~ko!~VFp!~V~!~V8p!~VrqQ!~J%:QQ10f4!&u^6!~@cD!~@~!~@~!~@~!~@q!#>A$:4Q:GQ3pQ48Q:3!w7%!#P<~!#P<i3!#P<>3!#P<=3f!$Oye!~]1!s%2!$Oy1oQ2m!$Ns&:R!sE&:R!$Mg-S:S!%ceE9Q7d!%c[,7bf5!$&U,:T!$''34[!%c['9O2S:U!%c[2S:V!$NE{!#@i,7jO8S:W!#5IC!%^%g!$L=,4H!$L=+!#LF'X!t3`!$'5$!'Q|+:Y!suD!$c5V!$n|'H!$G?$!'^|'!s^A4@!$/],<O2S:Z!$&L'S:[!ty[MQ7oO7S:\!sg[9Q7qO7S:!'CM+!#QRE!u2+S:^!$+Y-O!$I~mi2g4__x9!s4$g!#;1%B!+&R6!s%54kQ8LQ!%]1':_Q!%\j,1=Q5G!$IK$:`O3S:aQ4lQ!#bN%3f5Q1A!$IK&0f8!ws&bO2S:cQ!%\s$?O2Q7~Q:b!#y'C!#<\N!$Gz:g!#<z$!s+$8!$Gz+!%[[21i!#dJ%p!&be+2cbfEf6fZfdfjp,5H!sF%!$Gt+C!wb$!#=O~!#=O~!#=O~!#=O`7Q:F!s/$5Q:6!#=I~!#=Ii5!#=I>5!#=I=5f!$fD~!s%%!#<p,!#;[f!#I5D!#;4D!#:ID!#9t~4@!#9t'!$^V'Q7o!%rBf!$\y,!#9?S!$?^9=O6!th-!$1W-!#9%r!s+$!#8y0B!$\/H!#9&$4j!#9&'Q7zQ!#8g18!#8g$5O2f>O2Q7yQ!$Ze$A!$Zo'C!s=$!#8cU!#8ig!s+$!$Yk+:!#8r9!&tW04bits!#8r6!%mW~!%mW-!#Zc~!#Zc~!#Zc~!#Zc~!#ZcM:!%mG>:!%mG=:6f!%Wi~!%WiS8HQ:^!#42,:^!#p?Y2<!$eF$0f!+`f$!}q47f!+#_$3!$$c$1AO2!$$O'!#B}'!|q%O!'~^$!#BZ~!#BZ~!#BZ~!#BZ`:Q:EQ3pQ3dQ:9!%Bp~!%Bpid!|t>!sC%!#zu9d!|t~!|tV41Q8H!#>$1!|tPQ43f1O2Q!%a16!|f$p,1iQ3BO2!#:h%Hi!|S~!|S~!|S~!|Sd!#:5~!#:5i!+<}>:!+<}=:9!#:5~!#:5W!'?s/!$deK:8!$b',!#:gSPf0!$z0'0f1!st$!}#83d!|v~!|v~!|v~!|vm!$'k%SQ:D!s/$!zU$!#w~~!#w~hQ!}2>!sC%!#w~9Q!}2aQ9KQ!$Xn>1xf;!$Xm~!$Xm~!$Xm~!$Xmo!z^~!z^kR!z^?R!z^>Rf!$d~~!$d~I!$#aC!$d~~!$d~8p!#ZEg!$r#64q!$d{+9LQ10f5!'8U$:d!#Xyc7!#30?:!#30~!#30~!#30~!#30o!#NI%?Q:CQ3pQ6zQ:>!#3D~!#3Dh6z!#3D=!sC%!#3D8!sB%!#E0~!#E09!&0H,7D!#D:O8KQ7H!#C}4Q!&/v~!&/v~!&/v~!&/vbLQ1AQ!$[Q$e!&~u+:!,=o+:=!%4[':f!s/'g!%4^/:!,=a4:h!%4a/!sk,!x9$0S:i!#O3~!#O3i>!#O3>>!#O3=>!#E#a7CQ:f!}/]!&$UI!'#[$!$T:-:;O1O3S:j!#O$V8SQ!'#E$!x[2!}t+!&$'-!%,>4!}z~!}z~!}z~!}zK!s+$!%h?'Q3pQ:AQ:BQ3pQ8ZQ:@!|w~!|wj8Z!|w>!sC%!|w9!sB%!#:z~!#:zD8^!#:zR8`!#:z~!#:z~!#:z~!#:zt:eQ:gQ:hQ!#9c~!#9ck@!#9c>@!#9c=@!#9c~!#9ck!%zy$!#9P^8_!#9P~!#9P~!#9P~!#9P~!#9P42PQ1V!s/$!zV$9N!#Ym~!#Ymi!&M\>2!&M\=2O!#Ym~!#YmI!%PHD!#Ym~!#Ym79E!#Ym{9J!#Ym5N!%LIE!#Yj]2lvf?!#Yk~!#Yk~!#Yk~!#Ykr!%5K2!%5O&!%/4&g01WlS:kQ5ZQ5vO2S:l!#Q;$:lQ1t!%n5%!sT+Q!sO&wO2S:m!sO&m!&4W%!sO7xO2S:n!sO&n!$/U&!sO6yO2S:!,EY%:o!sO>zO2S:p!sO&p!#uP$!sO763O2S:q!sO&q!tr=64O2S:!,oZ%:rQ:=!sO;EO2S:s!sO&s!sO>LO2S:t!sO&t!%]'$2!%7'3O2O2S:ueQ:ueg01Y0!%BY%9{Q7:Q2]O2S:vQ9~!s4%Q5vQ1t!%5Y$!s=0wQ2>!s=6xQ2<O4S:w!s@4y!s@&x!s@4zQ:8O4S:y!s@363!t3864Q:=!s=6E!s=9LQ2NO4S:zQ2tQ:vO1S:{!%D$2O3S:|O2S:}eQ:}Q9ZQ1VeQ1Veg01Z9Q5ZQ:{O2S:~eQ:~Q3pg01[BS;0!%DV-~g01\JS;1Q3YQ6AQ6HO4S;2O4S;3Q2FQ!sT2Q!sO&?!sO&4O4S;5!sO>J!sO&6O4S;7!sO>8!+$D3]!'Kw';8Q6@O3S;9Q3ZO4S;:O4S;;!%7S$;<O2S;=!%7:$!yq%6qO2S;>Q!&5C$2>O2S;?!#>G~!#>Gh;!#Zm>;!#Zm=;>!#Pt~!#PtH!%f|E!'+^'!#QFR!xD%13f1!%|c%!#H15!%9K~!%9K~!%9K~!%9Ky!|?~!|?R?!|???!|?>?!|?~!|??!%8G,!#QC@?Q3>!+q@,;@!|BP:M!$S=%1!'#e$;A!#5\%B!|H7!#Zw~!#Zw~!#Zw~!#Zw_!#De$!#4d$!&'',!wI%CO2eg01]PS;DQ5ZQ6AO2eQ3Yp-0g01^US;E!#;Z%;!'vt$_2S;F!#;z+g01`6S;G!sK-S;HO4Q!su%;HO2n!vF'20101eQ;3eQ3pQ;5Q;=!#;l+!'+_$8b!'be$;I!',r$;JO2S;!#6r$3Q;IQ6>O!+w4$!~n~!~nXQ1a!u4'!uH&8bO2S;L!,c,+;I!#NY1!#3I4K!#3I>K!#3I=!--E+A!'qC$;MQ26fD!s3&NQ6cQ2ZQ2@fL!s9&OQ4:fP!s3&PQ1uQ4}Q1lfY!s9&QQ6Wf\!s3&RQ3vf_!s3&S!$|OV!&Lj/qO!&KI1!sM5!&LG$8lQ2iO3S;T!'bE,!sd$O!+_xZ[f9Q:UO!+_s-8mf3Q:TO!'a7E!%~h[!#?xE!&B[/LQ3PO3Q5A!'`DK!t0G!%J#-!,Nq&O3S;U!t23!,el&!#Xyb!tz]!+ag'!t1C!&MH,5BO!,<lb5AQ53Q!&M+'!srC!&LTC!#[sE!$}HD!$}%K!y^/!&o|&!#6G$VO3S;!']1&O!$k>~!$k>2!$k5F!#8R+3f3!&Ex$!&Fx$1YQ4C!#63-Q4nQ8!s2&S;XQ7yQ6]Q7}!sJ0!$}v$9Q8|O3Q4o!$kg+@O2S;YQ8~!#I<+9!'ty%!#^sC!s+;!#_3B!$}]_!,:3/;IfEfIf6f[fgfmp!$k_3D!wz$!#Aq$c!#>A,\!#>w,!#?1$!#?I$!#?g$!#?y$!-#I$!#Aq8!&h'~!&h'~!&h'i!&C|/1PQ7Y!%A>%!&eA?!#?\$!#?t4!#?n_!#?V,!#?z9!#?;4!#Ar$3k!#Ar+S;!$#$>;!$#$=;!$#$/!'z5BfWQ2WO1!$Y2~!$Y2$!#5k?;WQ35Q!'2J+!$Y\J!'R\1>!&Gk$!#Lv,!$mPV!'#L$3n!'34%!#D[%3f1!wd,!#3_3!$m`%3n!-'q$3kfh!$Y{;!{7%!#M<\!&Qr~!&Qr~!&Qrd5Of5O6!#MC-8F!#MC%D!#hR%e!#LD%6?!#M;'Q!#M6+4O3Q!#M1-Q!#M++4O3S;[!#M++[!#M+55!#M+$7Q;<!&Q}/2FQ43!tU$c!}s&\!#4&'3pQ;LQ;\!#Xk~!#Xki!&:<>;!&:<=;!&:<d!#?e?!#KE0;TQ2s!#Ka:UQ2r!#K=>!&oTf!%3XD!&l}D!&l7D!#F4f!'U:<!,$G/!#FrD!#f&Fx!#F79!#F5o!#F/H7uQ4jQ4o!#EY&]Q4kQ6]!&=N1!#EY%4Q:`O3Q4lQ!,Xg$7{f>O2Q;Y!#Fp/8!'yT$;^f9O!,XN~!&e55!#ET7!&e+:6fZfffl!#EO4!#7t$!#`Bt!&dx~!&dx~!&dxe!#7w~!#7wg\!#7w>\!#7w=\f!$2Fs!#7q62i!#[y,!#\A$i!,r]'!%ZF$;_!s[&;_!#\6C!#\<07Q4[!+>x-\f7!%Yh-!&^E;7bO4f7Q5@!#\ZF!#8|D!'$8f!&~5E!%'k9hQ8v!%DWf3!#nEJy!#HM1!#8Xu7!yu<4n!#7Z,=f4!+4K3k!#8N/;!&jD&4!&xU%6!+2Q23Q2Ff;Q7|!,9s'7{!&\O$!-Y}%1!&w],7!#Xc$8O!,W8%!%kOA!#8p`!$~0$!#8a8!&vb0fp!&vY1O!#6=$!#8Y~!#8Y~!#8Y~!#8YYO4!&PG'!#K`'96!y5%95!#K`2J!#K`66!#K`<6O3S;`!#K`+`!#K`57!#K`$;!$Eb&!tT'!'X/&;8O2S;aO2S;bQ;?O2S;c!sL&!$/R$2S;dQ!-dl%1`SS;e!&RM,;aO1S;f!'A{$3ZO3S;g!#r=~!#r=X!#;G5!&8R>;!&8R=;!'w<aQ2!#Y3m3FQ:J!#Xa-!%VHV!#hD6!y'%hO3S;!&p5';jQ;@!+d[N:LO!,HP-3f1!s~&kO2S;lQ;!/&20!++\&!#El%!s{%!#El~!#El~!#El~!#ElZ3pQ;dQ;g!}T~!}Tk!%G1>;!%G1=;!%G1a!}Q4!'wsO;hQ3>Q8>!#t+'!|69!tt$!s1$!$/N~!$/N~!$/N~!$/NYg01aS!#:7&;aQ4!#ND~!#NDjb!{M?b!{M>bf!$BC~!$BCG;j!$AqR;l!#FN3!$Ab~!$Ab~!$Ab~!$Ab~!$Ab~!$AbL!$7v%a!,+w$;!$W/$S;n!{t?n!{t>nf!$Ax~!$Axd!#B;$;i!#t;&!ul$oO3S;p!#tA\!$B6&Q;k!sx$!#t+9!$B1~!$B1~!$B1~!$B1aQ6yg01bbS;q!,Wc'4X!#UI%!#U|$!xR&rQ73!$Y<%;qQ6uQ1Pg01c<!s]+!sU'!'gY%!#Va'!,4x+!#:d~!#:di!,ED>;!,ED=;r!#C3~!#C3B3TQ3>Q;o!#C3Cr!#C3~!#C3~!#C3~!#C3`S;sO4Q9U!#P+%;ag01c^S;tQ4_f0O2S;u!$e\$;u!#8x&vO2S;vO2O2p,4W496f1g01d!-#}&;aQ!sd%1O2S;wO2S;x!sg$wQ;!sa$y!#QB$!s<,mO2O2S;zQ71Q;xQ;y!sB,!tA%!'~^,6tO1S;{O2S;|O2Q74Q;xO1!+#4@;wQ;w!~7&;wO2Q;vQ;!,BS:3Q!,BSD!t;'!,BS53!xo%!,BS3;!s%$!tR&aO2Q6vQ;{Q7;OBO<O6f0O4Q;z!$z5~!$z5i!xR1LO2S;}!y8&}Q7ZO2O!&s`>!se2QO2S;~!se&~!se-!#4U8!sd2VO2S<!/8_$Q<0!sd-!#[Za!#?g4!#nC%xf1!&Iy,<1!#[rZ!#Qp?iQ3!-^q-<2!#6;A7Q35Q;p!$6T5!tL9!swI8?!sw+!#m&H!vX'!#\S$3f0!#\P$<!%sF$!&nH$3Q<3!#<~$<4!#l]$!x?%kf!%ip%2Q;A!$fH75f0!xc&c!&nk%fa!%iw{!#]-~!#]-~!#]-ci2h3Hx!xQ%hO2i2i3Hx!#5L$ii2j2!s2&jO8!${K2Q!+'Q$!xa%5O2Q;C!#84%!#i#%Q!#hz/<5O1S<6g01doQ1>Q6@!sa$O1!#i1%!#kQ%!#k1/9O4!#kX4:!#kX<:O3S<7!#kX'<7!#kX5;e!$}u,g01eO!'<r09{!st%O2S<8Q;2Q2^Q<8Q;4!s/'6!s/':Q2tQ<8!'/h+S<9O4S<:eQ<:Q5PQ9{!s%$!},$2S<;Q7:O2S<<Q<<Q9{Q!s7$p-0f0!sM+p-0f1g01fXS<=p,3RNGQ9~Q9UQ7:Q!,En,f1O2f0O2O1f!,Vy%k1si2l1k!z8$12_!#?m$12k12l!s:&B!s:'_12!/s`$BS<>Q9~!tX%!t7$|Q2]Q6!~#$4Q4XO4S<?!uf$<!sN962!sN+@!sN==Q3nO4!+Id+S<A!s{@D!s{+B!sN=<Q11O4!'ew$<C!wR$<O1S<DO3S<EO3S<FO3S<GO3S<Hg01g]S<I!vr%!+s%&!#]A%6vp,3FpF!,W~&vO2S<JQ;s!#=2~!#=2m!#sQ%a!#Ls$;mQ8<O2O2S<!$cY><!$cY=<Kf!#pu~!#p7WEQ3>Q!#ov'!#<?ApQ3>Q!+ub'O7!#pCG1Pf0Q<3!vd%<4Q8B!#:6%!+ub~!+ub%!#}9~!#}9~!#}9d:Q!#5@4<6!~]$O2S<LeQ!s&'5PQ<<Q<>Q<@Q<GQ!~'4!,s`$!~'+!}x~!}xr86!#\;%6q!#\;$!}v'M!}v?M!}v>M!}v~!}v<89!#_oF88Q;o!+,c%!}WR8;!vF&8:!vF&!}X~!}X~!}X~!}X~!}X0!,^D%O2S<NeQ!s&'!}X,AQ<F!}X+Q13Q1e!$Yp$14Q1JO1S<OQ;J!#_p'6u!#>['1S<Pp,4FpSs!#<~%<P!$-R~!$-Rj!#b],!#b$'S<!&0w><!&0w=<Q!#`+~!#`+H3T!#`+B<Q!#|9~!#|9~!#|9~!#|9chhS<Rp!0:_&!-0r'Q1Q!-h]$<SO1S<T!s<%!sN%3Q1=!sF$eO2Q!06F&QO2S<U!-p;%000g01iIS<V!t%,1R!#O5+<U!#YM%U!sB$!#T@&g01j0S<W!s[-0!tX&2S<X!sf$!s7$!sf%P!sf$1!sf1WS<Y!sf,<S!uF'e!uF$!sN+k=S<Z!sN6<Up,1S!sO'Q1e!s;%!s+$R!%+$'!v/'!s7$!v-';I!v-$!%-['<[!v,,Q<V!%+e+!v#/[!v#&[!v#0Q<W!t:,!un/[!un&[!un0Q<Y!sU,!u@';I!uh-Q<Z!sH5<[Q8b!sH+;I!s:&!ua%!-Cb%!y$,5N!y$&\O1!s9'L!ut&5NQ5O!ut%!-DB&<]!ut1!sv'6b!ut-]!ut&]!sB$!ut/!sU'10!tG&!#Zl$!s4$!s]%PQ<]!u|4!s]'<\!tq'O!u|2!sH4<]Q5L!sH+5O!s:&!u|$!$G?&3q!v$/3q!v$&^!v$'!sN'!v+%3qQ3r!|&&!sf,S<_!v00!t&049!v4-_!v4&_!sB$!v4-!sY010!tW&!v8'3q!sa&PQ<_!v83!sa0<^!u@'r!v<1!sL9<_!s>&!sP+3r!s>%!yB&!/p~%!{},1D!{},3k!y/%!/qK&<`!y/1!sc'!{}0`!uy&`!{}4!t:+!{}/`!um&`!y#4!sU+!{['3k!y#2!sH4<`Q1D!ua,k!s:&!{}&!-K?$!x{,2>!x{&a!{},K!ut&2>Q1d!-Kr'<bO2Q5L!{}2!sv&2?Q2FQ6\!{I$L!$Ie%!{u-!sM&10!t?&!xc'2>!sy$Q1P!}D$!{u3!s]&<a!uR'b!{u3!sH35LQ5K!sH,b!s:&!{u&!0GY%!#8v,}!uu&c!{r,!#8s+}Q!0M4&}O2S<dO2Q22!{l2!sy'!+<~%!sO$eQ2FQ23!uW$2!s:$!{l0!sY/}!v+/1}!t-$Q1P!s^$!{i3!s^'<c!v,'d!{f3!sI422!#8_/<d!s;%!-^J$!#n|713f!%0\%<fQ13fV!s3&gO!$UB&<g!#E?%3Q<fQ<OO2O!#o>F13fb!sr&hQ13f[!s3&i!t#,i!t#,h!t#0!#oX>13fg!sq&jQ13f`!s3&k!s~,k!s~,j!s~0QQ2RfDQ2TQ2UQ!0FB%!wu$Q<eeO1!~1+f?O2S<lQ10f?!sH&fL!s]0!{Y%Q2?!s]0G!xU$f!-/D&fT!t91!~{$Q1ReS<m!s]/O!s]%O!sH&fc!s]0!#9c$Q6b!t90!0V]$f^!sE&fkQ!sz1!0,=$ff!sz's!sF2!%d4$fn!td+!#Je,!%{{-!#Jq:!#JS-!#Jk-!#JY-!#JM-!%+T-!%+H-!&zYF!s%,^Q!,}u%!%B,1!+i2$dO2O3S<n!$ur&Z!$u{+!sQ+8iO3S<o!$eH&!-{j6!#qK$!,~9&!sE%!t/%eO2S<q!s:1bO2!t]:`O2S<r!sj+!+j>+!0Iy'q!tF&<p!tf$O3S<sO!%b[,!-$$%!un3!uX+<r!tI'!+kx&;TQ!uS'!uU/!-%''!u4+!sX+!u++4Z!ue,jQ!tW/!tU+!$h]G!s+&wQ2]f:O2!-~<-f3!'D60!sQ/;O2f<!sQ-5!$i2E4!sh0<O2f9!s\0<!sF&7b!t%/O!/y/\!/Y,P!$WFB!+F{'|O2S<!,us&S<uO!%CwE!s=:!-]HW!,wN$}O2S<v!/4s3!uDG4fQ!/@T1<v!uS':O2O3Q4@!/VH,!uRZ!tQ@<t!vo$!u0'!$\'_!sr&!/rg&3?!#WZ$w!t&+!'2$8>O6!uT^<u!u&D!tE9?O6!uEBwQ35Q<!,|l-!$pmY9!0PoA7iQ35Q!%N8'!$q?D!{+n;U!zy2S<x!$FGN!'92%f!%QZ%CO3!{:3;UQ37O3Q7i!{2N!vh:7f!vhBe!vhi!uzK!}x5;UQ3EO3Q7e!udO!t2?5C!'RE3c!'RE3!#6_Cd!w8Z!|L:@!|LC4cQ!+uO-!tpFI!vD`4@!{-0!#4w_;W!$i|,7Q;VO3S<y!t$+!{{E<y!wg&!sl';W!#8}%<OO2!+Wx9O!%4}|gi2m5__x1!$0L$mi2n!s5$!0PR$ni2o!s5$!$>n$o!s+$!'@yT!s%+1OQ;X!#Mb&c!-qA'!#N'$f4!#PG'f=!'A/$!#N7'10f;!#OQ,f<!sH$!+eJ'Q90Q2FfAQ10f>f=O!#O_+!#Hn'!&Y3$f<!#Hn&<S!tM+S<!'T[%Q13Q;^!sQ%!#Wg%f7!'B]$!tX+!sw+=!sw%=!sw+!'UH&:!sc,8!ts%!#VM+!sG$>!$~k%=!$~k4!'v&$!/9I$fHQ1Pf?!&|j&<!-tv&?Q1!+=q%!#N|$=!#No%{Q13f>!s3&|!#N|+|!t5/3Q<{!#O%'!td%!s+n!%X4Zm!s+$n!s+$o!s+$!'E:3d!w=&o!uO$fo!x|$f[foQ3qf}p+01Efw!%$O'fZp,1Sf~p+01Ff8f`fsftfFp+01DfEp+01Kp+01Rp+01Xp!%$m-3HSaO!#k6$!#n&$!#kx~!#kx>Ei2p2H!-v3$pi2q3H!0:+%qi2r3H2!/[~$ri2s3H3!s@%si2t3H3!-vO$ti2u3H4!~c%ui2v3H4!~v%v!#xgBi2w3H4!#3Q$wi2x3H4!#3d$x!s`Ey3H4!#34$yi2z3H4!#3P$z!s`E{2r!ud%{i2|2q!s2%|i2}3H4!sK%}i2~3H3!w^%~i303H38pB213!sF%ti313H36!s9$1i322r!vD$32i332q!s2%3i343H3!t,$34i353H3!s@%5i363H33!s3$!-}j$si373H!t,%37i382r!sE%8i392q!s2%9i3:3H!yE%3:i3;3H2!te%;i3<3H2!wW$3!y/%ri3=3H2!s`%=i3>2r!x'$3>i3?2q!s2%?i3@3H!#8#$3@i3A3H!#8:$3Ai3B3H!/#|$3Bi3C3H!-{o$3Ci3D3H!/$+$3Di3E2r!sY%Ei3F2q!s2%Fi3G3H!/$?$3Gi3H3H!-}-$3Hi3I3H!/bl$3!{B%qi3J3H!0Q>$3Ji3K2r!tF%Ki3L2q!s2%Li3M3H!0dQ$3Mi3N2H!tQ%Ni3O2H!uq%O!sv$!0iN$@i3P1r!s=$Pi3Q1q!s1$!{l%!/v#$!'a[$!%c-$!'Om$F!#~Y7!,_}-O2S<}eQ!s&'!#~^+BQ<E!$184!,_P$!$18~!$18y!$<2&8V!#8/'8V!$1B0~!#~H>~!#~H=~!$<:~!$<:]!%_K2DO2O3S=0!#BUM=0!$2&[!-<s,DO2S=1!w?+=1!$2;~!$2;~!$2;~!$2;~!$2;2!,S]%O2S=2eQ!s&'!~[,CQ<D!%^f/!$Kr6!-2-$G!$^T'O!#35,!-1{$8bQ1GQ9=p,3FpS!$2K%9=O!$2K~!$2KuAO2S=!+%c>=!+%c==3!$2F~!$2FI!'|Z&!$2F;=3!-$N~!-$N~!-$N~!-$Na!#;^~!#;^n1SQ8b!#7D$8cQ!-p'%=4!{W?4!{W>4f!%gze!%g}D5=Q8g!/mW/2i!#m9'S=5!sM&!s/+!#qd4!/n/$lO3Q5>!#oC'=5!#mu-O!%hQr!%VSg!%hs~!%hs'!,Rq~!,Rq7!#@w\!%i8'!sSA!%X1$!-f;}!s+$!,R=`!,Qr$8{Q!,Q9$!-d\&:!#Wt&7}Q7~Q!-d1082f;O2S=6!#B@+6!%Wo$!-ch~!-chb!,P+@gfmp!-ch~!-ch~!-ch~!-chuO:!%XR'!#Cm4!,%a%O2S=7eQ!s&'9!#DX%!,%,-g01kcS=8!sh&!$k2$<<Q<?Q<HO3S=9O3S=:eQ=!/>]$u!$fL$=;Q=9!,qA$=;g01liQ12g01n0Q:{Q2t!$jX%9|O2O1!s6$|O1Q2^!+vK$o3S=<Q2!/j8&Q2tg020LO1O5S==Q5tQ3!tV$3Y!s/,6HQ2tQ3Y!+C~%=>Q2^Q7M!t#$g021QS=?Q65!t4%!s>&Q=?!/RF'!s>36F!s95M!tz%!s9&!$mW,=@g022V!&cE,!13I$!1c:46!sA0!/0f0O1S=A!s71!s;%BQ:0Q:|g023!$9:$VO2Q<9O5S=CO7S=DQ!wM%EdQ=Eg024Bp,2fxQ12Q!vM%=>Q=@!sk%Q<9p,1RQ5VQ5WQ5XQ5YQ=BQ7PQ=BO1S=Fp,1Mg025MS=Gg026`!vA$!uO/!s//6Q!u%9HO1S=IQ2^Q9|Q5^!$V,$!s4,!$V3&!s9-G!s4/2f!s40g!s40h!s4+9x!s/&6M!sF,4X!sF+60!s=,5`!s=,<!s=-b!s=,:Q6;Q1Ag027ig0291S=JQ9vQ9wO3S=K!/ko$1MO1!#?>$!sg&d!tk/5e!s40!u=-{!s=-!u8+g029]Q5IQ6:g02:eQ9xQ9w!/m$%x!w$$!0rB$=L!/m5%!ty&9Q=K!%iM%!v$%u!t,-l!tR0m!s40n!s40o!s40p!s40q!s40r!s40s!s40t!va,F!~''!$1V+!s$YS=MQ2^g02;mS=Ng02=3!$u7$Q4X!,$V'=NO1O3S=OQ1EQ6L!tU%!&rf24Q4MO1!&rk74N!s=+!&rZ'!&rI'!&r87!sX-!&r8-14Q4LO1S=P!&r@7!s=-:z!sF31F!s|8!%@s'!sB7G!s=82f!s=9g!s=9h!s=84T!s=9W!s=9X!s=85_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9!vI95!vI95!vI95i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=%!&zL6!s$cQ2^Q;1Q6A!s/'?!s/'J!s/&;9Q2tQ;1!~u%Q!s],!%+M$;1O2S=RQ!&yl$!s_%6A!u;%!s=0?!s=&tQ=R!$?9%=Q!sn&<<Q9|O2S=SQ9~!s4%Q<CQ6M!sn&!s=/BQ6F!s=6A!/{O+!sB4@Q65!tI&S!#6E,9S=TQ9S!#Bf%2TQ9{g02>9S=UQ2u!,C_$2S=VQ9~Q!s9,Q!s[$O4S=W!#Bl%Vg02?B!#>Y+3Z!#>\%=CQ!,DO&8Q=WO3dQ3[!t7$UQ=FO2f6f5f4f3f2Q55Q=;Q=9!s+$!#DI+f0O3i3R1lpB013Rf1Q=Df0O6ONQ7Jg02@CQ9XQ9UO2S=XQ=XQ2Fg02@oS=YQ5Zg02B4Q=TO1S=!sq$Q2FQ7KQ9XO1S=[Q!%uc%2C8S=\f0g02D?g02EGQ:0g02FOO2Q=ZO2O2Q6HO3S=]Q!,Ah&f2f1O2!,Aq%f!vF$^O3S=!1,z+13P!t\%G!,II-=TO4S=`g02HVS=a!s@$3RNGg02I^S=bp,2fxp,1RQ!#Am$Q=GO5S=cQ!sA&f0!,>e'g02J_!uT$O2O1S=dg02KaS=e!,>O$Mg02Lh!sF%3S=f!sp$O4!$$#$S=gi3S1R!vu$SS=hO2Q7JQ=XQ=h!s/'XQ2FQ!tq-Q!tT3!#Bp$ig02Mk!%f,$fQ9:Q4X!1q+$O3S=j!tD&Q!,EC,f0Q9`O2Q7PQ1dQ3r!,;u&AO2S=k!uB%lO3!sY3!,FZ&3@O1S=m!,E|$=n!so&>Q1>!+<>'!1Dm$=o!sz&pO1S=q!sx5d!sb&3Q21!tV$4Q1z!$'L$M!tU%r!tU=1!us$s!tU&t!sq$!,pX$1!s[5m!t8%5UO1S=uO3Q!z;'Q=\f0!}f$[Q=t!s/&!t2,gO1S=v!t2$!sB'd!sT'n!s8'`!s/'m!~@$[O1S=w!#5</!z}'xQ!z^0QO!'4x,i3T2R'!x~$TS=yO2S=zf0!xw$g!xw$Y!z}$Zf!uU&=[Q!{u/!%C/$=^!$0X&!{g+Q=`!y[;1Q=dQ!zW0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q=iQ!}x+S={!%Qy'!sW<!,L0'=IO2O1Q!#4:'Q=OO3!t>B>!t>0!vH%ef0O1Q={g02NmS=|Q7K!s8$7Kf1O1!|u&7Kf2O1f1f0!,Y\';tf3f2O2!s/%1!#4;$!&h+%!sI,!#7j$!s/$0O!,|K%7Kf3O1!sA$!wt&S=~Q=}!sB&4O1!t$$!sB&g02OKf2!tJ%f0!#n2/!s-%0i3U2b2!|g$Ui3V2b1!s2$V!vj$aS>0Q!uM4=~!y8$U!s+$VpB1!sO$1f0Q4_Q9WQ4_Q=B!#4$$>2Q=!%?T&=B!-K0';tQ4_Q>!ux%!sV$FO2O3dO!$4C$FS>3!z]'!su,g02OoS>4!s7%O2dO3Q=FO3S>5Q55!#=K$!s+$!x-/!#:P+f0!#:O+>6!xE+@!xE0i3W1b!uw$Wf1Q>2f0O6!sw;Q>2!sx-7!sx+?!sx0Q>0Q!v:2H!v:&8Q=i!v:'H!v:38!v:,i!v:29!v:1HQ9ZQ!v5&H!v5&iO3S>:!v5'i!v53!t|-Bf0!{</!up'8!up4!sZ-AQ>8!uX-98Q=XQ=yfBQ3p!|M;B!v41!#9x-B!#<_$=lO3S>;!sA2=nO2Q=qO3S><!s\3dO2Q=rO3S>=!s\3!#;81S>>!sc3mO2Q=uO3S>?Q=[Q=x!sD,D!#5g6QS>@O2S>AO2S>BO2S>CO2S>DO2Q>3Q>5Q3jQ9UQ>2!w34!z',D!#3J1013WQ>9Q>:!sd'8!wq>E!wq62Q=i!0PD,=F!0PQ-pQ>;Q>Dg02PRS>E!ur,WQ9XQ9_!yO&!s2$!yO$S>FQ=[eS>GO2S>H!#CR-Q0S>IQ=MQ>GO2O2O1!#AW$g02R4Q=J!'T2-O3S>JQ=kO2S>KO1S>Lf>Q>GO1!#H&%>LO2O6!w5&>HQ>LO3!zi&>LQ9U!s@%f0!y$$!vC&!$'K$!$y0$!s_%!tM$f0!t6$O1!sR+!0q/$9UQ=lO2Q>Jg02S:S>M!to/!#zp;!-1]%!xQ$NQ1OQ1U!$s`%=!2A4+>O!s/'P!-1X0A!'{x3>Q!'{x/!v1%R!#nP,0S>S!#|6~!#|6>Q1aQ!wn+!2HC&>JO2S>UQ>R!s7'K!#q/0S>V!#|o5I!$t,>I!$sI=I!#|S';MQ26Q!'2c,Q;OQ4:Q!'2U,Q;QQ6WQ;RQ>OQ;SQ3vfb!'2M$>W!&Tc6!$,H1!,;Rf!,GL~!,GL7!&Rv:1Q4p!#xH-!#x>W!,<:68LQ4jQ7{!#?t%!,y0'8!#Ck$4nQ:d!#w2E!#vl<!,Gn>F!1Wl0!#rn$9i3!0G5'!$Fv$!&{z%!#r\,!#rn$!#s:$!s\%!#sd$!#t&$!#t<$!'#d>!$1T~!$1T/S>!u3%!#v7~!#v7Q!s+$!'m%%p!v}$!#5w;>NQ>PQ>QQ!#4e~!#4eA>TQ!#426:!$1_>:!$1_=:4!#42`Q!#4'&!$]\B!&aq:o!1V#'nO2S>Y!sP&>YQ!$x/6!,#9f!,;Gf!,#9f!,8VD!#6nD!':7P!#6L;:^!'9h~!'9hY!,7o$!+}n$:cQ7uQ!'8f$2FQ7yQ10f9!'iA%!#75C!#7MT!,7EyFf7f\p+01!$_+%!+}W;!'8v,!#8>~!#8>~!#8>$!#6v$!#8>~!#8>cO4O6Q9VfCQ9`O2f0O6i3Y1A!sC$YQ3pQ><Q>CQ!#Ja3=m!#Ja+=m!#Ja%[!#Ja$\O2S>!-$r,!#J\%\!#J\'g02THQ5IQ13Q=oQ=LO2S>^O2S>_O1S>`f>Q>\O!#JS'`!#JS-]Q>`!#JS+`!#JS/q!#JS&g02UPQ2]!#JL%7PQ>_Q=p!$N>&U!#@p%7PO2!#J~%>^Q2!1<z+=p!#Jq'!$FA~!$FAg!#V:$>^!u'$S>a!#;R=!sC%!#;R8!sB%!$Zba!#HH4<!$NeJ!$ZH$!sm$3E!-lH$>b!$ZV%=LO2O3S>cQ53!sJ&>bQ3H!1GiI!s+$!&'P&!$qe'1>f0f1O2S>d!t/$Q1>Q>dQ1AO!1G`'!#5v$f!-'>$!,%T+B!$P4~!$P4~!$P4~!$P4]>_g02UmQ>^!&87~!&87n4x!1S'$>eQ>!2r|%>^Q4uO2O2S>f!}9?f!}9>ff!&P5g!#EP=k!'8r6!%>@19C!%=:'9B!%=S0!#EVd!#Cs:b!s_+7j!%1@[!#3hF7!,E#5!,61/!tpE!tcQ4gQ9H!%+ka!#5]$>eO2Q3>Q>c!$OSG>cQ35Q51!$OS5!#F[]!+j>7CQ45!#V7+!%#F'3!,Dv$2!%$~$2!+0K&!,wC$7{f9!%&t%PQ>e!#79%5f6O2!#>P%g!|h&g!|h&!#FQc!+8F41S!#8&-!+8F$!#Em3!+8N{!$N/~!$N/~!$N/d2O6O8!#EN$=n!#EN$p!#EI+=Q>B!#EI49c!#i+,c!#EI%h!#EI$iO2S>j!#EI3i!#i#,3Q21!#c|+k!$&%&>lf>Q>iO!#ED'l!#ED-jQ>l!#ED+l!#ED/r!#hqA3!1[s$=k!$'>'!sZ+!#hy+rO2Q>JQ!#htI!#Y{~!#Y{J1y!vd,mQ!#gW/!2WN2>nQ!#^2~!#^2~!#^2~!#^2PmQ>nQ!#PY~!#PYud!~14>Q>A!#PT5s!#PT,s!~1&o!~1%pO2S>q!~14p!~1+!#x1%f>Q>p!}u+!#xH+2S>r!~#,q!$4t/!~-%!s8+!~5/!sM-!~<&>r!#4W%t!uL4?Q>@!uL55M!uL,5M!uL&s!uL%tO2S>u!uL4t!uL&=uf>Q>t!uE+=uO2S>v!u>,uQ=u!u7+=u!#4?/u!u%,v!wO&m!u%/f:O!+H=/i3Z3Hms!sC$!xV%F!s2/i3[4__r!xR$3[!t$$Zi3\4Hinv!s4$\!#9m&11!#9m40!sh$]3Hfr!sS$]!sSE^2H!$=N$^!sRC!sL$T!#;<'!sL-12^000i3_1e!u-$_i3`5Hacc!u]%`i3a4Hac!uK%ai3b4Hsok!s4$bi3c3Hf!{4%ci3d3Hv!s3%di3e5Hpin!sk%ei3f4Hsc0!s4$fi3g3Hs!sx%g!$?J<!$+m,7Pg02W9O1!$+t'!#~$'!$?f$<O1g02XPp,1M!#_$%1x!$3n+!$<s0>F!$%y%!s>3[!$%v%!s>3h!$%s%!s>3o!$>&?>s!$%m%!$=z7>o!$=z/=v!~7-v!$,q$!sO&h!s/'[!s/'F!s/'sQ!$=v7!$=s=!xw%O2ei3h4Eidx!wL$hi3i3Hh!wY%ii3j2RL!s2$j!s+%i3k4AmS'!s4$ki3l2Cl!s2$li3m3Hi!y|$3mo").
Qed.

  Lemma icl_r16_bad : i = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B16) M s6a_rom) (mkst R' (zw icl_X16) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb) /\ getr R' 19 = zw (bits - cb)
      /\ (forall q, reg_in q [19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H26 H13 H6 H17 H31 HFA HS HSa Hh Hcb Hbits Hi Hlv Hx DS AmS AmF Zs C408 C464 Clv W496 FpF FpS
              FpSs.
    intros Hi0. unfold SHB in H25. pose proof H17 as H17'. rewrite Hi0 in H17'. unfold icl_B16, icl_X16, icl_m496.
    symF_open s6a_segs (CFG [] [] [] [icl_X16] []) 10%nat [false] (@nil (option expr))
      [(9, EVar 32%nat); (20, EVar 33%nat); (13, EVar 34%nat); (6, EVar 35%nat); (17, ELit 0); (31, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 64); (37%nat, 2^64)]
      NoRegions [FA; hold; cb; bits; 0; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19c8))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R16X" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-R16X" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(first [rewrite zalu_srl_small by lia; reflexivity
                                 | match goal with |- ?G => idtac "G20-R16X" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    fr_done Hfr.
  Qed.
End R16.

(** 17's and 18's bodies, from +0x19a4 / +0x1a20 with t4 = next *)
Section R1718.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA hold bits cb x : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H13 : getr R 13 = zw cb.
  Hypothesis H6 : getr R 6 = zw bits.
  Hypothesis H29 : getr R 29 = zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hcb : 0 <= cb.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis W496 : forall y : word, FA + 496 <= bv_unsigned y < FA + 504 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.

  Local Ltac hc := assert (Hhc : 0 <= hold / 2 ^ cb < 2 ^ 64)
    by (split; [apply Z.div_pos; lia | apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia | lia]]).

  Lemma icl_r17_body : cb + 3 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B17) M s6a_rom) (mkst R' (zw icl_F) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb / 2 ^ 3) /\ getr R' 19 = zw (bits - cb - 3)
      /\ getr R' 13 = zw ((hold / 2 ^ cb) mod 8 + 3) /\ getr R' 7 = zw 0
      /\ (forall q, reg_in q [7; 11; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H13 H6 H29 HFA Hh Hcb Hx AmF W496 FpF.
    intros Hb. hc. unfold icl_B17, icl_F, icl_m496.
    symF_open s6a_segs (CFG [] [] [] [icl_F] []) 30%nat (@nil bool) (@nil (option expr))
      [(9, EVar 32%nat); (20, EVar 33%nat); (13, EVar 34%nat); (6, EVar 35%nat); (29, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 64); (36%nat, 2^64)]
      NoRegions [FA; hold; cb; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x19a4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R17B" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-R17B" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(first [rewrite !zalu_srl_small by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G20-R17B" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    split; [rg HR (13%bv : reg) ltac:(first [rewrite ?zalu_srl_small by lia; rewrite land7 by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; rewrite ?land7 by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G13-R17B" G end; fail])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  Lemma icl_r18_body : cb + 7 <= bits < 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_B18) M s6a_rom) (mkst R' (zw icl_F) (icl_m496 M FA x) s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ cb / 2 ^ 7) /\ getr R' 19 = zw (bits - cb - 7)
      /\ getr R' 13 = zw ((hold / 2 ^ cb) mod 128 + 11) /\ getr R' 7 = zw 0
      /\ (forall q, reg_in q [7; 11; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H13 H6 H29 HFA Hh Hcb Hx AmF W496 FpF.
    intros Hb. hc. unfold icl_B18, icl_F, icl_m496.
    symF_open s6a_segs (CFG [] [] [] [icl_F] []) 30%nat (@nil bool) (@nil (option expr))
      [(9, EVar 32%nat); (20, EVar 33%nat); (13, EVar 34%nat); (6, EVar 35%nat); (29, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 64); (35%nat, 64); (36%nat, 2^64)]
      NoRegions [FA; hold; cb; bits; x] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a20))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: symF_cut_pins.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R18B" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-R18B" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(first [rewrite !zalu_srl_small by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G20-R18B" G end; fail])|].
    split; [rg HR (19%bv : reg) ltac:(f_equal; rewrite ?szwrap32_small by lia; lia)|].
    split; [rg HR (13%bv : reg) ltac:(first [rewrite ?zalu_srl_small by lia; rewrite land127 by lia; reflexivity
                                 | rewrite ?zalu_srl_small by lia; rewrite ?land127 by lia; f_equal; lia
                                 | match goal with |- ?G => idtac "G13-R18B" G end; fail])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End R1718.

(** the fill's check *)
Lemma icl_fill_go : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (cp i nn : Z),
  getr R 13 = zw cp -> getr R 17 = zw i -> getr R 15 = zw nn -> 0 < cp <= 138 -> 0 <= i <= 316 -> 0 <= nn <= 316 ->
  i + cp <= nn ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw icl_FL) M s6a_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R cp i nn H13 H17 H15 Hc Hi Hn Hle. unfold icl_F, icl_FL.
  symF_open s6a_segs (CFG [] [] [] [icl_FL] []) 10%nat [true] (@nil (option expr))
    [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat)] [(32%nat, 139); (33%nat, 317); (34%nat, 317)]
    NoRegions [cp; i; nn] NoVals F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x1a40))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  8: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  7: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  6: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  5: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: symF_cut_pins.
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FGO" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.
Lemma icl_fill_bad : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (cp i nn : Z),
  getr R 13 = zw cp -> getr R 17 = zw i -> getr R 15 = zw nn -> 0 < cp <= 138 -> 0 <= i <= 316 -> 0 <= nn <= 316 ->
  nn < i + cp ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_F) M s6a_rom) (mkst R' (zw icl_BF) M s6a_rom)
    /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R cp i nn H13 H17 H15 Hc Hi Hn Hle. unfold icl_F, icl_BF.
  symF_open s6a_segs (CFG [] [] [] [icl_BF] []) 10%nat [false] (@nil (option expr))
    [(13, EVar 32%nat); (17, EVar 33%nat); (15, EVar 34%nat)] [(32%nat, 139); (33%nat, 317); (34%nat, 317)]
    NoRegions [cp; i; nn] NoVals F0 F0' RNG (mkst R (zw (addr! (AddrA.f_inflate + 0x1a40))) M s6a_rom) R' HR Hfr Hms.
  6: symF_cut_acc.
  5: symF_cut_sok.
  4: symF_cut_fb.
  3: symF_cut_vb.
  8: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  7: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  6: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  5: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: symF_cut_pins.
  4: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  3: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  2: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  1: symF_cut_sc.
  1: (symF_go; try symF_tag 7%nat).
  all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try side) end).
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FBAD" G end.
  exists R'. split; [symex_pc_lit; exact Hms | fr_done Hfr].
Qed.

(** one element of the fill: lens through frame 400 each element, t2 = len *)
Section FillT.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S j rem lv : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H17 : getr R 17 = zw j.
  Hypothesis H13 : getr R 13 = zw rem.
  Hypothesis H7 : getr R 7 = zw lv.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hj : 0 <= j < 320.
  Hypothesis Hrem : 0 < rem <= 138.
  Hypothesis Hlv : 0 <= lv < 65536.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C408 : cell s6a_segs M (FA + 400) 8 (S + 168).
  Hypothesis WL : forall y : word, S + 168 <= bv_unsigned y < S + 808 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma icl_fill_trip : forall (more : bool), more = negb (rem =? 1) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw icl_FL) M s6a_rom)
                 (mkst R' (zw (if more then icl_FL else icl_FE)) (wbytes M (zw (S + 168 + j * 2 ^ 1)) (Z_to_le_bytes 2 lv)) s6a_rom)
      /\ getr R' 17 = zw (j + 1) /\ getr R' 13 = zw (rem - 1)
      /\ (forall q, reg_in q [6; 11; 13; 17]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H17 H13 H7 HFA HS HSa Hj Hrem Hlv DS AmS AmF Zs C408 WL FpF FpS FpSs.
    ltac2:(KReplay.run1z (kr_t_InflA_Cl5a ()) [] "#/,Mp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g00UkS10g00VkS11Q10f0g02YhS12g02ZFS13p,3remg003]S14g005ES15O1O2S16O1S17O3S18p,3AmSg008?p,1SQ!sQ$4;S19Q!s%$g004`S1:Q!s7'!s%-:!s%$5O1O1S1;O1S1<O1!s$,S1=!s1,>O2g009Pg003@S1?Q1!t>'!sw1!s++!s}&@O1S1AO1S1B!ss,CO2S1Dg005jS1Ep,1jg006dS1F!sv'!sd&G!s6$!ul&HO2O2S1Ig00;3S1JQ!sE&!u:,KO2S1Lg0000S1Mg000LS1NQ1GO2S1Og00;[S1PQ1NQ1KO2Q1M!s1$F!so$!sb$QO2S1RpB1!sh$S!s/'TQ!s\&!so$Ug00<7S1Vg00<SS1W!sf%f1O3pB0000i202HapB0120S1XQ1UQ1V!si'!t1$Y!t$%pB1!sI$ZQ!uD,!w^+!wW$[O1S1\O1S1]O1S1^O2Q1O!sq'^!u:3^O2S1_O2!u-'`!s/%!tO'!tw%^!tw,!tq%!tn1!se+!tk%g00=7S1a!x[%!u3$b!sQ%p,1SO2S1cQ1Y!s8%g00=hS1d!sR-e!st-!ta$fQ!x#0!s%%!y;$g!x2%hO1S1iO2S1j!ua-i!ua3!sH$k!ua,l!s/'m!ud1i!ud3S1n!ug1k!ug1S1o!tq4!{}$S1pO1S1qO2S1r!ti-q!ti3!sH$s!ti,t!s/'u!ti1q!ti5v!ti1s!ti3wg00>E!}/5!|@,xO1S1yO1S1zO1S1{O2S1|Q1c!sy'{O2!ws+?6S1}!ss%!sN$~O2S20!wv021!v'-!}>%2!zA/!s<'!ux'H!um+23!s/'4!um1!sY%!ur425!ur1H!ur226p,2Hjg00?VS27!zB+jO2S28Q1Mp,1j!v449Q1AO1S29!#4''2:O1S2;O2S2<O2S2=Q27Q28Q2<Q!s|'Q1IO2S2>!uK$I!{y$O2S2?f0!sO%p,3Hlv!sU+p,2lvO2S2@!tT$2lv!tU7!s%8zO1S2!to$!#5t'!s$/S2CO1S2DO2S2EO2S2F!t{$@Q2EQ!t]%@Q2Ef;g00@1S2Gg00@KS2Hg00A1S2I!#4b&O2Q1OeS2JO1S2KQ23f?Q2JO1Q1tfB!s0&lfF!s0$S2LQ1`fI!s=&Sp-0g00ARS2MQ!s%$g00B0S2Ng00BPS2Og00C<S2Pg00ChS2Q!sI%DQS2R!s1%E:S2SQ2M!#6=$2Tg00EcS2U!sD%7AS2VQ!s%'g007`S2W!ut%XO1S2YO1S2ZO2S2[O3S2\Q!t1$Q!sf$Q2YO2S2]!s4'WO2S2^O3S2_O3g00FLS2`O2Q2NQ2OQ2P!sb'R!s+$T!s]'VQ2ZO1S2aO2S2bO3S2c!t41XO2S2dQ!t%%eO3Q2`O2g00G8S2fQ2OO1O3S2gO3S2hg00GXS2i!s=$g00H8S2j!ub%HVS2kQ2Mf!yf$lf1Q!s5%3O2S2mO4S2ng00I4S2oQ2M!sd$IRS2pg00J6S2q!s;'JaS2rg00K@S2sQ2sg00K`S2tg00L@S2uQ!sQ&Q2rQ!sG$Q!sB%dS2v!tX%NYS2w!wZ$9!~6+xg00N2S2yg00MOS2z!uq$!|8${O4g00O<S2|O7S2}g00O\S2~Q2sO1Q2p!t?7Q!tV9Q!tQ$Q!t+%1NO2S30g00QFS31Q2xO4Q!t2$32Q!t,Ag00P>S33!tIU30Q2yQ!uu&5O2S34!tD+5!saB4Q!v=$QmS36!u=-GO2S37g00RPS38Q1hO1O3!s{+9O7S3:!uFBQ!uAd!#A>%2!tF+;g00PbS3<!sh7f5O6S3=O7S3>!ti+!tRZ31g00RnS3?!s7$?!vI'!v;%CO2S3@O3S3Ag00SQS3B!vY$xQ!vb%37Q38!u2%3S3CO3O3S3D!u<+E!tMBDQ2y!sp1]!wD-O7O8!s$%g00TW!so,tO2S3Fg00U9f0f2Q2GQ!#H`$KS3!x=$HQ11!s9%WEf0f2O2Q3GO3dg00X1!z{%f!t6$S3Ii214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__p!sP%7p-0Q!#7,&Q1Mf1!}U%3J!#:#$f2O2S3KQ27!#<}$!s6%LQ1Mf2Q1kO!s5$M!sE,!{b$Nf6O2S3O!#;D,?Q1?f4!x#$Q1Ef5Q1HO2S3PO2S3QO2S3RQ1MQ3Q!#;`%!#>o-!s+2124!s+$5!s+$6!s+$7f0!#;n$FAQ1sO2S3S!s3$p,1jp,1Sf;f<p,2HSp,3HFAO8i287__arith!v]$8i298__sat420!s8$9i2:!s8&18!s8$:i2;!s8'5!s8$;i2<!s8'3!s8$<i2=!s8'!sn%=i2>2H!wO%>i2?2H!w?%?f1f0O2n200100001012!s/$00i2@1a!sc$@i2A2H!#@]$Ai2B1H!s1$B!sb=!s]'C!tT&09!s8$C!tZ'D!tl'1!s8$Di2E!s8'2!s8$E!u>'F!s>'4!s8$F!uh'G!s>'6!s8$Gi2H!s8'7!s8$H!vL'I!s>'!tR%I!s+$9O2!y,%g00XPS3Tg00Y\Q1IO1S3U!#C|$3U!#Fv&!#A&'[O1O1S3VO1S3WO2S3XO2O2g00ZnS3Y!}_$!#<E$!z0$3Tf0!sq$f0Q!sP%i2J1z!v[$Jf0!zM$dQ1I!#Jp$3Z!#B;K!s%+:!s%C\!#B[6!s$AS3!u\&\O2S3]g00[J!v7$O6!uN+Q3]!vB&]!uP$S3^O2Q10Q18g01CHS3_g02@CQ38!#Lr$3`g01CbS3aQ38Q2BO1S3bO1S3cO2S3dQ3dQ27g02HVS3eg001lS3fp,3RNGg02I^S3gp,2fxp,1Rg01EgS3h!vM4!ui%!#TV'!v>/!s2$!#GR+!ub,i!s95jO1S3kp,1Mg025MS3lO5S3mQ!tQ&f0Q3hQ10Q2Mf2Q3!#Hh-:!tC0!t&7ni2K4moren0112K00020000O1g02MkS3op,1M!t-$!zH$pg01M\Q2X!#HX&3qO3S3rQ3lO5O4!wV$1Q3cg01R\S3sf0g01S]S3tQ3`!#OM&yO1S3uO1S3vg01T@S3wO3S3xO2!t7$?!#J}'!#<R$1S3yO3!t%+Q3sf0Q!sw0!uZ%!#NU$3z!s,%{Q!s|%|!s|$g006GS3}!#[1$!#My,3~O1S40O3Q3aQ3`O1S41!#:+&2C8S42f0Q2NQ41!tA,3zO1S43!t/$!sB31gO1S44!sB0|!s/'xQ2fQ41O1S45O3!s$&2g01:LS46O3S4!uZ-2f1O2Q3sp,1Rf1O2S48O3S49!#8@$i2L1qpB112LO2O2S4:O2i2M2R'!~+$MO2i2N2Hm!sI$Nf4!uJ%Q3GQ17O3g02Zc!v&44;g02[ES4<Q11Q2M!sG23S4=Q16O2S4>Q16Q10Q4<Q4=!t%-2f1O1O3g00dES4?Q4=O1S4@!tS&1!sS2Q3GO1O3Q3Y!s9'0Q10p-0f0Q1Vg00eBS4Ai2O1b!z\$O!z\'i2P2e!#8M$PQ3w!sq'f0O6Q4Ag02[hS4BQ4@f0O!#7e$B!sS$Ni2Q1e!s1$Qf0O1Q4@!t^046O1O3f1!sS'R1n!s1$Rf0O1i2S1rn10212O12S00021012Q1!sG$2O!#90$O!s+$SQ4@g00fnS4Cg00gOS4Dg00hWS4EQ3f!~%%0i]!#3D$0jaQ2MQ2N!w:$2FA!s1'1j!s0'!wO$!sG'lv!s1%Q1DQ2fQ2MO1!yd+3S4Fg00k>S4G!wO$lES4Hg00mHS4IO4S4JO3S4Kg012VS4Lg010FS4MQ!#P$,!s%jaO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4!}b$!t2$bO1S4cO1S4dO1S4eO1S4fO1S4!}B$hO1S4i!#7B69!~$&jO1S4kO1S4l!#5o'4mQ4PQ!v62!sr%nO1S4oO1S4pO1S4qO1S4rO4S4s!~F$DQ!vt$5lg0174S4tQ4rg019DQ4MQ!sc%u!#54,2S4v!#dA$4wQ3\!t8$WO1g011NS4xQ1NO1O4S4y!t'%g00nLS4zQ46g00oTS4{Q!sL&Q!sT-|!tY'zQ3GQ4{g018<Q14!#;0$4}g029]!s6$AO1S4~Q4t!tm$oO1S50Q4xg00bAS51!#6U%!tw$5!s'$3!t6-54Q2fQ4D!~|$55O3S56O3S57g01<0!{P&Q1?!{<%4mO2S58Q4PQ1DQ1Dp,4C408g00cFS59!{8'M!#4+$Q1Df0O!#Hk$JQ1LQ1TQ1XQ!#f@'3WO2S5:!#^`+3W!#^['3X!#^['5;!s/'<!#^[/3W!#^V35=!#^V/!sk,!#^V%5>Q1bQ1fQ1jQ1mQ1nQ1oQ1rQ1uQ1vQ1wQ1a!#As'5?Q2>!#f,'Q3Z!#et15@Q1|Q21Q22Q24Q25Q!#_\%Q!#^e-!v#'Q1DO3S5A!#^U2!#];,!sC%!#]F$KQ23f@!#\R$5BQ1tfC!s3&CQ1lfG!s3&DQ5;fJ!s3&EQ1SQ2MQ!#Y[%Q!#YL%!#Y,%1O2S5FQ!#X{%!#P5AAg00b_S5GQ3A!#P&%Q3FQ3!#Fh$!#5~$!#7=$!xL%4!xb-?f0!#Q}$5HQ5HO3!#LH$f0p,1S!#6a%8i2T!#K[&!s8%T!#Go,G!s+$!#He$=!#J}$!#Jw70!#J;2!#Jl$!#Jg7!sR6!#J[+!s+$D!s+$!#JC%!tP-;!tb-!#Iw%!tz-!#Iw$TQ1}!xR$!#IR$E!~{$yO1S5Ig01=:S5JQ4PO1S5KO2S5LO2S5MO2g00e_S5NQ1DQ5Mg01=ZS5!#Pj-DO2S5P!{x$DQ5MO2S5Q!#K+$!s<+!tA+5IQ5IO2S5RO2S5SO2S5TO2S5Ug01>ES5VQ5PQ5Q!s+$Tg01>nS5W!s4$PQ2Gp-0Q5PO2O3g01?TS5X!#S?'Q2Mf0i2U1x!vx$U!s9%Q2Mg01@9Q1M!w1%O1i2V1y!sJ$V!sP%S5Y!{`%Q2G!{l%O2Q5MQ5Sg01@WS5ZQ!#TO'!#TX+F!t?$!t:&!s19!sJ$!s%$G!tV%A=S5[!td+A`S5\Q1F!tg&4O2i2W1m!sc$W!#>M$!vS$G!tf'GO2S5]Q5LQ5RQ!td9E!tdFE!td/Q!t_'Q5\Q1E!tZ,!tU0!w|$!sW'!x,$^Q5KQ!yN$BDS5_g01BiS5`!tY,5JQ5J!tQ:5`!sr'Jf0O1!t;&US5aQ4P!t;$^O<OBOBO<O6!#78/5:Q5<Q5=Q!#5yC5?Q!#5Q6!#7z%5R!#vt-!s4%M!s1$S!#7w+b!s/%!#7t/5R!#vi?!se,!#7q$!#6h45U!#6Z>U!#6Z-5bf>!#63%cQ23Q5CQ1tQ2LQ1lQ5EQ5;fM!sE&d!#6R9!#6H-!#c$9:!#a_d!#6|+S5e!#7YB!#`h0bO3S5f!#`f,!#7fD!#^%'0O2S5g!#Vc$1kO2S5h!#X&&!#^1$f1!#80%iO2S5jQ1MQ5i!#49%4}O2S5k!#^&/!#8N'p,2HS!#IG%8i2X!#8S&!#\R$X!#6K$!#6c,!#6u$!#7;$!#8Y>1!#8YM1!#8Y~2Ti2Y!uL'!u^%Y!s+$XO4O3O6O8Q3_Q2iQ!#W\$1y!#F'%5lQ5l!#S#$g01DES5mQ5lO1S5ng01DgS5o!#Bj&3hQ1?g01:lS5pQ4JQ4!wL$q!#B{%rO1S5sQ4PO4g01FkQ5l!x?%tO3!#=9$g01GMS5uf0O1Q!si&rO2O3O2i2Z2bs!vU$ZO2eQ!#LZ'!sK$sO4eS5vQ4CQ4DQ4KQ4yQ56g01J?S5w!sP&!#{i$>Q1Ip,2Zs!#3kp!#B>5c!~T>!sC%!#B0+Q5BQ1t!~M$lQ5DQ5;Q5E!#w]$!~CZ!~8935Q!#m^93O6S5xO7S5y!#oI+!~fF!#q''5z!~%C!s+$7S5{!uL'7Q5g!#D,$|!#iq%!s3$}!#hG37S5~!#h>%1S!~X%6!}m-3S6!#CE%!{P%!{b-!#C9~!#C9yS62!zZ~!zZ%!$'m$>O2S63!ze>!sC%!zeE!z_3g00]bS64!yR&!#IPG!#uZ$!#sr$!tg$5!#IVA!tl$!s1$!xe~!xe~!xe46!xY1!#QL-!xejP!$=F'!w$$7!#iF$68!xq?8!xqA1S!#@#$!#4Xr5xQ39O7S69!#4=I!#zM&65O3S6:Q31!#yE/3VO1O3S6;!#?`&!#4[G!#4X'f1Q5hO2S6!vd&f1!vb$!#Tw24!#ur,!$;c'!#4W/!y@%!zp~!zp~!zp4>!#4W~!$72'!zp%IO2S6?!$73%67O2O2S6@!zx?@!#<RK!s%%Q!#Mq/!$32?4NO2S6AO3S6BQ2^!$2i%!s[%g00fBS6CQ2^!sf-^Q6A!sM&O2Q!$35+6DO3!#X_+j!sR$lf!s1+kQ2Mf4O2S6Ef3Q!#6P%O4O4S6!|hD2}!$-'C!$0mD2\GS6G!sB4g00a]!s<62\kS6HO5S6Ig00d^S6J!s~56H!~&86H!$2t&!$/0$@O2S6KQ5G!#8e&!#md'6L!}|'6O6S6M!$0c|6K!#@n&6N!#Aq:!tR$OO7S6P!tWZ!#Bu<7O6S6QO7S6R!t&[;!t&;8O6S6SO7S6T!#Ox`4Q31Q!$1b+6U!$1bF6:!#Oj'S6V!$1U&O8!#7?G5!s+$6i2[4__x!s:%[!#7Y$i2\4__p!#V_$\i2]4__p!sb%]!~I93JQ3K!#qc/13f5!#xt-O3S6W!#Q=+6O2S6Xf7O2S6Y!s=,!}]$Zf9O2S6[!s=,!sM$\f;O2S6]!#5$$f6!$0m%6!$0m'7Q!$R8%6^O2S6_Q1MQ6^!sJ&>O2S6`!$0tA!s+/!$1$6[!#::$!s+$\!s+$]f0Q3SQ60Q1P!#w7,!#o$'uO1O1S6a!s,%bO2S6!#x$%!$1a3fNp,4H!s@%!$1j'!#;2b!#SC~!#SCQO:Q3_Q!#Rk,Q5nQ!#RY1!#Qi&wO2S6dQ3\O2S6eO1S6f!#q1&O4Q!#RM+Q!#RH0!#o`%2S6gO3!#^_%ZO2S6h!#RM2yO4S6ie!#RM,|Q55!#aj&NO2!t-&6gQ6gO3!se3|O4eS6j!se,!#py+Q!#p9%?!x}&!#q[&2S6kQ2MQ4?!#jk&}f0Q5kO2Q1NO3S6lO!#zx$J!sh&!sU1f0!sM&m!sM+!#>w~2<!tw,6k!tI&nO1S6o!#>n>o!#TB~2tQ!#<55Q6IQ!#;hV34Q5GQ!#;M,S6pO6!#8pB!#U1,!tC7!#86C!$CX0!y2+O3S6qQ5GQ30!#8Q'rO6!#7qI!#H2&!#6~10!$0t/6s!$0t%!$BN%2S6tf2O2S6u!#r<+2!ta,!xb&vQ4A!#5v?7f0Q!#5&&!#4q'O4S6w!tv$!#Hu~!#Hu~!#Hu/Q1}Q6k!}c$S6xQ5N!s4%!}8f!#jw$4}O2S6y!#jz+4}!#jz+!$`&+6z!s/'{!#j}/4}!#{s36|!#k$0!$`&26}!#JTEQ1NQ6k!tX%!uu&O2S6~!~`?~!~`3cQ6z!#kK4Q!#kD^!#D0;!#BBE!}/%6b!$OD+70O7S71!#l@e6q!#Yf&!sS@6qQ2yQ!#l/T5gQ1Pf0!u3$S72O2S73Q!#l$0!#9c+74!w~%74Q!#kw8!#?j$!}d%2S7!$IR$!}d%!#kr\!}j~!}jS!s+$!#kf&3S76O6g02THQ4~!{;$S77g02UmQ6k!#T1~!#T1'!wb$9!s%N2C!$CT0!s$3S78O1S79!}Y/14Q!s<%:!}a$7;!}a>!sC%!#bxF!}[W!|_b!}]%79O2!|gT!sa&:!~@+!|oI!|Z+79Q!|K-!vh%!|K/Q!|:0!#Hc~!#Hc~!#Hc&2S7<O6!#Cs+!#Gp$53O2Q6gO3S7=O1!#F|154O4eg01OfS7>!#F~$O2S7?O6!s$%g01PGS7@!sY-!$:M%sQ57O3O4S7AeQ7Ag01QNS7B!#Gj%!sK%54!sT'!$;+'y!sf,!$:-'O3O3S7CO3S7Df0O4Q!t>07DO4S7EeQ7Eg00\fS7FQ!$HI&p,1R!$K#0xO1S7GO1S7HQ3wO3O2S7IQ3hp,2FAO1!$Kd0!se2BO1S7J!s]+KQ3hQ3\O1O3S7L!s^5xO2S7M!t&$1j!sL%N!sL5|O2S7O!sL$3rem!sN%P!tT>;O1S7Q!tT+R!u3%lv!s`%SQ1VO2S7!x\$UO2S7VO2p,2H9Q7FQ7LQ7Vp,3H25!s5$NQ7Up,3H17!s5$PQ7T!s5$3!s5$SQ1Vp,2H7Q3wO4!s$'!ti,!vW$Q5q!vU1!v6%!#Nd'3\O1S7W!#Un$!sL-M!sL-u!sD4O!sD,50!sD4R!sb-MQ4pO1S7X!sL&1VO2!s$'S7YeQ7Yeg01T\Q4J!vh$2Ng01UdS7Z!#|2$VDS7[O2S7\g01WLS7]Q2MQ7[Q7HQ4iO!za$7\Q!s=,JQ7W!s=53vQ4u!s=6{Q50!sk6QQ7XO4Q2fQ7\!$Ik/7^O3S7_eS7`Q7_Q7F!#>5'!za%2S7aQ3SO2S7bQ27!#9s&!sJ+3!#={%cQ1!$O]-:Q!#W?%7dO2S7eO2S7f!s`$!#8u$!$9A4!$H4&4j!s^%gO1S7hO2S7iO2S7jO2S7k!z+&lO2S7!tE$nO2S7o!yU$aQ3S!#<]~Q2<Q7a!#;<>a!#;<I5{Q5~f0Q!$e''3HFAO3S7!$hX$!#LF~!#LF~!#LF1!wP;!$Fu-!w\4!wPL3S!wP>!sC%!wP2lfD!$|?&!$'K~5x!#JJC!$or2pO!$t8,7qO7S7r!#@q'7q!#ucT!$6A$s!#4B$s!$nD$!%-#1!#ub3!~K$!zN2!$oq$!zN5H!x|-!zN~!zNoO4S7uQ7FQ2=Q7n!s/$!#|d$!#Hn~<Q2!#}T>28!#uZNQ!#j4+!$N$2jQ2M!#t,&!#tL+mf2!#tB/7v!{9C5z!#];B!#r+[6NQ3=O7S7w!#p8\6OO7S7x!sg+5z!#nST!|;&B012\S7y!vy3!$4W$0O2S7z!#^323!#n317{Q27Q6Zf5O2S7|!s3&7O2S7}!so&4O2S7~!#lyQ!#ls%S80f0Q6!#^A+!$$8$1jf<fQ!#l>-O!{I%!#9,~!#9,~!#9,I!}Fj<!}F?<!}Fi!|wE!#8pE2{!#8`&81!}Le!},E!|f-81!|fa!|c4Mf0!%%<$82Q7{Q7|Q7}Q1Mf4!s<&3!|0Y!|,:;!|,~!|,~!|,GO4Q7FQ7fQ7m!s/$cQ7e!#Fr~Q2<Q7!$Fi>7c!#FrQ!wt,!#aV$!$NA$!#4j~!#4j~!#4j~!#4j37e!wO?ef!$K:~!$K:;5xQ70O7!#3d+!#50E!#_+$d!#_++!#F_S72!%,d$1!sm$!#FU>!#QV$!z2~!z2~!z2FO4S8!~r$2FQ7l!s/$!xr$!#<5~2<Q2!$=1>2!$=1IQ7yQ!#@r82lvf7!#@s~!#@s~!#@s~!#@sIE!wd?E!#@s~!#@sR!%KF$D!#v1+85!#@{~!#@{65!#@{vDO2S86!#@{2DO2!#@xl2lvf6!#@y~!#@y~!#@yKkQ1VQ7FQ5PQ7j!|G~!|G$5P!|G>!sC%!#<P}!$1w,5e!#;ZO5|Q5j!#;L4Q!$^w~!$^w~!$^w6!$-N%7hO2S87!$-N+7h!$-N'7i!$-N'88!s/'9!$-N/7h!$-N38:!$-N/!sk,!vc$0S8;!#C_~Q2<Q7j!#C_>j!#H0JdQ88!$:]\!$Z$J!$rO18Q7g!#cE,!zuP6<Q!$qy$!w:2!z}+!$E9-!$+h-!{'~!{'~!$+h24Q3wO4S8<!#uA-!#ph&g01WlS8=Q4JQ4!{Z$>!{N%8>!#fX%!sT/Q!sO&nO2S8?!sO&?Q2;!sO;oO2S8@!sO&@!#H[$!sO8pO2S8A!sO&A!#=A$!sO8qO2S8B!sO&B!xA$O2!#uu08CeQ8Ceg01Y0!#}Q%7ZQ5`Q2MO2S8DQ7]!s4%Q4hQ1s!#tu$!s=0nQ2;O4S8E!s@4oQ7dO4S8F!s@4pQ2DO4S8G!s@4qQ7i!#uk$8DO1S8H!#un,8IO2S8JeQ8JQ3wQ1VeQ1Veg01Z9Q4JQ8HO2S8KeS8LQ8KQ7Fg01[BS8M!#~h-]g01\JS8NQ10g014fS8OQ4iQ4m!%>S0:Q4k!$0K,8PO3S8QQ46O4S8RO4S8SQ27Q!t'2Q!s~$Q8OQ!%=V$!#vu$!%Qi%8TO3S8U!sj&VO4S8W!sjAvQ!%m_$3S8X!s]&YO4S8Z!s]>XQ3GO4S8[O4S8\!#wC$8]O2S8^O2S8_Q7F!$=|&8O2S8`!s4$!%='%8PO2!$@F$8a!#6`~Q2<Q8`!#6`=!sC%!#=o~!#=o+!$=AE!$HW14mO2O3S8b!#6`V!$vy&!$<q$!sq$!#6g6!#yo~!#yo~!#yoP!yaL6yQ6{Q6|Q!$EaB8!#~M>8!#~M3!$EF>!ys\!#xy,!$OFN8PO2O3Q31!$Ct,!ypO7s!~&%f1!~#,!yp7!#y9-!$CC~!$CC~!$CC<4!#;M+5rO!&&T$?Q5q!v2,O2eg01]PS8cQ4JQ8QO2e!%Vj$g01^US8d!#6K&RO3g01_2S8e!#6k+g01`6S8f!sK-S8gO4Q!su&gO2n!um'20101eQ8SeS8hQ7FQ8WQ8^!#7&+3]O2S8i!ts&3ZQ8T!#7$'!#Mq~!|9%i!|9?i!#W:V!#{LHl!#{L18k!#cpY!$DCE3\O2S8l!#7l/8lO3S8m!#X-'n!$kw:4O6S8o!#dy-!#XNf!#9fD!tj-p!#XWQ!#XQ7!{w$3\!%Mh$!v0%qO2S8rf2O2!#|B22!#|B18s!sg$MQ1Nf3O2S8tf5O2S8u!#:f+3!s{$!#Y@9!#Y:0!#Y4,cQ3^!$9V%3ZfTfS!#g3&!%p2$!$GX~!$GX~!$GX/!}zq!#;M-!~-6!#Qj>8!#Qj/6zQ!%F-9!#;A'!~4=!}e\8o!{cA8mQ2yQ!%+`'S8v!}1~!}15!#<|1T!#<|3S8w!}Dhf!#NP$q!%2+$8xO2Q8sQ!|_&?f3!#8T+!|_S!~E%!#9L$y!|j,WfV!|j7!%GL~!%GL~!%GL/!s+$!#>;56e!#>;'6d!vp,O2S8ze!#=B&UO2S8{!#><%Q!#>7+VO3Q!#>2-Q!#>,+VO3S8|!#>,+|!#>,2S8}eQ8WeQ7FQ8ZQ8]!$rB&I!#72%7z!tf&1I!%V/$8~!#>1$90O2S9!$qg%S92Q7FQ2>Q90!#n\~Q2<Q2>!#n\>>!#>HN!#n_0MQ2g!#3>'!%/gD!%/EC!~MF!%+BD!%'`D!%&~-EO8!#nLY[!~a0B!%%F<5}!#<r24!#<r0Q!&2F$8tf8!#[0$6Xf:!{E&!&2W&5!%SO$93Q1Ef6!&2Z$94O!%$QF!#oL6!%$K>!%#{8<!#=W'p!%#y,!~-%!#Q}~!#Q}~!#Q}/S95!#=e~!#=e290!}K>!sC%!#=eM!z/-!%;o1!&GZ1!%%n%2S96!&G_$97!%;t'!%;K&!%;F=m!%;<0!%;9d!#yRf!&CL-!#>AEDQ37O3S98!#><099O8S9:!#z8Y!wI/3J!#y}%!~3$Q1Mf3!&>#%!#Op&Q!#8h$9;!#8h%<!}uR!$|V-!}X-V!#z9/!}L%!#>J~!#>J~!#>JAS9=O4!#<T&NO2S9>g01La!&4'$9?!&8?'!#6@$!$aB%vO2S9@!sW&A!wV+9@!wV$!#?$&9B!#?$'XO2S9C!#?$4Y!#?$<YO3S9D!#?$'9D!#?$39EeQ8Z!#?$$\Q1V!#?$291!u2$U!#9,$g01`SS9F!%52+f0O1g01doQ3}Q1G!uE$O1S9GO4Q3GO3!#8d$!#?L$H!$aW%2>Q!#?f$I!t&/Q!s}-pQ!#p0$GO3S9JO2S9K!#5f~!#5f3I!#5f>I!#LM\!#5l7!%J]1OO2S9LO3S9MQ!&VH'!s[36BQ2_!sB&S9N!#6-+!#60,!%I|~!%I|'!#A]g!&RY[3;Q6QO7S9O!#A|+!sP:EQ99O7S9PO8!#BEi!%D\:6WQ!%D%$6Z!$1p$!#6n%27Q6\f:!%nT-6^!#JX+^!#7-%Q!%%N2!#B0a!#B&%!#B#9=!#7O0!#B%5!#7U~!#7U~!#7U;Q7FQ1UQ9!%?O~8Q2<Q1!%x'>1U!$'`I!#Xb2!%diR31Q37!#??%!{V;!t\$!s1$!#Ge~!#Ge~!#Ge1Rg01aSS9S!#9I&1IQ2XQ95Q9=Q5Og01bbS9T!#EZ&Q2X!}?&!#Lz$!}A&UQ5X!#~m%9TQ5JQ1Pg01c<!s]+!sU'!%H,%!&oR'2XQ1GQ5]O!$gI~!#:I$!yz?9!yz~!yz,6L!yzI9!yz~!yz~!yz<VO4S9WQ3c!#7v&Ig01c^S9XQ3bf0O2S9Y!$/8$9Y!#DL%5JQ2XO1S9ZO2S9[!#Ch$\p,2WLf1g01dH!sr+Q!sm%1O2S9]O2S9^!sp$]Q9[O2S9_!#9=$!s<+8~!ss%`Q5VQ9^Q9_!sB,!tJ%!&1k-GO1S9aO2S9bO2Q5W!sX$^!&5i%9^O2Q11!s1%Q9^O3eO3Q!&5s2!sq'MQ5Y!te$]!{l&9]O2Q9[Q9b!&3\9?!&3\E?!sV'!&3\4!y&&!&3\31I!u\$!}@%IO!%RG&!s=$O3eQ9ZQ9aQ5_Q!&3^Ka!}~-!&3D$f0O4S9cQ9`!#^f~Q!%E~+D!xu&AO2S9d!yd&d!'0%9!&I~+O1S9eO2S9f!y+%g!#_[>!t81FO2S9!$AL%9hQ!sh'i!#`$_!#Fs39M!#FG&AQ2^!#F5$!#Fe+6C!#GB&b!%j`%!%jJ,!#GM%QO2S9j!%jU5!#V2>6Ef3!%jW%5O2S9k!#V7G!#xI?!%h^$;O2S9l!$k@09m!#FTB!#=QE9l!su+n!#GKY!#W-FAQ!&q%$9lQ!&pn%9oQ!&vm-!u|BxQ2y!sr&9oQ37!&pl,S9p!#Jbd!$xf<6Q!#qpD!%Mo<6S!sd]!%j[;9O6!s|-!w\XA!wCZ!#sZ'9eO2!wK0q!#Lf-!#LhTi2^4__x!s:%^!s+$!#h=E2MQ83!#LZ$f5!#Lg+?!%Z1$!#gl$rQ94O2S9sf3O2!#]7%?Q9s!',n%!#~t46!#i$1!#Mn$!&nH%3Nf;!t7&MQ1Nf8O2f=!tH-f7!tE&!#iW$1Mf8!s<%!vO$!#N5L!#N;B^!#NA-!s+$!#iK01j!#NN,!#6y%OO2S9u!%jU'M!#NY7?!wn$!$$@~!$$@~!$$@/i2_3Hx!t%%_O2i2`2H!&N-$`!#<q$O8O4O4Q9>Q!#_'&9BQ!#[y9hQ9AO1S9vQ!#\j/S9we!#^\1XO4S9x!#_-4[!#_-<[O3S9y!#_-+y!#_-4zeQ8\e!%Dk,g01eO!%JI07Z!sw%O2S9{Q8RQ2NQ9{Q8V!s/'Y!s/'[Q2fQ9{!%Ac+S9|O4S9}eQ9}Q4CQ7Z!s%$[Q2MO2S9~Q5`O2S:0Q:0Q7ZQ!s7$!&ha$!sM'p-0f1g01fXS:1!&rq$Q7]Q3cQ5`!%nc-f1O2f0O2O1f!&PU%a1si2b1k!y-$12V!#H%$12a12b!s:&@!s:'V12R!x'$@S:2Q7]!tX%Q7]!tS%!$L/$O4Q4PO4S:3Q2N!u$$!sN5wQ3\O4!%p'+S:4!sS=vQ1NO4Q2XO4S:5Q2fQ:0O1S:6O3S:7O3S:8g01g]S:9!up%!'#C%4Q19Q2:O1O1S::Q!&`s$5Kp,3FpF!#ES&KO!&;{~!&;{$!#Q0+5IO2S:!%X->:;!#O<~!#O<0!%l=%!tb$<!#OGB:;!#OG~!#OG~!#OG6!#IX~!#IX'!zF%58!#a='58!w4$!$RF'::!#:5$S:=!y%?=!y%K!$JC?!#@9W4Q31Q!$Po'!#EDF8bQ:<!$4_$!#@D1!ud$!#@D+!#@3@!uC$7!%ga$1?f0!&Or$:>!vj+:>!vj'f0!vg+!#=L$f0!%XR%!sw$!#<<~!#<<~!#<</O:Q!#7~4!&Rs%O2S:?eQ!s&&S:@Q4CQ:0Q:2Q:4Q:7Q!#5n&Q1?Q1e!$BW$:!#5w$=O1S:BQ3]!#^4'5J!#7='1S:Cp,4FpSs!#6,%:CO2S:D!#60~!#601!#D<'S:!$zY>:E!#65~!#650!%|l'!#6&<E!#^K~!#^K~!#^K7:Fg01hhS:Gp!'Z9':H!&+B,Q!%|e$:IO1S:J!s<%!sQ%?Q1E!sF$eO2Q!'V+&!sf$KO2O!'U:&:Lg01iIS:M!sG-NQ1R!#IP&NQ:!'_X%:K!sE$!$r+':Og01j0S:P!sa-QQ1!td'2S:R!#JO&Q!sl&P!sl$N!sl/Sg01jWS:T!sl-UQ:I!uX'e!uX$!sT'Vg01k=S:W!sT-X!sT,:Kp,1S!sU,YQ1e!s>%!s+$G!&w7':ZQ!vM'!s:$!vL'3Z!vL$!sN,[!vK/\Q:M!sA,]!vE1[!vE&[!vE2^Q:P!s[,_Q!v40[!v4&[!v42`Q:T!s[,a!uX,3Z!v-0bQ:W!sN,c!v$-[Q1I!sN,dQ3Z!s=&!v#$p!'\'':e!ye-{!ye&fO1!yb5{Q!'aX&!s^$gO2Q1~!v=/hQ!y]'!sG$i!#P:$!s4&jQ27Q2!%7i$~!s:$!ud,kQ!y['!sQ$l!sK$!tZ$!#Q%'{!t:$!w2$~!vJ2mQ!yS'!sd$nQ:f!u{'g!vK0oQ!yN'!sO$p!sO,1~!yN1qQ:g!s>%!'02$!#a|8?fA!#7y%rQ1?f:!s3&s!#;p+sQ:CO2!s1$rQ:B!#?Z&t!#anD?fF!su&uQ1?f?!s3&v!t&,v!t&,u!t&-w!#75&f?Q2GQ2HQ!'\=%!w8$Q:jeO1S:x!zw+f:O2S:yQ1Mf:!sK&S:zfG!sc1!{8$Q1ReS:{O1S:|!sf,!$se$fB!sK&S:}fOQ!sL%~!sL,J!sL%J!sL';!$FQ087Q89Q8:Q8;!#:u0!#:c,!#:{-!#:c-!#dD5!#dP3!#d%&g01KTS;1!'YC$a<Q!&5l-S;2!#d5&SO2S;3O3S;4!#e$,!#dk&!sf$Q;2Q96O3S;5O!sP$6!#e$/!$,U$SQ!#I^&;7!$<;$;8!$,w9VO2O3!$<x/4TO2S;9!s:&;!sC'!tL,j!sW,d!sv&;7!tc$O3S;:!$v8+!#fL'!#g-0!uS+9j!tG1PO2S;;Q!uP%!uM6T!uB&<!uB:U!uB-!u7,;!u736AO3Q!tv%S;=!ty2!#hG<!s+/kQ2Mf7O2S;>!$?^-f2!sG09O2f5!$?|-f1!sm68O2S;?f4!sm-9!sA&6O2S;@!#iMjyO2S;A!#iM0;B!#iMe;!&x2';C!suD!#g[9!&?MU!&UC%{O2S;D!&?=/!&@p-!v7FxO2S;E!sh$!#L0$B!y@$D!sF'A!yn$6K!%-Y,S;F!#l/w!vn$!tE%7GO2S;G!#NIG;G!%lx3!'Jk&O3S;H!#ga+;I!wh~!wh3;H!w]2S;J!w`I!'aQ-;EQ3@O3!w]'A!#o;%!wv4HQ2xO3Q;G!wn0K!wnZ9n!tpA!#s#$!vy0L!vyZ!v3K!zb6HQ34O3Q9l!uj0!$<tD!|}W!zT$3zO2S;N!&Jt&S;O!}$4!tA:!&LCf!t<+!t>E!}5Z2yQ;N!#OV'!#rq8;!#rq/!#66V!&c4$!|#+!#se_8m!#Yr+2x!$sk$;P!#Z`M;PQ6L!#Z`-8m!#Z`&B!#Z`/O8S;Q!#t$0!$Ap]^i2c4__x!s:%ci2d4__x!#t6$di2e4__x8!s4$ei2f4__x9!s4$f!s+$7!#B_A1Mf6Q2;!#F7%Nf7O2Q:f!&OM'S;R!#HS$f5!#K/'f;O2f6!#Jy+Q27Q!#Ey'!#Dn%SQ:I!sk-T!#I@&?Q9tQ1Ef;!&`+%!#OB'!#=Z$Uf<!s~-;SQ!s`'f9!sP,7O2S;V!sP0!sJ%;!#Xd'3!tJ+Q!#vF1<!#vF4!#v2$=O2!#GS$!sq$=Q1NO!&Gv'?f;!#IX$;WQ1?f<!s3&!$;E&?Q;X!$:f,1?Q;W!#Ij'!tU%!s+b!#vqBc!s+$d!s+$e!s+$f!#w1$f0Q6cfKfQp,1jfX!#v}$fJp,1SfRfYfEfFfPf>fWf=f^feff!#v{'3HSaO!#Xh$!#ZL$!#Y-jAi2g2H!&Al$gi2h3H!'k=%hi2i3H2!$j~$ii2j3H2!$3]$j!#b3Bi2k3H1!{^%ki2l3H1!{y%l!s`Em2r!}C%mi2n2q!s2%ni2o3H!'lN%oi2p3H!'oW%pi2q3H!'m$%q!u/'r3H!'me%ri2s2r!t+%si2t2q!s2%ti2u3H!'ox%ui2v2H!vv%vi2w2H!t8%w!v4'x2H!t0%x!s+$S!s+$Li2y2H!%dy$y!s+$>!s+$!#{d$A!s+$B!#d@7!&d_-O2S;YeQ!s&'!#dB+5Q:6!$Wp/!#v06f0O1Q2X!$9?'JS;Z!#dw'!#Tm$>!$Df&Zp,3FpS!$;%&ZO2S;[Q9V!#m{~!#m{%6?Q1PQ8~!&zw&;\!#U'=!sC%!$7N[!#Nt'!&z=09L!#ME+!&z3/!$Va~!$Vap!$q@P!$3t9!&tkA!$fD$!&tk-;]!#;zc!$0tE!$Vu-6[Q!&sP$6_Q1PQ9QQ!&r{~Q!&rS<T!&rS~!&rS~!&rSK!$-U&!#3b49v!#3^%S;^eQ!s&'7>!#4M$O2S;_!&P`'kcS;`!sg&!$,<$:0Q:3Q:8O3S;aO3S;beQ;bQ2GQ2i!$%N$;cQ;aO2S;dQ11Q;cg01liS;eQ3fg01n0S;fQ8HQ2f!$+k%7[O2O1S;g!s9$[O1!~H$Mg02]KS;hQ2!'kT&Q2fg020LS;iO1O5S;jQ4\Q3GQ2NQ10Q46!s/&3GQ2fQ10!#Y,$S;kQ2NQ5m!t&$g021QS;lQ4r!t7%!s>&Q;l!&tw'1Q2f!s>'!sj'mg022VQ3jQ7^Q8Ig023bQ2MQ4FO2Q9|O5S;nO7S;oQ!v4%pdQ;pg024BS;qp,2fxQ3fQ!u$%;kQ;m!sn%Q9|p,1RQ4FQ4GQ4HQ4IQ3jQ!'z7$Q3lg026`S;rQ4xQ3jO1S;sQ2NQ7[Q4M!$Ur%!s4+!#v3&!s9-X!s40Y!s40Z!s40a!s4,!'io%!s4%7X!sK,4P!sK,i!s=-R!s=,v!s=-T!s=+52!s=-V!tF/4!u904!t~-tQ4u!tZ$!#Cu%1O!sk/!u304[!s40\!u3,W!s=-^!sK0_!s40`!s40a!s40b!s40c!s40d!s40e!s40f!s40gO1!{E'!#bn+!s$YS;tQ2Ng02;mS;ug02=3!%X1%2X!&R%';u!#Y`$vQ2VQ4qO1S;wQ!%[k2!+&;4!s%j78O1!s$CS;x!s?;yO1O!%^_&!%^N'!%^='!%^+714Q!sv$!%_>32W!u[6;y!t?1z!s^6!$#u%!sB8X!s=9Y!s=9Z!s=9a!s=84N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9!v`94!v`94!v`94[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9!x::b!s=9c!s=9d!s=9e!s=9f!s=9g!s=%!%fo-!s$cS;{!t5$NQ8Q!s/'U!s/'X!s/-fQ8N!#3}$|!s`'}!#=~%8NQ8!$|k$;~Q;|Q2NQ7ZQ:0Q7[O2S<0Q7]!s4%Q:4!'{R+Q2NQ!sB03Q4rO4Q2fQ<!#=u&<1O9S<2Q7D!#@6%2GQ7Zg02>9S<3Q2i!&i1$2S<4Q7]Q!s9,Q!s[$O4S<5!#W5$<4g02?BS<6!#=B+3G!#=E%;nQ!&i|&8Q<5O3dQ3HQ2GQ3cQ3kO2S<7f6f5f4f3f2Q59Q;cQ;a!s+$!#Aw+f0O3i2z1lpB012zS<8f1Q;of0O6ONQ3_Q!+;',@oS<9Q4Jg02B4S<:Q<2O1S<;f0!#X~$!+5i&Q42f0g02D?S<<g02EGQ7^g02FOO2S<=Q<!%p7$46O3S<>Q!+4Z&pB112S!t9%GRS<?!$J',<2O4S<@Q3!$K6$!u3$!+:y25p!tj%J_S<A!tj$!xL$<Bg02KaS<C!&fc$Mg02LhS<D!sI%3S<E!+:5%!#ZT$S<Fi2{1!$Hd${S<GO2!u~&<G!v//!tZ>kQ!+;1+4:!#S5%MS<HO2S<If0!ss$FQ27Q!vn$Q<;f1!va+<>Q!+8''3f1O2Q48O3S<J!vD2Q!v,=1Q<BQ!uM0Q!tE$!t<+3!t<86!t<-K!t<M4!t<5!t&57!t&-L!t&M5!t&2!u>%!t&29!t&-M!t&M8!t&3!sT@9!sT0!vn&!sT<<!sT1!sL:=!yA$!+Ar'9>O1Q3qO3S<N!s`&S<O!$j~'!sk=!&oV&;sO2O1Q!{P+Q;vO3S<P!tUB>Q3kQ!tA+!v_%ef0O1Q<OQ!+J=$9>Q2M!sf;?!u=0!s_$!u<%Q!sy+!+JX&I!#Oi$!tW?!|I+g02NmS<RQ3a!sz%af1O!%5u$!s3$2O1f1f0!'CI'9Xf3f2O2!s/%!';S$<!+s8%!sI,!+Af$!s/$0O2!sc%3af3O1!sA$!$30&<TQ<S!sB&4O1!t$$!sB&g02OKf2!tJ%f0!$>r/!s-%0i2|2b!~U%|i2}2b!#c`$}!s+$RS<UQ!uM4<T!zr$|!s+$}!s+$RS<Vf0Q3bQ3t!s+$j!+F'$<WQ3k!#_A%3j!#i/&!$^S$Q<W!uU$!sV$kO2O3dO!#b,$BS<X!|B'!su,g02OoS<Y!s7%O2dO3Q3kO3S<ZQ59!#9A$!s+$!wx/!+LB+f0!#O}%O5S<[!x7+Af0!x6,!uk$Of1Q<Wf0!xk3!sq,Q<W!sr-\!sr+@Q<W!y'/1MBS<]Q3dQ<HfAQ7F!yd;A!#7/02!+G[,AQ!+Je$yO3S<^!sA3|O2Q40O3S<_Q41Q!+H<-C!#3q'!#3n,LS<`O2S<aO2Q<XQ<ZQ3YQ3c!u-$!vX1!vA-C!vA,S<b!vD-3kf0O!#g:$BQ7FQ<^Q<ag02PRS<c!ts,tQ3`Q3vQ3wQ<Y!s2%!x+$S<dQ41eS<eO2S<f!#;_-Q0S<gQ;tQ<!$f:$1S<hQ3yf=Q<eO1!#>x&yO2S<iO6!uk&<f!vE$!x{'yQ3c!s@%f0!s?$!u-%S<jQ<iQ3sfB!vy$f0O6i2~1!#hh$~!u>$_Q<`Q!u95{!u9-{!u9&k!u9%lO2S<m!#56+!u4&l!u4'nQ3hQ77O1S<of=Q<l!u<+<oO2S<p!u<,mQ<o!u<+<o!u</40!u<,qg02UP!|g$cQ3h!t-%Q3~!||'c!#3U%3hO2!'Mu/!#sB$0Q3~!ss&!%5D~!%5D$1!tL&3~O3S<r!#i\=!sC%!$X=c!#}F@qQ5Gg00T4!vG$4Q6L!#{^'!$W>D!#xr&f0!'JW,3}!'KA/3!#eF$!'?Z&!$W2c!$^z~!$^zR77Q7<O6O8S<s!|T&|!|T%!sG$~f9!$jE&i303HmspB213!tZ%B!s2%i314__rc!s4$1pB0!s:$24Hinv!s4$2!uJ'11!uA$!#fp/012Bi333Hfr!sS$3!sSE42HR!sR$4!sRC!s+$M!vq+!sL-12U!vq'Qi355Hacc!uR%5i364Hac!uF%6i374Hsok!s4$7i383Hfb!s3$8i393Hv!s3%9i3:5Hpin!sk%:i3;4Hsc!t0$3;i3<3Hs!sx%<i3=2Hr!s2$!y<%NQ!#L+%6Q17O3Q4;Q!+Wh746!+Wh'Q4=!zS$!+W[/!sF$!+W[%!+U{&!s+$!+VK1!sN%!+VK$!+X'%4!t;$!+X'&4AQ1V!+Wy0!sn%!+Ws%46!+Ws'Q4BQ4=f!+Wn1!s+$Rf0O1!+W7L=!']a,!+Q`'!'<#'!+P?,46Q4{Q!+ON/<t!#QH'3S<uO3S<vO3S<wQ!+2/1<vQ!+2&;62Q66Q!'t~~!'t~$!'t_mQ!#x`C2[!#x`'S<xQ!%QI2\!'tg-!$GF6n!#y-~!#y-&!%'}<3=O7S<y!sgC!&ZG,!'m]+!%_5SB!%OT6!#wZ$27Q3Lf5O2S<z!s3$!'lA$<{Q!$iO$4Q3QO2S<|Q!+ue%?f4!'ky$<}!#w|A!%_Q7!s+$!%O8&0!#w[3!#wR-9S<~!uO$!#wU~!#wU~!#wU26heQ!'iP2<uQ!'h{-!~N,!#AB/6!#\;$!'hN06!+M1$!#AM~!~5%n!~5?n!~5LQ2!'g~ig02^e!sS56HO5Q!'gPRrO!'fGV46Q6sO3Q6uQ6v!{]:7Q!'e>~!'e>~!'e>76xQ76O6!#B6&Q7=!'Q21<tO4eQ!'Pz+Q!'Pu8<wO3O4S=0eQ=0Q!'Pp1<tQ7CO3S=1!'PG4=1O4S=2eQ=2Q!'H;'7bQ7oQ!':8~!':8~!%sr-!&=dBlO4S=3!|<C!'9xD!%>J<8oO7S=4!sg+!'8m$!&15LS=5!uF,7!#9D$Lf3O2S=6Q3K!#8l?7S=7f0Q!+F6&1j!#8Y%O!'Zob!%'U~!%'U~!%'UV!'7Bi!zP:!z;E!'6gD!yt-!'5{$!&8'M!tg+82Q=6Q1Mf2Q2;!#?h3!yn2!yk1;!yk~!yk~!yk>!'5$-!'%@~!'%@~SQ=5Q!~^02lvf7!~_~!~_~!~_~!~_D!'%-i!~_]5!~_O5!~_\6!~_,D!~_N2lvf6!~`~!~`~!~`A!&pQ,!&mz%Q!&l%%!&ke&Q8SQ8_Q!&Xf18iQ!&XH~!&XHp!#J]X!&M4:nQ5x!$cJ,8p!#I|O27Q8rf1O!&>T+f1!&TE2!#I~'f0Q3^Q3ZfTO!'<$b!#R-~!#R-Q!yMq!&Ss~!&Ss2!y_p5xQ!&S@/8w!y_Rf1Q8x!$cB&f1!&QE5!y_/8yQ3ZfW!y_0!&Ph~!&Ph~!&Ph>8zeQ8{eQ!&OE<!&Np~!&Np|!#<I&!&5Z=]O3S=8!&5O-!#cE&!#cCM!#byD!#bZO!&NW&!#bXh5}Q27Q6tf!$2A%6Zf6O!&Mw03!+Oa'4!$n[%!#bI9!#bCS!,Y-0!u5$!%F?~!%F?~!%F?0=9!#79~!#792!&MGm!{w9=8Q!&L{I!%3I'!#l@M9:!{3I!tj&3J!zp%!'S:$!&J\/1?Q9rQ1Ef3!$vD'G!&b/8!zi+f0!zL2!$2n%!#7u~!#7u~!#7uAS=:!%iy,9BeQ9CeQ!&HE<!&GL$9IQ!&Fq~!&Fq~!&UY1h!#s{~!#s{6!&DzD!,o4+!&D<+!#8&S!#sS43M!&^{%3RQ9<!#r{Tf!+'Z,!&B~+!#7W:!&Bu~!&Bu~!&BuE9RQ!&=O2=9Q=:Q!&6l$!&6/'Q!&1@~!&1@'!&0K?9i!#A6Y!#8@&9NQ!&^d;[!&0%0!&/GG!#jQ%3Q6E!%DsF!&-bD!&-5D!&+ND!&'F=O!%6UD!&OC,!&%<-!$w4_!wU51Mf3!%3D$7!%P\'?Q9rQ3PO2S=;!&$l/=;!&$l+!&jL$7!#CS%X!&$W&1PQ93!#C`$Mf6Q1?f5!&$2L!~~7[!#Cd81j!&#i%!&#_,!#3:-!}>%!#S{~!#S{~!#S{/!s+$_!$We%!&#I89weQ9xeQ!%}e4Q!%|j+!%,;%3Q:8Q!%ji=:AQ!%jV0!%jI+:DQ:FQ:HQ:LQ:NQ:OQ:QQ:SQ:UQ:VQ:XQ!%aG2ZQ:\Q:]Q:^Q:_Q:`Q:aQ:bQ:cQ!%^p2eQ:hQ:iQ:kQ:lQ:mQ:nQ:oQ:pQ!%[sB!%[4?!%ZM+Q:xQ:zQ:|Q:}Q:~Q!%Xol!|^0!#5A4!%Ud+!%TE&;;O3S=<Q!%Wx0!%UC;R!%UC,!%VG+b!s|32]!%UC'!s$%!%W;9=!t6+]!s/'d!%W05!%Y>4;3!tU/!%VNX;@!%VD7;?f8!%V==;>!%V3/8Q!&@PH!%UID!%TtD!%R\D!%PvD!%NXD!%MgD!%LX,!%Ep2!%EjX!s+$c!s+$d!s+$!}n$!s%81Mf5!%E8-6O2Q!%E+6:!%E+4!sW%9!#8]$9!%E3&==Q!%E#4:!%E#,;Uf;!so-!sV-!%Du$;V!sF0!s@%:!%Cx18!%Ck$=>Q1?f9!s3&?!#O&'=?!%Cx0=>!%Cx^!#:Y<!%Cf5f0!%CW+!%CQ:p!%CF$!#9B$!#:f$!%CFk!s+$g!s+$h!xj$i!s+$j!#;JGk!s+$l!#;JGm!s+$n!s+$o!s+$!'S;$!%BT%!s+$r!s+$s!s+$!'Lg$u!s+$v!s+$w!tz-!%B$/!s+$!%Az>!%AYF!%A0D!%@}~!%@}'!%@jm!}o-NQ2OQ!$Fd'!$G35b!#7dA!#Qo~!#Qo'!#bqO!%??+!$FMn<zQ!$F9$<|Q1PQ9;Q!$E}^Q!$EW~!$EW~!$EW9!#E:&!%=j-!%=_&Q!%=;%!%=$&Q;eQ3fQ!%<v$!%<f5_IS=@Q!%<f-Q!%<a%=A!%<a846Q!%<a-=B!$|a$O7S=C!%;X$=DdQ=DQ!%;S,!sr%!sQ%!%;SGQ!%;N%nO1S=EQ;tQ;vQ;wQ;{Q;}Q!%#~$<1O9S=FQ=!%A,&2GQ!$~w3!sF$O4S=G!$~w&Q!$~r$!uU+!u7'Q!$~r+=G!$~r%!$~g8<8f1Q=C!$~I4!$y>&:Q=FO1S=H!$~?7Q<<Q<=Q=!#<J$46O3S=I!$~'4Q!$}~/=FO4S=J!$|J=!$g2'A!tL$O2O1S=K!$uJ,<D!s?%3S=L!$z2,O2S=M!{0${S=N!$}j'=N!$}jIh!wl&O!$}r8=PO2S=Q!$}r$=M!vD,=H!$}r,=IQ!$}^4!ue=1Q=KQ!u<0Q!t1$!t$+3!t$0K!t$M4!t$5!sn,L!snM5!sn2!tn%!sn&M!snM8!sn3!sT@9!sT0!tB%!sT=<!sT1!$|5;=O!${K+S=R!$|fM=E!$|f$!$|WD!t2/!v<%!$|W$=R!$|WH=OQ!$|DU!zs0!$tP$!$x&:!$wk-!s^0!t<$!$wl9!$wT/!t;1UQ!$zb1n!$zb$=SQ=O!$pd&n!$zb1=S!$zb'=O!$zb0=TQ!$zb/n!$sD&b!sm$dO3Q=OO3S=U!uY&=O!uY4\Q!$vo/=S!uG?BQ=S!uG/]!~?$PfCQ!$yp<C!u{1!$yU-C!$yp,=V!sA3!$yp'=W!$yp2E!$yp8=XO2S=Y!$ypNE!xF6Q=TQ=U!sd&=S!vQ6!sd'F!$}q52Q=O!$zS,!$z`2=VQ=Y!$xH+CQ<eO2S=ZQ!$yu$?!$yu$!$yj,=Z!$yj1!$yT'D!$yT'!t,$~!t,$WQ=X!t,0lO2S=[Q<nQ<of?!$xf$!$x[,=[!$x[1<qQ!$q,$D!$q,2;!#]e&p!$p~3!s23!$q&&p!$pzGp!$psGp!$pmm!tr$5!s+$!uT$37!s+$8!s+$9!s+$:!s+$;!s+$<p!$p$,!$nC%1!&_c$f3O1!#;|<!y>%!,#>$hQ;hO1!%']'!y[+!-PY,5Q;hQ=@!-O~2!|M:0Q<d!|M&!s>3k!|J&!#?l1!-MO-43!%#R+43!#34$!sF04!sF-4!sF/<k!s/'dQ!-Mk-Q46O3!#@c0L!#Ty&!-M6$ei3>2RL!vl$>!s+%i3?4AmS'!s4$?!w$%!s+$Ko").
Qed.
End FillT.

(** the fill's end: have stored, t4 := have, t2 := s11, t3 := frame 496, the loop's check *)
Lemma icl_fill_end : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S j nn hve x : Z),
  getr R 9 = zw FA -> getr R 21 = zw SHB -> getr R 14 = zw ((S + 156) / 2 ^ 3 + 2147450880) -> getr R 17 = zw j ->
  getr R 15 = zw nn -> getr R 27 = zw hve ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= j <= 316 -> 0 <= nn <= 316 -> 0 <= hve < 2 ^ 64 ->
  0 <= x < 2 ^ 64 -> (S + 7176 <= FA \/ FA + 640 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 640 ->
  shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 208) 8 (S + 156) -> cell s6a_segs M (FA + 496) 8 x ->
  (forall y : word, S + 156 <= bv_unsigned y < S + 160 -> M y <> None) ->
  rng RNG FA 640 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw icl_FE) M s6a_rom)
               (mkst R' (zw (if j <? nn then icl_H else icl_E)) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 j)) s6a_rom)
    /\ getr R' 29 = zw j /\ getr R' 7 = zw hve /\ getr R' 28 = zw x
    /\ (forall q, reg_in q [7; 11; 28; 29]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S j nn hve x H9 H25 H14 H17 H15 H24 HFA HS HSa Hj Hn Hhve Hx DS AmS AmF Zs C216 C496 WS FpF FpS
    FpSs.
  unfold SHB in H25.
  pose proof (ia_shadow_of_range (S + 156) ltac:(lia)) as R140. rewrite shadow_of_div in R140. unfold SHB in R140.
  unfold icl_FE. destruct (Z.ltb_spec j nn) as [Hlt | Hge]; unfold icl_H, icl_E.
  - symF_open s6a_segs (CFG [] [] [] [icl_H; icl_E] []) 20%nat [false; true]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat); (17, EVar 34%nat); (15, EVar 35%nat);
       (27, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 317); (35%nat, 317); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^48)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; j; nn; hve; x; S + 156] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a90))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FE1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FE1" T end; fail]|].
    split; [rg HR (29%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  - symF_open s6a_segs (CFG [] [] [] [icl_H; icl_E] []) 20%nat [false; false]
      [RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat); (17, EVar 34%nat); (15, EVar 35%nat);
       (27, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 317); (35%nat, 317); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^48)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; j; nn; hve; x; S + 156] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1a90))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    9: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: symF_cut_sok.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: symF_cut_sc.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try sh_rd); (try sh_sep); (try side) end).
    all: try symexF_acc. all: try sh_rd. all: try sh_sep. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FE0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-FE0" T end; fail]|].
    split; [rg HR (29%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?szwrap32_small by lia; lia])|].
    split; [rg HR (7%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
Qed.
End FXG.
