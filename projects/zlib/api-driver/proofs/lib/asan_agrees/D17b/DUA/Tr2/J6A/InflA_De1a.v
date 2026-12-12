(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_De1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): the DISTEXT arm (+0x5bc; g-residue's
               ), machine level, in InflA_Lit1a's footprint form. The arm loads extra and jumps to the body at +0x37a4,
   where DIST's code also falls in with a2 = extra:
   - ide_entry: +0x5bc -> +0x37a4, a2 := extra (frame 200 = &extra, its shadow checked);
   - ide_zero: extra = 0: mode := MATCH, s5 / s8 kept, on into MATCH's code (+0x38d4);
   - ide_skip / ide_head: extra <> 0, to the tail (+0x3868) when bits >= extra, else to the pull loop's head
     (+0x37c4) with a1 = a6 = next, a5 = bits, a3 = have (copies: s5 / s3 / s8 keep the entry's);
   - ide_dry: have = 0 at the head: +0x4a10 rebuilds s3 / s5 from the entry's (all of the input consumed), s8 := 0,
     s11 := ret, &next_out's shadow checked (frame 368), to pca_leave;
   - ide_step_h / ide_step_e: one byte from the head (its shadow checked, a partial granule rechecked at +0x3804),
     hold += byte << bits, back to the head or on to the tail;
   - ide_tail: offset += hold & mask(extra), hold >>= extra, bits -= extra, back += extra, mode := MATCH,
     s5 := a4, s8 := a3, on into MATCH's code. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_InflA_De1a () := KReplay.lz_vm "#$FzK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z2le!s],7Numbers7BinNums1Z!s`>3div!sC=add!s~@2!sD=8positive!sKI3!tS=pow!shG!v<?t!sB<7div_pos!sG<>pow_pos_nonnegI!wd74True00!sj<:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!s,&K!t?=1I!wb?0!s`29Datatypes4list01I!tY5:ZM!s1';!u:%Proof00I!srA0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!tg8!sp22K!v>A!uvG3!sj<6option02!t~I3!t~E3!x]<8B!t^&!sH6!{N-CZ!sT$Checker_sound!}&82eq!}$/!v<3bool!}&?!sF$1I!t$;0!ttA=!tt0!sR6!|^&4f!{I5!#98,!}^A!z#F7!#8]=N02!#5X;Bdiv_lt_upper_b!w'%!t;C5!#8b<mul!sC<=pow_le_mono_r!sM=mod_pos!t\<!v7,!#:;<6modulo!#7/=N00I45stdpp9bitvector;definitions2bv00C!sI@;bv_unsigned!sPA5bv_eqK!t?D1C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E1:SymEx2Expr2zw!tYA4BvWfC!zI76eq_!ze;2ex00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapI!u?U4LibA5ExecF7mstepsF00C<!snUD17b3DUA3Tr23D6A6Segs6a8s6a_segsC8!szT8PropExec4mkst!tcn7s6a_rom!tbV7CatExec6wbytes!wd;?!s<26BvBase=Z_to_le_!sc$!#5w;3nat!#9t=!sE$!zte6szwrapC:!w_UZlibSpec6zmodel<InflateState3BAD!#GO?3!xy`get!#4v<3sub!v6Y9!v6%Tac6reg_in!#D`A2!#:|A!sF-5Lists7ListDef6Forall02I!tvX6!tv%8sidecond00C!snac_denot!vTc3mkEC!zo<app!w]dNoVals!smc2F0!uadF0'K!x'i5K!}{c4expr0:!snj2!snj1!v>j1K!#;D?5Instr;branch_!sX$2!tHj3!sn`6region01!#:Sf9ShadowSym6sh0_r!#Nu<!#Jq&0!#6`^3rdn!#AHded!#LgC1!#<'Rbytes_le_to_Z!#B+78!#B+$_r!#5kYMemRel<cell_read_at!#N\H!#Yg<6of_na!#Yk<9mod_smallK!#Ld?!#W&/!#PBD5Psatz06!sOK2!tLN!uc=7add_0_r!#FM8or!#E1h!{w,<sh_apart_sub!#T<E6!#=+B1!#<<_9scs!#<=h=!t^%_of_rev!#7<i3!tdc7pins_ok!#UP<prod00I!t~i!#V@=!t6$!#W$<:comparison!sl>!sL/2!#5Idvv!v~c8vb_goalsI!#Iq?!#@Pc8f!t6&!y#drg!so$I!#;sf0!#g6Bmod!#g60!#i@@mod!#8s73not!#XX@neg!#XX$!sM+5!t\$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!t{4!zE%e!#7QJ4!#[t=3Pol!#d0E!sp&5!sOK7!#6ZE7!#8C75False!#Kla7flat_ok!#K#<snd!t0`6sok!t/@fst!#@=J>Riscv!sE+8store_ok!#>a<to_na!#9&c>symex_!t=+!wy5;ZifyClasses;rew_iff_rev!x$3Peano2le!}I8!sk/5mkre!#b\34Znat5Nat2Z6inj_le!smB7!tZ&!sMB9and_morph!#D'8!uD%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!v@E!#R[e8!#6f%!#7WV!#`p,6acc_in!ska<rng_acc_litZ!uOY7!uO%F7accs_ok!sla8run_accsC=!uNU!#E2/J6A:InflA_De1a3FXG6ideM_C!x-c4RVal!skc;entry_state!#4W;6length!vpa<symexF!#r_%!#6V^9sym!u$%!#UjZ!#DD3<!snj4!snj@!#WJF5aluop07!#A_`s!xp$00K!slg!wVk6!snj8!snjA!wVN3I!{Cj!#@n`3run!#AW`reg!#6G\!y/+_reg!#J2dchanged!sndsr_pins!uJ`5sr_i!#DIainv!vyc4s_pc!sh`9mem!#VY^!v-+_lo!#MN<4la!#Lc,!sD5xo!#_@Y!}\-5zaluw!#=Bu@ide_land_negmask!$-99x01!#as;tra!z0b6sr_get!vEd4zalu!slV3J6S7InflMem>zalu_srl!#b?$C3!$$2$7tactics<f_equal_help!$,YD4!v6]Aux>!#yd$32!tZ&!~|b:!#wL$_sub!yav5ide_T!t#{MC>!t#t4Tail;de_tail_mem".
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
(*                step 3 (proof search only): this text's lia is LiaFastL.lia_fast (         ed.4) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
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

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

(** hold & ~(-1 << e), the and in the hold-first order *)
Lemma ide_land_negmask : forall h e, 0 <= e < 32 -> 0 <= h < 2 ^ 64 ->
  Z.land h (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h mod 2 ^ e.
Proof. intros h e He Hh. rewrite Z.land_comm. apply negmask_land; lia. Qed.

Definition ide_A : Z := (addr! (AddrA.f_inflate + 0x5c0)).    (* the arm *)
Definition ide_B : Z := (addr! (AddrA.f_inflate + 0x36e0)).   (* the body (DIST falls in here) *)
Definition ide_H : Z := (addr! (AddrA.f_inflate + 0x3700)).   (* the pull loop's head *)
Definition ide_T : Z := (addr! (AddrA.f_inflate + 0x37a4)).   (* the tail *)
Definition ide_M : Z := (addr! (AddrA.f_inflate + 0x3810)).   (* MATCH's code *)
Definition ideB_C : cfg := CFG [] [] [] [ide_B] [].
Definition ideX_C : cfg := CFG [] [] [] [ide_H; ide_T; ide_M] [].
Definition ideM_C : cfg := CFG [] [] [] [ide_M] [].
Definition ideL_C : cfg := CFG [] [] [] [pca_leave] [].

Lemma ide_M_eq : ide_M = pca_arm MATCH.
Proof. vm_compute. reflexivity. Qed.
Lemma ide_A_eq : ide_A = pca_arm DISTEXT.
Proof. vm_compute. reflexivity. Qed.

Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ext : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 0 <= ext < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C200 : cell s6a_segs M (FA + 216) 8 (S + 116).
  Hypothesis CEX : cell s6a_segs M (S + 116) 4 ext.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ide_entry :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_A) M s6a_rom) (mkst R' (zw ide_B) M s6a_rom)
      /\ getr R' 12 = zw ext /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS Hext DSF AmF AmS ZS C200 CEX Rf Rs Rsh.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ide_A, ide_B. symex_pc_lit.
    symF_open s6a_segs ideB_C 15%nat [true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31)]
      NoRegions [FA; S + 116; ext] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x5c0))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: symF_cut_sok.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: symF_cut_pins.
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: symF_cut_sc.
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEA" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (12%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.

(** the body's entry (+0x37a4): a2 = extra; s5 = next, s3 = bits, s8 = have *)
Section Body.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S nx have bits ext : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H12 : getr R 12 = zw ext.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 0 <= ext <= 15.
  Hypothesis Hbits : 0 <= bits < 64.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C208 : cell s6a_segs M (FA + 200) 8 (S + 112).
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac body_run brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs ideX_C 20%nat brs rds
      [(9, EVar 32%nat); (12, EVar 33%nat); (19, EVar 34%nat); (26, EVar 35%nat); (27, EVar 36%nat);
       (1, EVar 37%nat); (30, EAdd (EVar 38%nat) (ELit 2147450880)); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 16); (34%nat, 64); (35%nat, 2^64); (36%nat, 2^31); (37%nat, 2^48); (38%nat, 2^57);
       (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^15)]
      NoRegions [FA; ext; bits; nx; have; S + 8; (S + 8) / 2 ^ 3; S + 112; S + 7164; BAD] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x36e0))) M s6a_rom) R' HR Hfr Hms;
    try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia);
    try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).

  Local Ltac body_open :=
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]);
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.

  (** extra = 0: mode := MATCH, into MATCH's code *)
  Lemma ide_zero : ext = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom)
                 (mkst R' (zw ide_M) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -5))) s6a_rom)
      /\ getr R' 26 = zw nx /\ getr R' 27 = zw have
      /\ (forall q, reg_in q [5; 6; 11; 13; 14; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H12 H19 H21 H24 H7 H22 H25 HFA HS Hext Hbits Hnx Hhave DSF AmF AmS ZS C208 C248 C488 W8 Rf Rs Rsh.
    intros E0. body_open. unfold ide_B, ide_M. symex_pc_lit.
    (*            1.4: the body loads t0 := frame 240 (S + 7164) first, then t1 := frame 200 (S + 112) *)
    body_run [true; false] [RVal (EVar 40%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat)].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEZ" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** extra <> 0, bits >= extra: to the tail with a4 = next, a3 = have, a5 = bits *)
  Lemma ide_skip : ext <> 0 -> ext <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom) (mkst R' (zw ide_T) M s6a_rom)
      /\ getr R' 14 = zw nx /\ getr R' 13 = zw have /\ getr R' 15 = zw bits
      /\ getr R' 5 = zw (S + 7164) /\ getr R' 6 = zw (S + 112)   (*            1.4: t0 = &back, t1 = &offset *)
      /\ (forall q, reg_in q [5; 6; 13; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using H9 H12 H19 H21 H24 H7 H22 H25 HFA HS Hext Hbits Hnx Hhave DSF AmF AmS ZS C208 C248 C488 W8 Rf Rs Rsh.
    intros N0 GE. body_open. unfold ide_B, ide_T. symex_pc_lit.
    body_run [false; true] [RVal (EVar 40%nat); RVal (EVar 39%nat)].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDES" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (13%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (5%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** extra <> 0, bits < extra: to the pull loop's head with a1 = a6 = next, a5 = bits, a3 = have *)
  Lemma ide_head : ext <> 0 -> bits < ext ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_B) M s6a_rom) (mkst R' (zw ide_H) M s6a_rom)
      /\ getr R' 11 = zw nx /\ getr R' 16 = zw nx /\ getr R' 15 = zw bits /\ getr R' 13 = zw have
      /\ getr R' 5 = zw (S + 7164) /\ getr R' 6 = zw (S + 112)   (*            1.4: t0 = &back, t1 = &offset *)
      /\ (forall q, reg_in q [5; 6; 11; 13; 15; 16]%bv = false -> getr R' q = getr R q).
  Proof using H9 H12 H19 H21 H24 H7 H22 H25 HFA HS Hext Hbits Hnx Hhave DSF AmF AmS ZS C208 C248 C488 W8 Rf Rs Rsh.
    intros N0 LT. body_open. unfold ide_B, ide_H. symex_pc_lit.
    body_run [false; false] [RVal (EVar 40%nat); RVal (EVar 39%nat)].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEH" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (13%bv : reg)|]. split; [regv HR (5%bv : reg)|]. split; [regv HR (6%bv : reg)|].
    fr_done Hfr.
  Qed.
End Body.

(** have = 0 at the head: s3 / s5 rebuilt from the entry's (s3 = bits0, s5 = next0, s8 = have0), to inf_leave *)
Section Dry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP nx0 bits0 have0 retu : Z).
  Variable RNG : footprint.
  Hypothesis H13 : getr R 13 = zw 0.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H19 : getr R 19 = zw bits0.
  Hypothesis H21 : getr R 26 = zw nx0.
  Hypothesis H24 : getr R 27 = zw have0.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hb : 0 <= bits0 < 64.
  Hypothesis Hh : 0 <= have0 < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx0 /\ nx0 + have0 < 2 ^ 63.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Lemma ide_dry :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (bits0 + 8 * have0) /\ getr R' 26 = zw (nx0 + have0) /\ getr R' 27 = zw 0
      /\ getr R' 23 = zw retu /\ (forall q, reg_in q [11; 19; 26; 27; 23]%bv = false -> getr R' q = getr R q).
  Proof using H13 H9 H19 H21 H24 H25 HFA HZ Hb Hh Hnx Hret AmF AmZ ZZ C296 C368 Rf Rz Rzsh.
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold ide_H, pca_leave. symex_pc_lit.
    symF_open s6a_segs ideL_C 20%nat [false; true]
      [RVal (EVar 37%nat); RVal (EAdd (EVar 38%nat) (ELit 2147450880)); RVal (ELit 0)]
      [(13, ELit 0); (9, EVar 32%nat); (19, EVar 33%nat); (26, EVar 34%nat); (27, EVar 35%nat);
       (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 1); (37%nat, 2^64); (38%nat, 2^57)]
      NoRegions [FA; bits0; nx0; have0; 0; retu; (ZP + 24) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3700))) M s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    8: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: symF_cut_sok.
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: symF_cut_fb.
    3: symF_cut_vb.
    16: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    15: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    14: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    13: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    12: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    11: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    10: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    9: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    8: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: symF_cut_pins.
    7: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    6: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: symF_cut_sc.
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try sh_rd); (try side); (try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)) end).
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDED" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End Dry.

(** one byte from the head: next x lies in an input range [P, P + L) with shz shadow *)
Section Step.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have ext b P L : Z).
  Variable RNG : footprint.
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H16 : getr R 16 = zw x.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H13 : getr R 13 = zw have.
  Hypothesis H12 : getr R 12 = zw ext.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits.
  Hypothesis Hbe : bits < ext <= 15.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as P15.

  Local Ltac post HR Hfr :=
    split; [regv HR (11%bv : reg)|]; split; [regv HR (16%bv : reg)|]; split; [regv HR (14%bv : reg)|];
    split; [regv HR (15%bv : reg)|]; split; [regv HR (13%bv : reg)|];
    split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia
                  | match goal with |- ?G => idtac "G26" G end; fail]|];
    fr_done Hfr.

  Local Ltac step_run cfg brs rds k :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs cfg 30%nat brs rds
      [(11, EVar 32%nat); (16, EVar 32%nat); (15, EVar 34%nat); (13, EVar 35%nat); (12, EVar 37%nat);
       (20, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 15); (35%nat, 2^31); (36%nat, 256); (37%nat, 16); (38%nat, 8)]
      NoRegions [x; hold; bits; have; b; ext; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3700))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac step_run_open cfg brs rds k :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symF_open s6a_segs cfg 30%nat brs rds
      [(11, EVar 32%nat); (16, EVar 32%nat); (15, EVar 34%nat); (13, EVar 35%nat); (12, EVar 37%nat);
       (20, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 15); (35%nat, 2^31); (36%nat, 256); (37%nat, 16); (38%nat, 8)]
      NoRegions [x; hold; bits; have; b; ext; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3700))) M s6a_rom) R' HR Hfr Hms.

  (** bits + 8 < extra: back to the head *)
  Lemma ide_step_h : bits + 8 < ext ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_H) M s6a_rom) (mkst R' (zw ide_H) M s6a_rom)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 16 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ getr R' 15 = zw (bits + 8) /\ getr R' 13 = zw (have - 1) /\ getr R' 20 = zw (hold + b * 2 ^ bits)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 17; 20]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H15 H13 H12 H26 H25 Hh Hb Hbe Hhv Hbb HP HL HPL Hx AmP Zp Cb FpP FpPs.
    intros Hb8. pre. unfold ide_H. symex_pc_lit.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_run_open ideX_C [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)] 0.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEH0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_run_open ideX_C [true; true; true; true] [RVal (EVar 38%nat); RVal (EVar 36%nat)] k.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEH1" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.

  (** extra <= bits + 8: on to the tail *)
  Lemma ide_step_e : ext <= bits + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_H) M s6a_rom) (mkst R' (zw ide_T) M s6a_rom)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 16 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ getr R' 15 = zw (bits + 8) /\ getr R' 13 = zw (have - 1) /\ getr R' 20 = zw (hold + b * 2 ^ bits)
      /\ (forall q, reg_in q [11; 13; 14; 15; 16; 17; 20]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H15 H13 H12 H26 H25 Hh Hb Hbe Hhv Hbb HP HL HPL Hx AmP Zp Cb FpP FpPs.
    intros Hb8. pre. unfold ide_H, ide_T. symex_pc_lit.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_run_open ideX_C [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)] 0.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEE0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_run_open ideX_C [true; true; true; false] [RVal (EVar 38%nat); RVal (EVar 36%nat)] k.
      6: symF_cut_acc.
      7: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: symF_cut_sok.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: symF_cut_fb.
      3: symF_cut_vb.
      16: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      15: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      14: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      13: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      12: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      11: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      10: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      9: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: symF_cut_pins.
      8: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      7: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: symF_cut_sc.
      6: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      5: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      4: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      3: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      2: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      1: (symF_go; try symF_tag 7%nat).
      all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try exact Rk); (try sh_sep); (try side); (try symexF_acc) end).
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IDEE1" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.
End Step.

(** the tail (+0x3868): a2 = extra <= a5 = bits, s10 = hold, a4 = next, a3 = have, t0 = &offset, t1 = &back;
    back's cell holds bku = back mod 2 ^ 32 (lw sign-extends it) *)
Section Tail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S nx have bits hold ext off bku : Z).
  Variable RNG : footprint.
  Hypothesis H14 : getr R 14 = zw nx.
  Hypothesis H13 : getr R 13 = zw have.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H12 : getr R 12 = zw ext.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H5 : getr R 5 = zw (S + 7164).   (*            1.4: t0 = &back, t1 = &offset (swapped from 1.3.1) *)
  Hypothesis H6 : getr R 6 = zw (S + 112).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 1 <= ext <= 15.
  Hypothesis Hbits : ext <= bits < 64.
  Hypothesis Hhold : 0 <= hold < 2 ^ 64.
  Hypothesis Hoff : 0 <= off /\ off + 2 ^ ext <= 2 ^ 31.
  Hypothesis Hback : 0 <= bku < 2 ^ 32.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis COF : cell s6a_segs M (S + 112) 4 off.
  Hypothesis CBK : cell s6a_segs M (S + 7164) 4 bku.
  Hypothesis W96 : forall x : word, S + 112 <= bv_unsigned x < S + 116 -> M x <> None.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition de_tail_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes M (zw (S + 112)) (Z_to_le_bytes 4 (off + hold mod 2 ^ ext))) (zw (S + 7164))
                   (Z_to_le_bytes 4 (szwrap 32 bku + ext)))
           (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -5)).

  Lemma ide_tail :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ide_T) M s6a_rom) (mkst R' (zw ide_M) de_tail_mem s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ ext) /\ getr R' 19 = zw (bits - ext) /\ getr R' 26 = zw nx
      /\ getr R' 27 = zw have /\ (forall q, reg_in q [11; 16; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof using H14 H13 H15 H12 H26 H5 H6 H7 H22 H9 H25 HFA HS Hext Hbits Hhold Hoff Hback Hnx Hhave DSF AmF AmS ZS
              C488 COF CBK W96 W7148 W8 Rf Rs Rsh.
    ltac2:(KReplay.run1z (kr_t_InflA_De1a ()) [] "#-ZBp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000KS11g000gS12g001ES13g001bS14p,1Sg002?S15g002]S16Q!s%$g003BS17O1O1S18O1S19O1S1:O2S1;g003gS1<Q15!sU$!sM&=Q!sm$4DS1>!s;+?O2S1@O2S1AO2S1Bg004iS1CQ1AQ1<Q!s[$Q1>!tE%!s/$!sb,DO1S1EO1S1FO1S1GO1S1HO2S1IO2S1Jg005EQ1;Q1@g005fS1K!sv$!tA$LQ1CQ12Q1=O2S1MQ11!s4$?O2!s?'!tc$NpB1000!s+%S1O!sN'!s\$Pg006NS1Qg006jS1R!t,%f1O3pB0000i202HapB0120S1SQ1PQ1Q!si'!t-$T!t-+!sI$Ug007NS1Vp,1S!sI&W!sW%p,1SO2Q1T!sf'3!sJ-XO2!tw1YQ!uc&5!vX'!wf$ZO1S1[O1S1\O2S1]Q!up,\!up,!w=%!sH$^!t#3_!u;'!uc%\!uc,!u]'`!u]1!sh/!sF$a!ti->!s%-!y?,bO1S1c!s2%dO1S1eO2S1f!t{-e!t{3!sH$g!t{3h!t{1e!t{5i!t{1g!t{3j!t{4!z-$kO1S1lO1S1mO2S1n!ti-m!ti3!sH$o!ti3p!ti1m!ti5q!ti1o!ti3r!ti4!{v$sO1S1tO1S1uO2S1v!ti-u!ti3!sH$w!ti3x!ti1u!ti5y!ti1w!ti3z!z<1!z/${O1S1|O2S1}!ta-|!ta3!sH$~!ta220!ta1|!ta421!ta1~!ta222!ta%p,3extO2S23!tT+!s:,4!tZ/!s=,5O2S26!tZ'7!s/'8!tc/!sT%!tf59!tf0!sq%:!ti1;Q1V!#4U$O2S2<!u9';O2S2=!~O$B!v+1>g008?S2?i219__sat7149pB2121i22!s9'50!s9$2i23!s9+1!s9$3i24!s9+2!s9$4i25!s9+3!s9$5i26!s9+4!s9$6i27!s9+5!s9$7i28!s9+6!s9$8i29!s9+7!s9$9i2:!s9+8!s9$:i2;!s9+!u4%;i2<!s9'6!u4%<i2=!s9+!u4%=i2>!s9+!u4%>i2?!s9+!u4%?i2@!s9+!u4%@S2@Q1Qp-0g008[S2Ag0099S2Bg009YS2CO1g00:ES2DQ!s3'eS2EQ2Af1O2S2Fg00;CS2GQ2A!sE$;aS2Hg00<ES2I!s;'=0S2Jg00=OS2KQ2Kg00=oS2Lg00>OS2MQ!sQ&Q2JQ!sG$Q!sB$?3S2N!sB;WS2OQ!u#$@BS2PQ2AQ12O2S2Qg00@eS2Rg00ALS2S!sA$7O2S2TO4g00AoS2UO7S2Vg00BOS2W!t27f3O6S2XO7S2Yg00C3S2ZQ2KO1Q!tb9Q!t]$Q!tM$CUS2[g00D<S2\!s<$TQ!tq&:O2S2]O3S2^O4Q!tV%_O8g00D_!s},LO2S2`g00EAf0f2g00F3S2ag00FMS2bg00FmS2cO2S2dg00GMS2eQ!s>$Ggf0f2O2Q2cO3dg00H!uv%2f1O3O4S2fi2A4__ff!xp$Ai2B8__varmap!s8$Bi2C5__wit!s5$Ci2D4__x1!}v$Di2E4__p!s4%Ep-0!wI%I2S2g!#32$f0O2S2h!y5%i!}r'4f1!ur&jO2S2k!~O-D!s+$Ef0Q1C!#=X$gO2S2lp,1Sp,2HSO3S2mi2F7__arith!tf$Fi2G;liafast_de!u2%GS2nQ2?Q1QQ2B!zo$Q!zw,IMS2o!v~&!zm%!x8CQ!yZ$IkS2p!s7$!x0%=O2S2qg00JNS2r!#B]+O3S2s!xB&Q2`Q2!w$&!vt%!vk%Q1Nf0!u6'H7!u6&!s7$HS2t!z]$Jl!#5R$Q1IQ2tQ!}X'!tP$!uK1Q2F!uA,H!uA9!|j8Q2X!urBTQ2RQ!um&qQ2rQ1d!uX%u!zt+vO7S2wQ!{|I^!vj%KXS2x!s7$s!t+1G!t+%yO3!t-&O8!vb;!zG%!z?/Q2gf1Q1Cf0!yR&zO2S2{Q1CQ2jg00L;S2|!vp%O2!#;N/!z:/!#E%'S2}!z:0~!ww%!yx%O5O4Q2gQ1BQ1JO2S30g00LX!#;7'Q15Q1sO1S31!zH9Q!zCUQ2q!ynDM!yn'!yc&32!yP~!yPB[!|9&31O2!yE'33O7S34!yE+33!xPV1f0!s{$S35O2S36Q11f1!s8$!xB91!wT$7O1!#@I&!s-%p,4HextO3S37!xJ1Q11Q25!#BY%!t8%8O!#A`/Q32O3Q27g00M?S39p,4holdQ25!w61A!#405MfS3:!v7$!s+$!#<5$2O2S3;f2!y-'O4f!y:+O4S3<!woD!s=:!ymC[Q!#;a%8O2S3=!wo+>!~1,VO8!s3,!y=Q!tL@!#6G$!wa%O2S3?Q2[Q!tQ-@Q!#=&94O6S3AO7!tq0!y_Ci2I4__x2!s4$I!ym1A!#:?$f!tU$B!#:`%!yf+!~G$!y[+!wq%Cf3O2S3D!sR&2!#Hh0!z@-I!zF-!yR'!t5$E!s4&25f2!zI'5!zF03!tG'2g00NDS3F!y},O2S3GO2S3HQ1CQ3G!s9$O2S3Ig00NdS3Jg00OBS3Kf0O1Q3Kf1O1Q2gQ2eQ3Kf2O1f1f0O3Q2e!#=R$OeS3Lf3f2O2Q!s/$1O2O3S3M!uz'e!zq$Lf!v7$!s/%0O!{l$!sx$3O1!sA$3!#H\%3NQ3M!sB&4O1!t$$!sB&g00POf2!tO%f0n20010!s#$12!s-%0i2J2b!wq%Ji2K2b!#?Q$Ki2L1n!s1$LS3OQ3JQ!uW13N!w5$J!s+$K!s+$LS3Pf0Q2rQ1{O1S3Qg00Q3S3RQ3Q!#U^,6!#YD,!s82!#T<16Q1bO1S3SO1S3TO1!s$1S3U!s95VQ2?O3S3Wg00QVS3XQ3VO1S3YQ2a!vu$VO2!w$+Q3QQ3W!w&$!s1$YO2O3dO4i2M1H!y1$MS3Z!vy%Q3QO1S3[Q!uE%!t7$g00RZS3\!s7%O2dO3Q3YO3S3]g00S=S3^Q3[Q3WQ3[g00SYS3_g00T3!vB$!uQ$`Q3[O2S3aQ3aQ2gg00T_S3bg00UgS3cp,3RNGg00W;S3dp,2fxp,1Rf1p,1Mg00X<S3eO5Q!sB&f0Q3X!w1-!vt1!vN7fO1S3gg00YOS3hQ!s%$p,1M!sn$4!#DM$!su+F!sZ%iO1S3jO2S3kO1S3lg00ZQS3mg00[NS3nQ!s%'g00[mS3o!s]%pO1S3qO1S3r!t%$3offQ3GO2!{B$!t>7>!s%:!sA%!#ZJ$3sO1S3tO1S3u!uU3O1S3vO2S3wO1S3xQ3mQ!tJ$g00\LS3yQ1\p,3bku!#:G&!~7%z!t]&;O1S3{!s\/]TS3|g00^hS3}!x0&~!s[$40O3S41Q3e!#@?&2e!xd%_FS42f0!yN$`Q15Q3TO1S43!zg%44O2!t;$3!#3x/45O1S46!#4G$!sp$Q!sk1!v$&8O1S4!v#%48!sx&9!sx$g00`GS4:p,4bits!#VJ'4;O1S4<!t$>6Q3t!sx%=!sx&>!sx$p,2nxO1!s`=3uO1S4?!s[&@!s[&4have!s]$3KQ3`O1S4AQ!#MT&`dS4Bf0g00akS4CQ4A!tW-cO1S4D!su&EQ!sE3ZO1S4F!sE&G!sE&49!s/'>!s/'@!s/'4Q2BQ4AO1S4HO3!s$,S4IO2g00bKS4JO3S4K!uU,!#7&$42!}+%O2S4LO3S4!#7R%i2N1qpB112N!{,$!xx$NO2i2O2R'pB012OO2i2P1b!s3$PQ3OQ3Pf0Q3Q!#3O&f!u8&OQ3g!#4S&f!#4S14O!#4S+g!#4S%!#4N%4P!t{&!su-Q!#4A%f!#4A%gO3S4QQ!#4<$4O!sT$_Q!#3z&Q3bQ!#3p&Q!#3k,Q3W!~h%eO5S4R!#3j+f1Q!{P,4NO2!u_'!uZ%g00bkS4Sg00cLS4Tg00dTS4U!t3$1Mg00eZp,1Rg00f^Q2AQ4CQ2A!yt$!s1'!yJ$!s3+bits!s3'3ext!sL,old!s3%Q3k!s/'w!s/&1;!s/'!t0,F!s1&Q12!sw+off!s2+bku!sm'|Q2B!#DB$3!s$=S4Vg00g;S4WO3g00hBS4Xg00iES4YO4S4ZO3S4[g00jIS4\g00kQS4]g00lYS4^Q!#6&,!s%|rO1S4_O1S4!}2$aO1S4bO1S4!|m$dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4!t2$sO1S4tO1S4!~f$vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51!#p$$52!#>k0!s%G>!s%CtO1S53!#8o4!s$AS54!s,%5!vi$oO1g00maS56Q12O1O4S57Q4CQ!{K$niQ4Jg0101Q!sF&Q!sN-8!sN%Q4\Q51Q12Q3rQ!xp8!v&%9O1S5:O1S5;O1S5<!tU%=O1S5>O4S5?!tE'10cS5@g011kS5AQ4]Q4^Q!se%B!vn&CQ55!#9&%!uF'DO3S5EQ5A!t[&15!#9B$5FO3S5GO2S5H!u#-!sh$!ux&!uK/I!sJ&!uT+5@!sz$BQ12Q!sr%JQ!su%K!su-B!uv0!uL%LO1S5MO4S5N!sr04^Q!uy%OQ55Q!u/%PQ5JO2S5Q!sP-P!t6&R!t6-O!u,:S!u,94^Q5<O1S5T!z?1l!x},U!zY7sO1S5VO1S5W!sP,XO3S5Y!tw&Z!t6-Y!tw&[!tw-TQ5UQ4b!v/'!v&$\O1S5]O4S5^Q2BQ4TO1O3S5_O3S5`O3S5aO3S5bO3S5cO3S5dO3S5eO3S5fO3S5gO3S5hO3S5iO3S5jO3S5kO3S5lg0131S5m!#76%!#BR1!#Hl,3i!uA%nO1S5o!uQ,pQ3kp,2ZS!#X@bY!#]cI!#SC$T!#Qe&5q!#WqHS5r!tj'iQ3B!#WY4S5sQ2m!#Op-S5t!#\4mPQ2AQ5pO2S5u!#\?CC!|B$pO2!#\G15v!w,c!#ajJ!#jX&5uO3S5w!w;$!#aj,!{D$!#aeX{Q11!#hb$!v+%x!$&8+!s|$!#a[7Q!#a?0S5y!v#%!u|C!#XoV!#_'$!#mQ03jO2S5zO3S5{!z9+|!soA5{Q2RQ5w!vD'7!vDA!t>$g!#_N$14f0!tB&}O2S5~Q1CQ5}!s>%!vU$60!vG&12Df0p,1SO1!v@/O:Q3_Q2DQ3KQ2rQ19!}g&61Q6!#W8%g014FS62Q6!s?$3g014hS64!~j&!#ND$g015hS65Q4ZQ52O2S66Q55O2S67O1S68!#6Q&O4g016lQ61f0O2S69!#X3+17NS6:f0O1Q!sn&!#6|%2S6;O3S6<O2i2Q2bs!v#$QO2eQ!#DP'!sV$7O4eQ4SQ4TQ4[Q58Q5k!#GD%12!#GD'6;Q6;O3!sb38O4eS6=!se-?Q5jg018KS6>!xJ$k!s+$_Q!v:-Q63Q!v$/!#X5$rO4Q69O3S6?!tC'!uN$!#Dh$O3!#Ft%QO2i2R1z!s3$Rg018iS6@!ss+kQ3r!sX%!s++COFQ!t[$!#EZ%2!#M+$!s5&f0O3!sr%!{[I!{DAg01:3S6A!#6C+!zVAS6B!t^+f0!tZ%1!s>$Cf0!up&!z90Q3F!u=&!~7%2|Q1:g01:ZS6D!#EZ$6EO!yb$FO2g01;:S6G!sY&6F!#fI3!#Hv$Cg01;]S6Hg01<IS6I!yr%=2S6J!x-$rO2S6KQ!s?$Q!s:&!|8$L!s4'oO2S6MO3S6NO3g01=[S6OO2!vj'O3!vl+!#gP-3;f3!#gF/!#gg%!s8%f3!#gq%3O2S6PO4O4!#gZY!#fz-!#9FE!#ge$DO2S6Q!#7-'S6R!#gZY5q!#8_I6QO3!#8\21tO1O3S6S!#5q&6T!#gM-!tWP!#hN<5O6S6!t+$V!t&,!uDZ!#va4[!#:o,S6WO7S6XO8!#iWD!s+$Ii2S4__x!}]%S!#;70!s%$!#iV'!y>$Y!#iY+3B!#;V&f3O!$4,$S6ZO2!#iu1!s]$[f5!s?,!sq&\Q1Cf3Q1^O!#j+4!#j26S!#j8'3EQ25!#qK&3offf5p,4Hoff!#j7&!#qW03O6O8Q14Q3k!$'t$6]g01>GS6^Q3kO1S6_O6!#6FAQ14!#8S&1O2S6`!sp&aO1S6b!#6`+!#6]/!sX'>O2!#6b-!#882?!#8t0HQ5iQ!#80,g01>hS6c!w5%Q13Q3w!$4T$6dQ5!|W$ef0O2!sF&3kQ5FO2S6f!u&$d!#;<%g!w,%!#8#%?BS6hp,1SQ5p!s,&Q3wQ3kQ6fp,3AmS!s+%!#@;~!#@;5vO2S6iO3S6j!{8+k!soA6j!#@;a!tB$lO2S6mQ1CQ6lQ!#@1BS6n!v6H5|!tZE5~!t6?o!#;~e!w%$5{!#I?&!y1$pO3S6qQ2[!vW,S6r!t|E!yx%5}!sm&s!vI$S6t!u:?uO<Q6]Q!|r$!{'+!|#&CO2S6v!{'&wQ6a!{++6`!t2&x!s4$v!{+&yO2!|N5H!|N1IQ5hQ!#P$0!{D$!#OT$5tQ5vQ5yQ6n!#EA$!~S?6yO1S6z!#DZ+!~B%6<!~'=I!#Cy3gQ!#CL/KQ5f!~=/!v3,3w!uj&{!~,'!}z%3w!#3s%|!}z,!sh'w!sh,6{Q3k!s^'f0!sR-!y[Fg01@]S6}!~$V\!}=&!yl%~!yl$!#K2&!}rB!zA$!~J+!}rG!yX,l!vK%70Q5}!ul&sQ6l!}qAQ6|Q6^Q3wO1S71O6!zX<BO2S72!t1&3!zX+!zM%72!wW%74!zM7K!xp1NQ5e!wt0!z2/!#H^4bku!#8z-!x\'!#HT+w!#HT$bku!s++CBK!#HT'bku!w\$e!s5+!#HT36BQ!#G%%bku!#G%6bkuQ6FO2Q6G!s4+!#48H!#Ah86X!#A-'6X!#?~BQ!#7H&!$=m&75!$6d%^O2S76!#?/$3BQ1Cf1!s;&7!#T%0!uR'p,5HbackO2!uZ/!#>N%6|Q!xp$!~aB74O1S78!#=xAM!#=x@N!y%1QQ5d!}w614Q1A!#5c$79!uq%:!~7&!sA&5O2S7;!~d/!#=[21;Q3wQ6{!#=[~!#=[2!$E&'7<!sVB^!#=B`1:O2S7=O2S7>Q1CQ7=!#=BD7?!uuH6k!#4&Em!#3_=!#=?c!#68%!#<~'7@!#<~G70!#<s$7A!#YJ=<!{T+!#5>2OO2S7B!z3&CQ74!#5>$73Q14Q7B!z1&D!#5>6Q!{;1RQ5c!#:v2!z~&fQ!zsE!#EP37?Q6oQ!#>}57C!#75-!tj9R!tj1SQ5b!#>Q41;!#>Q17?!#>QD7DO1S7E!#>QNS!#>Q3a!#>Q0ZQ5`!~n8!#x<$5XO2S7F!~p%G!~p+!sC&UO2S7H!v},p,3DSF!si-!uc$O2!sU$!#B>&!sb%!#jO/{!#_O%7IO1S7JO!$En%O2S7K!#X%5!{M3!#Vr'1Q6PO4S7L!#8dC!#?S[!#VB%!$c1%2S7MQ5u!#U4%T!#?`G!#K?17JO2O3S7NQ2[Q7M!#4N'S7O!$?qv!$?a$!u<&>!u<+P!u1'6!~^$Q!#;{+!vH]!uX'5X!uX%R!#N5+7MQ6iO3S7S!vQN7SQ6p!w1&!t02U!t0%!wG'O7!#W&J!s+$!#Vz6!{&%5x!#R<+f0!wr$S7Uf1!zZ%VQ2gQ6[f4O2S7W!{]+f2!|E&XQ14f3!#OM$7Y!#J~'7YQ5FO2!sP&!|R$ZO!$B5B!#W%-!#V~&1S!|Z$!$B3+6S7[!#6{-!s+$M!#7#;TO2S7\!t{&]!#7#2\!tj&^!#5;6Z!#3^0[Q5_!#7#3G!#7#&!#3$4!~5H!}}E!|1E!{0b!zr25zO3S7_!zrO_!zr+!z\o7VQ!z/+!y}+jO2S7`!y},!#Q}$Q!ysMQ!yT9!#;H0]!#;H/!y38[!y31!#|m'!#Ji,7HQ4bQ3|Q3|p,4C488!$6y&FQ3|!#i{-Q6DQ4bO1S7aO!$81%O8!#;pC^O1S7bQ4b!#G`>]!#G`@^O4eg01AAS7c!uB%O2O6!s$?g01AbS7d!sl-!$$F%7Q5lO3O4S7eeQ7eg01Bi!v>&!sH&^!s/'!s8+Z!$&D3!$&V'!$''&!$'H+!$'{'K!s\4!$,;'!$,h&!$-{&!sJ-7!wj'!$6l>O3S7ff0O4Q!uY07fO4S7geQ7gQ10Q!$=Q&!$:a$!$>l'EO1S7hQ2?O3O2S7i!$@_:!s]13tO1S7j!s]+k!$@a0S7l!sb:31!sZ+m!sZ%bits!sZ%n!t>=16Q3sO1S7oO1S7p!sj+q!sj$3ex!#k|$7r!si444O2S7s!tn&ol!$au$7t!t:>!{<$u!t2+vQ3xO3S7w!v,>!tj$x!sY+yQ3lO3S7z!t4>7O!v%,{Q3{O3S7|!sV=5VO1S7}!sY+~!|^$;!uD$80!s^=47O1S8!t9+8!$F0%FA!s`%!xR>1>Q3SO1O1S84!se+5Q3XQ55!sc%6Q1QO2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2p,3H14Q10Q7lQ8?!s5$3!s5$nQ8>!s5$5!s5$rQ8=!s5$2!s5$tQ8<p,3H26!s5$wQ8;p,2H!sR%zQ8:p,2H!sB%|Q89p,2H7Q10Q80Q88!s_$!sn$83Q87p,2H9!s4$6Q1Q!sC$5Q2?O4!s$7!v>,!|&$!#4R%4^Q4zO1S8@O2!|81!{q$!sL-{O1S8A!sL4m!sL1|O1S8B!sL4q!sL1}O1S8C!sL4s!sL1~O1S8D!sL4v!yG$!s<3y!sb$`!s<2{!sx05:O1S8EO2S8F!sO2~!sO+g01D7S8GQ5OQ56!y9$S8HO2S8I!tY3!zB$Q7\!s<25!tC,8H!sZ&1Q!#9S'!s$0S8JeQ8Jeg01E?Q4Z!~I%Cg01FGS8K!#p1$FgS8LO2S8Mg01GoS8NQ2AQ8LQ7hQ8@O4Q4CQ8MQ!s=,jQ8A!s=531Q8B!sT6pQ8C!s=543Q8D!sT6uQ5!sk7xQ51!s=5!~~'8E!sY6}Q8I!s=581Q5T!s=64Q8HO4Q2BQ8MO!#9=9S8OO3S8PeQ8PQ1!$bL'2!#8W$2S8QQ1C!$KO$1~O2S8RO2S8S!x&$!sQ+!#8K$2S8T!sS$!$Kq$1wO2S8UO2S8V!sU2bitsO2S8W!sU%bits!%,;$8XO2S8Y!sU&24!sF$!$LN$FO2S8ZO2S8[!tK3oldO2S8\!tK&old!tz&]O2S8^!sU/Q3kO2S8_Q1CQ3k!%:',6Q16Q7!$Z5$8`O1S8aO2S8bO2S8cO2S8d!sm1!uS$e!sm$wQ!sM%fO2S8g!u2'=Q1CQ1;!sB&hO2S8iQ2gQ30!u512FAO2S8j!w,%FAQ1oO2S8!tu$l!sQ13of!t2$m!v5%off!w'&nO2S8o!sS2bkuO2S8p!sS%bku!#dL$8qO2S8r!uD1!wB$s!uD$|Q38O2S8tO2S8u!#84%vO2S8!t9$!y&$yO2S8zO2S8{O2S8!sd$}O2S8~O2S90O2S91O!#6s$QQ8R!$=Cb!$%S<XO7S92!#Jn'!$A<K93!$r2'Q75f1O2S94!$AF895f0Q8R!{i$p,3HnxO3!#Ha-!uSy!${cQ3QO3S96!#ac&97!$-6,9!$@#IS98!$u?/Cf0!|U%99O2!#j}%!s5$:!vD7;f0Q8Q!vD<O4!x|$VQ91!s/$TQ8U!#dS%93Q!w&%U!#3@%p,5Hhave!w-~!w-R!$20+9<!vx/<!$~`ZwO2!vr+!%<W0!$y0+8T!v-@!vp&YQ90!s/$WQ8X!vB+!#QP+4CQ2CQ6H!$8_&L!$8h0!#c=%2S9=Q6MO3O3Q!$8Z0S9>!#`c+<!w+[!#^=?=!#`80!$vZ0!#ac9V!~R0!#TiMEi2T4__p!#Pq$T!vJ0!#mt$!$C@$9?!%40$gQ3Cf!#Y|%!$vi$S9@!#Th?E!s+$T!$3`$8X!$~,'!$hA$5H!s-%!#[d%!{H~!{HP!${U%|!%%c+9!wM/9A!{P[|O2S9B!{S+!s5$C!{V8!$z@&!#>^'!vR2!{e8[Q8~Q10Q24Q8Z!v_z!#f:E!$T6'9DQ2X!vW-!#:0J!#:,+1!$;3+!zF$E!${8$B!vR8!#bW+!%+|%!yfn!%/O,!yWL4F!yW+!unP36!y6%4F!#5c6Q!%/I1!xi%^Q8}!s/$\Q8]!#9B2]!#D7%p,5Hhold!v87Q98Q!#:V$\!sT@!t>&dQ8|!s/$_Q8c!z%c!$[,O!$Sr+9F!yeQ!%@J/3jO2S9GO2S9H!w'6!$[<19I!uZc!$YZI!$Uv$!$E[-8`!#9p$J!yaW!%;z$9GQ8bO!$Y8D!xJ&gQ8{!s/$eQ8f!xJ~!xJ5!$@%+9K!xJ_vO2S9LO2S9M!xJFN!xJ~!xJ/!$B,$!x7`L!x7PiQ8zQ10Q2=Q8hQ2n!u^~!u^/!$-I$!u^_2j!u^O30Q8yQ10!%CI$!#5S11JQ1Af:!#Km~!#KmQy!{J+OO7S9P!#?>+O!#?>ZIO2O2S9Q!#?>%I!#Gk91B!v&6!yB&lQ8x!s/$jQ8k!vb&5rQ5sf0Q8kp,2FAp,3HFAO3S9R!vk~!vkQ!$T\-lO!$T\,9SO7S9T!v{,S!v{[o!v{%U!v{&o!v{;C!#Wh+!vM2V!w66oQ8w!s/$mQ8n!zr31!%4n+25O!%b^%!$aN%4Hoff!{5:!u3'!$^b/!#L^,!$^H1qO2Q6N!#LV5!$-82!%Fb-!$]y%2!$]y%4O2S9WO4f4!$^N=4Q!$^DI!$;oV!%Fx,7oO2S9X!xr+Y!saA9XQ2RQ!$^i+!$]5Z!$]296O6S9ZQ!$^6w7O6!#T&1!#}JPi2U4__x4!s4$U!{a&B!#Ok4!#Oq&!$\A%f2O!#Oo$f5Q!$]#&6[f7!#LA$3Q!%k12!#O|9!#}f$U!|J%!s+$!#P0&m!%G#$!$\p/7!$\p19!|]6rQ8v!s/$pQ8q!#F~2q!$F11!#8Z~!#8Z+6W!wh-6W!#4,T76O2Q77!#X^8p!uJ?!v3&uQ1Q!s/$sQ8!$zUk[!%OT,>!$~S3!s+$!%/n6S9[!#L|'!v#;!#CJ%9[!${&2Q8seQ2ag01HOS9\g01I5!st%!#t[9!#t_'!#fS%g01I[S9]Q4ZQ4zO2S9^!zq$Q9^Q1~!{:&!#g%+!sO&{O2S9_!sO&_!#]?&!sO6|O2S9`!sO&`!#V8$!sO8}O2S9a!sO&a!#P0$!sO8~O2S9b!sO&b!tr=50O2S9c!sO&cQ8b!sO;9O2S9d!sO&d!sO>:O2S9!%yu%9e!sO>;O2S9f!sO&f!#?l%!sO7<O2S9g!sO&g!#<@%!sO7=O2S9h!sO&h!w7=5LO2S9i!sO&i!$i_%!sO7\O2S9j!sO&jQ38!#bJ$!#vL9O2O2S9keQ9keg01J_!wR$CQ8Kg01KhS9lQ2AO2S9mQ8NQ!s4$Q4zQ1~!#sv$!s=0{Q1w!s=6|Q1|O4S9n!s@4}Q4FO4S9o!s@4~!t0850Q8b!s=69!s=9:!s=9;Q1I!s=6<Q1o!s=6=!uK85LQ1^!s=6\Q38O4Q2BQ9mO1S9p!#vt8O3O3S9qO2S9reQ9r!#4X$eQ1Qeg01LGQ4ZQ9pO2S9seQ9sQ10g01MPS9t!$1[,8Ng01NXS9uQ2bQ5AQ52!%7v'9vQ4JO4S9wO4S9xQ2gQ!sb2Q!s]&G!sO&yO4S9z!sO>E!sO&{O4S9|!sO>J!sO&}O4S9~!sO>P!sO%:0O4S:1!sO>Y!sO&2O4S:3!sO>AQ8EQ!%;n&:4!s]&5O4S:6!uz@2cO4S:7O4S:8!uQ@!sO%9O4S::!sO=:4!sO&;O4S:<!#vD$:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2Q10!#U0'Q13Q3k!$qU$:E!$SE$:FO!$>N&:EQ5!sX$~O2Q1LQ1OQ1SQ1U!&'0%8aO2S:G!&&x+8!#7-%12!#P{0000S:H!&&m/8a!&%,3:I!&%,/!#Qe10S:J!&+P&HO2S:K!&+@,H!tF+!#Nh/!tF$L!&+50H!tF5M!&+50I!tF3N!tF&31O2S:O!tF,31!tF+38!tF3P!tF031!tF5Q!tF0!sh0!sF$RQ1nQ1pQ1qQ1rQ1]Q1_Q1`Q1aQ1WQ1YQ1fQ1hQ1iQ1jQ1V!x7'Q8_!&7W+:E!te1Q1}Q20Q21Q22Q1vQ1xQ1yQ1zg01O^!%Wu/:SQ8\Q2:Q3H!uN1TQ23Q28Q29Q2;Q2<Q2>!#F_3!#AH1!#L\-6P!%'n2!{&$U!#DDCH!#L7[!$G}$P!$HZ$:V!#Ai'!#J_A!t$Fs!sr35qO8S:WO!%m&C!%&;-!#NxpRQ!$TI+9Z!u^/!vIK!$S'+!xw$XO3S:Y!#Oh&:ZO8O8S:[!#M2N!#L|>9HQ1TQ!#uK&S:\!zh&7WQ2gQ6Yf6!#4>%2!$K{$55O!$Kc1S:]!|G-!#M+4!#L~+2l!$Rj/Q:Ef9!#Lr%!%zi$8!#GJ,!$bs$!$kS$!#J&$!%Z_$!%nF$!#vY$!#mO$!s\%!#M[$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@i2V!&3,'!su%Vi2W!s9+!t&%Wi2X!s9+!t7%Xi2Y!s9+!tD%Yi2Z!s9+!tQ%Zi2[!s9'7!#Il$[i2\!s9+!uO%\i2]!s9+!u\%]g01POS:^!#8c+_g01Q0S:`Q!$L}$1@Q12O3S:aO1S:b!s<&3kQ14Q!&##$:EO2Q3F!si,cO!%oC'S:dQ39!sA,eQ1N!#E7+:!#HC%:c!sE$!xS'S:fg01QIS:g!s`,hQ1C!t[&2S:i!sk$!s7$!sk%1!sk$2!sk/jg01R0S:k!sk,lQ:a!u8&:E!uN$!sS'mg01RVS:n!sS,o!sS-cQ3k!sS,pQ:E!s=&2AQ:^!&<F':qQ!vA+1;!vA,1A!vA%!sN+r!vA/sQ39!sA,t!vA1r!vA&r!vA2uQ:g!s[,vQ!v10r!v1&r!v12wQ:k!s[,x!uW,1A!v+0yQ:n!sN,z!v#-rQ1;!sN,{Q1A!s=&!v#$p!&JK':|!v$+!s;%!v%+X!v%$!sP-}!v&/~Q39!sB,;0!v'1}!v'&}!v'1;1Q:g!s\-2!v+1!$|n%:}!v+1;3Q:k!s\-4!v,-X!v,/;5Q:n!sO-6!v--}p,1S!sP,7Q1X!s>%!v/'!#<P,;8Q!|e+25!|e%;9O1!vE'!$>h%!vH$25Q45O2!%q2$!t,+:Q!&&;-O2S;;Q26Q3I!sG'<!v#$!sG/=Q1C!t<&2!v2&25!s}$Q11Q3G!v22>!v2$!sg/?Q;9!u'&45!v50@!v5$!sR/A!sR,3G!$A@&!sV+BQ45!sA%!ue$!#{a$Q!$AF$!#|c$11Q14fH!#E[+S;Cf!#}$%!#ZE&Q!$>j$!#]<$!sW%M!sW/Df!#]Y%!$8E$Q!$DJ$!$>6$!sU%R!sU/Ef!$>S%!$5+&Q!$DL$!$8`$!sW%W!sW/Ff!$8}%fPQ2aQ9\g01S<Q1!&Ss$O2Q1NeS;GO1S;H!zy+fK!zx$fK!sK&S;IfXQ!sL%J!sL,S!sL%S!sL+Kf`!sL&L!sL,[O2S;MQ1Cf[!sO+N!#H}/:GQ:HQ:IQ:JQ:KQ:LQ:MQ:NQ:OQ:PQ:QQ:R!#E50!#EM-!#E;-!#Dk8!#D?-!#=t$!#cx6!#j]7J!s;$`O2S;OQ!%JK&S]S;P!s1%TF!y8$}!$n4&;Q!sZ'_O2S;RO3!sp&9=g01Tg!s\%U!&D6'Q6MO3S;S!#Rq$!$922;T!#Ey:6!&3F/6O2S;Uf6!#F6+!#kX,!sO/!{\$V!sO/f2Q9WO4O4S;W!#kr~!tX$SO2S;!#kr';Y!#ia:8O6O7S;Z!#EYC!s=8g01V9!txVsQ6AQ2!#m1'6S;[!#ErH:V!s`$!#Er$!&@i'TO3S;\Q;XO3S;]!#{`,!#n/n9O6!uLB!w@$47O2S;^!#obQ!%Ol[!#o'<:O6S;_!#q,r;O6S;`!v#A7PQ2RQ!&F:'!#K>K!#K81D!&5L$[Q!$JL+;a!#qA$O8S;b!$onUUi2^4__x5!s4$^i2_4__x6!s4$_!#K`-i2`4__p!%95$`i2a4__p!#r-$a!#5-A!#73'!~`$c!#38$dQ:ag01V!#Kd%S;e!#;S%7`!#A7'f2O2f!yT$f!#;`&Q2gf9Q1Cf6f5O2O2Q;c!#Vc$f!%8G'!t>'!$<w%6O2f<!#sK$>!s_$Q1g!#9r$1Q14f6!#:N+!se%!s+5S;g!s;2!#se<^!s+$_!#Mq-!s+$`!s+$af0Q2}Q3E!v/&\O2S;hQ1CfqQ1@O2fqf\!#t=,1SfrfEfwp+01@p+01A!#NN/@S;i!xK$!#NQ~B212@!s+$!$#=$W!s+$X!s+$Yi2b2H!#M[$bi2c2H!t$%ci2d3H1!s3%di2e3H37!yA$ei2f3H3!yv%f!$H}$!&<t'10121!&<t&g1a!se$gi2h3H3!z^%hi2i3H3!z5%i!se=!s`'j3H3!zp%ji2k3H3!$JX$k!s`El3H3!&>8$li2m3H3!#]/$m!s`En2r!wJ%ni2o2q!s2%oi2p3H!w9&pi2q3H!wL&qi2r3H!w_&ri2s3H!w~&si2t3H!x9&ti2u2r!xQ%ui2v2q!s2%vi2w3H!xj&wi2x3H2!tY%xi2y3H1!tA%y!s+$di2z3H1!t:%zi2{2r!sR%{i2|2q!s2%|i2}3H1!yF%}i2~3H1!t,%~i303H1!sM$3!sS%ci312H!t~$31i321r!s1$!uk%Ni332H!u6$33i342H!s>$34i352H!sz$3!z[%b!s+$M!#vC$!#L-$67!}Y'Q6!}Z-O2eg01W:S;jQ4ZQ9vO2eQ2bp-0g01X?S;k!#g+%9wO3g01X\S;l!#gL+g01Y`S;m!sK-S;nO4Q!su%;nO2n!&DA&20101eQ9xeQ10Q9zQ:D!%&r/2gQ75Q!%NY%~O2S;oO2S;p!y?$RQ!$ED$;oQ!$Bk~!$Bk/!%MZ$!#8j,q!$:jS!w6$9G!%/w%!uK$r!#5L3!%tx3;sO4!%$f'!x0,!%M?,!&>S$;te!w/&5G!w~+Q!wy,yO3Q!wt/Q!wo,yO3S;u!wo,u!wo6z!wo%|Q:C!#l6+6g!tT&e!#kp4!#IqG!#h4O!%_t$Q8e!#h4+6d!#h4HQ:SQ!#gfV!#gD~!#gD'6iO3S;v!#fP2!#fK/!#c|mMQ!#cp'!#cE[6d!#cE~!#cE<!s+$!#;r5!s+$Z!s+$!%25$\!s+$]Q:^!%fD';w!#^R+3w!#[O+6d!#am%!sN'x!#X8-yQ39!sA,z!#[M/;xO2Q1CQ;x!#[M1{Q:g!s[,|!#[L/!s[%1!s[$!#X@/}Q:k!s[,~!#Zz+6d!#X<-<0Q:n!sN+<1!sN,;xQ3w!sN,2Q6d!s=&2AQ:qQ:sQ:tQ:uQ:vQ:wQ:xQ:yQ:zQ!#^|2|Q:~Q;0Q;1Q;2Q;3Q;4Q;5Q;6Q!#\E1;8Q;:Q;;Q;<Q;=Q;>Q;?Q;@Q;AQ!#YZE!#YHA!#Y6?!#X|A!#Xj+Q;HQ;IQ;JQ;KQ;LQ!#WF~!#WF_!#Uh,!#T^D!#SGZQ!#RWJ;vQ6AQ!#R;6!#LwX!s+$^!s+$!#Lg/!s+$`!s+$!#LWB;dQ!#L5+YQ!#K|,!#J`lQ!#Ij~!#IjF!s+$!#C7$c!s+$d!v:$e!s+$f!#GFB!sL$h!s+$i!sRHj!s+$k!sRHl!s+$!#HrC!s+$n!s+$o!s+$!&wc$q!s+$r!s+$s!s+$!&uo$u!s+$v!s+$w!s+$x!s+$!#Gz%!s+$z!s+${!s+$|!s+$}!s+$~p!#GR,!s2$!#Fu$!#GG%!s2$!#GG$!#Gj$!#G5<y!#@U%w!#G,&!#B$&E!#B$6{!#B$<{O3S<3!#B$'<3!#B$5|!#B$$~Q:B!%W3/!#Fq+{!#DL$<4O2S<!#N[$!#Fq$eQ<4Q!$]:~!$]:0~!#Fq0<6!#FqYL!#Fq,<7!#FqD<8O4!%O/'!wl+!%Nq-!#Fq$<9!wo+J!wo7}!wo=}O3S<:!wo,:!wo6~!wo$:1Q:A!#Fq+7;!tT&9!#Fq$!wQa!%'%,:Z!v|P94!t_&!&@x$!$$%0!$J<-!$^3$<O!$LWn!$]?,;a!u,Q!$3;$!u&$!#[a3!u,0B!u,6!}k/7D!wO&C!}k3P!xz6:0!xz<:0O3S<;!xz,;!xz5:1!xz%3Q:@!xz-H!tQ&F!xzg!$j=P!%Sh+!$j:\5U!yL9Q!$`co!$__,!#fF@R!#3u/!ymQU!ym,X!ym<Q!$_d3!yd,^!x9&]!yd3Y!yd72!yd=2O3S<<!yd,<!yd63!yd%6Q:?!#8Q%1;!#8Q/14Q1;!%{\$<=!#67%>O2S<?!#8\+2=Q<>!$l8~!$l81!#jN$^!&#f$<@!#8j1A!#8jX2j!#8j-B!#8jECO4!v=&12O2S<DQ6^!&pM$<E!#8}-14Q8F!sJ&!$DG+8F!t>,O2S<G!xV':4!xV75!xV=5O3S<H!xV,H!xV66!xV%8Q:>!#]t2;p!ty,!xV%IQ!tO$g01Z=S<J!tC'3Xf0O1g01[=Q4:Q5!uJ%O1S<KO4Q2cO3O2S<LO2!y0-g!#^\$!$&G$!t#'Q!sz-l!%|V$2cO3S<M!#4i&!yWZ!#r09VQ2vO7S<N!yv,!sP99FQ;q!~OE!vW&2hQ2zO2S<OQ2gQ9HQ;r!~J1!%w@$!#W=$2S<P!#4y/10Q<IQ<M!$^@l6p!#ZW'!$]`9<I!&Y\1<Qg01[]S<R!wW+kQ3rQ9IQ;s!th%g01\lg01]WS<S!&b5'3!$5f%!%L9&!yO%Tg01^1S<U!$Sr%<SQ6DQ11g01^V!sb+!%Xm'!&R6$!'0n&Q3rQ5F!s<&!sv%VO<!v7a!%1r$!v7FT!v7'S<W!&sk%HS<XQ3[!|'&3k!&t8$f0O2S<Y!#Ye$<YQ!&Av$6EO2S<!%fq$,3W96f1g01_8S<!sf41O2S<\O2S<]!si$\Q<ZO2S<^!|2&!s<'6f!~v%_g01__S<`Q<]Q<^!sG,!tH%2Af0i361xpB0136Q5FO1S<aO2S<bO2g01`HS<cQ<]O1Q<U!yC$AQ1C!s^$!sY&!s4$!wu$cQ1C!#Mm$O1i371y!sH$7!sN%S<d!t|$\!wi&!u;%eQ<ZQ<bg01`fS<!&T~$!s%114!t;/!s19!sJ$!s%$a!$-=$aL!s7%g01aoQ14!td&4O2i381m!s]$8!}D$LS<g!v|$!&Xw&3kO2Q6EQ<ag01bS!zI&!s%%6DQ6D!tR:9l!sg&6Df0O1!#4u$36!zU&<VO<S<hOBO<O6f0O4Q<_!#h4~!#gdS!w:-!$PI@!'=Y:<i!$0kv5{Q!%|P-S<j!#BZAMQ2RQ6!'Dx&O!%DVN!tn:!tAI!$&d1!&%`+k!$mA%<kO2!&g/+!%sTd!~v%5}f!$XP$f1Q6sO2O2!$Nt%!#Dt$2Q3jO2!&S6$Cf3!s9%!tX$!%zYT!#4/%!&'o%fH!%z^+<l!#8d,!#jS~!#jSKi393Hx!#yz$9O2i3:2H!#59$:!}M%O8O4!#t=0;t!#?J96bQ!#@0,O2e!#B#05GO4!#BN47!#BN<7O3S<m!#BN+m!#BN58!#BN$:Q:=!#YQ2<5Q!#A[4eQ<4!#A[<x!#A[-n!#A[`!#A<EKQ<6!#A<H!#A1%MQ<!&B/1Q!#@|8nQ<QQ!#?S,wQ3rQ9NQ<8Q!#<[/wQ!#<Q1w!#<Q%o!#<Q$5W7148f1Q<!sY/\O2S<p!#<D&oO2S<q!vs&!s<'6{!#<D$rQ<`Q<pQ<q!sB,!t6%!#<&$sO2Q<cQ<p!#;}?!#;X'<eQ<oQ<sQ!#;H^<g!v/$w!#:f&w!#:f&Q!#9n0r!#9n~!#9nm!#9Gx6j!#9G1t!#9GG~!#9Gnt!#9G_!s%$5n!%#l,<u!#9Qv6l!#9Q+70!#9Q6v!#9Q4u!#9QLQ!#9,~!#9,Xp!#8~%!#8x6!#fD+<9!#6g978!#8x@J!#8x69!#8x<9O3S<v!#8x+v!#8x5:!#8x$<Q1Q!#Yx2<?!#8x42=Q<>!#8x<{!#8x-w!#8x~!{U$_Q<A!#8xN2kQ<B!#8xGw!#8x01;Q3rQ2nQ<C!#8x/1;!#8x11;!#8x%x!#8x$2W!#8u/1;!#8u%y!#8u&xO2S<z!vp&!s<+=!#8u${Q<`Q<yQ<z!sB,!t3%!#8u$|!#8u%y!#8uLxQ<|!#8ub1;!y;$!#SF$;!#8u9{!#8u~!#8u~!#8ug2^!#8u1}!#7ZF<@!#8un}!#8uU7p!#8Yv7=!#8Y+14Q7=!#YW%~!#8d51:!#8d3!tc$!#8d~!#8d~!#8d?<DQ!#f'&<G!#6S:XQ<FO1S=0!#8l?:4!#8l6;!#8l<;O3S=1!#8l'=1!#8l5<e!%>L9g01c8!s}-4CQ8K!t$%O2S=2Q9wQ4CQ=2Q9y!s/'{!s/'}!s/&:0!s/'2!s/'5!s/'7!s/'9!s/';Q2BQ=2!&,=8S=3O4S=4eQ=4Q4SQ8K!s%$LQ2AO2S=5Q9lO2S=6Q=6Q8KQ!s7$p-0f0!sM+p-0f1g01dAS=7!'S^%8NQ3[Q9lQ!&|>,f1O!'fX$1f!#[W%;1si3<1kn200113700012113;13<!s:%2g!s:'712L!|5$gS=8Q8N!tX%Q8N!tS%!%6_$O4!&ZL+S=!uw%6!sS71Q12O4Q3rO4S=:!sN&!s/+!sW6C!t+4;!sS=B!t+/<!t+'<!sW=O!t+4=!sS=TQ5UO4Q4bO4S=>!sN<8E!tT/?!xr$6O1S=@O3S=AO3S=BO3S=CO3S=DO3S=EO3S=FO3S=GO3S=Hg01eFS=I!xB&14Q1X!%%N$=JQ15Q5oO1S=KQ:F!#gI'6D!u;+1S=Lp,3Rsh!#;7%=LO2S=!#jVg!'r0%?!#gEB!#i_,!#h}'!#jh1=N!$?UM:_Q:dQ:eQ:fQ:hQ:jQ:lQ:mQ:oQ!${P2!$@{K!$@Q`!#8N'H!w`&OQ14f!%-=%=P!#td'=P!wF$!s1$OQ=K!#8f$S=Q!$A8?!t++M!sw&RQ14fF!s3&S!t+,S!t+,R!t+-T!$Aw=!t&+R!su&UQ14fK!s3&V!t&,V!t&,U!t&-W!$B^?!t++W!sw&XQ14fP!s3&!&[d+=Y!t+,X!t+-Z!$CE~!$CE6!#Bk,!#C'-!$CE3Q!#EV4!s%%!$se8bO2!s71aO2S=[!s:&!$t#&Q;P!s+$QQ6KO3Q!$s:&!$s<&!t%9c!t%+!sd+=[!$tC';R!%`u+!sv3!~Z&!#9u$\!#if7!s+%;V!'?c'8O2S=]O4f2!sB'Uf8!$tC79Wf8!$tH/7O2!sQ/S=^O4O4S=_!#F>Y!%`WH!%;#'O7S=`!#ElB!s=:!$GTJ!#Ec$3=Q5zO3!$s857MO3S=aQ9XO3S=bO!$/G+!teB!$w=a1cO2S=c!#7N'!s^?=c!vU4d!vU~!vO&!vJ+;\Q=c!'UG/!v9X;_!tAA;!y3%!v<%9O2S=e!#L%K!s=;!wTLbO2S=f!wT+!ypHQQ2RQ!ts,!yIx!#=f$!th,;`!tm/!swV:Y!$]v,MQ:!{]$g!zEH!s[%=gQ3?!&od-:Y!#OO%=K!#OO3S=h!$wK%=i!$QRbi3=4__x!#}R$=i3>4__x8!s4$>!#P5%B!%j7:!s%/!#;F$2!%j'&7!%/E&=j!$Q{+14f4Q3j!#;E$!$w9$3O2f!zT$k!$w9,!sq&8O2S=lQ1Cf8!%1W&!sq'f6!si,4O2f:!$]W+Q2gf<Q1Cf9f!%^,$!si$Q1!sK$!t11!$wy%9O2f?!%6a%1Q14f7!#=M%mQ14f8!s3&n!#=Z+n!$,c,14Q=m!#=_'!#RW1!s+2S=o!#RxE!$Tf33=!s+$>!#S>$!s+$!%mG%;hfj!$x34kfrfFfp!$x9&Ap+01B!#wk&AS=p!#Eg,!$UH~!$UH~!$UH~!$UH~!$UH~!$UH4:Q!#S$4!'b?-O2S=qeQ!s&'4SQ=6Q=8Q=:Q=G!$=V/!#Sp6!+9f$rO4!#hI&S=rQ!#N}&p!'F\&kQ3rQ6Ep,2Rs!$/_&EO2S=!$8F%Q<!y4%HS=t!#hTH!#7F85|Q6rO!'7_H5~Q6t!}d$!'fj<!#~p&!v`6!'S\$O2S=ueQ!s&&S=v!v^1FQ!s80;Q=E!v;+Q=JQ=KQ6g!#R#'!#Qr'=MQ!#P1O;wQ;yQ;zQ;{Q;|Q;}Q;~Q<0Q<1Q!$j-[!#P1`!#OJA!#Nc?!#M|A!#M=~!#M=y!#K6,!#IwD!#I-~!#I-06i!#I-$!#Hj6!#?;dpB013=p!#?'R!#>j4vO2Q!#>Y,!#<-lQ!#;L~!#;L~!#;L~!#;L~!#;L~!#;LVz!#;L0weQ!s&'!#7Z+<Q=!%0r'wQ!#:{6w!#:{-=sQ!#:a`6kQ7@!#:aI6mQ7A!#:aB!$$Y%!uu5!'PE%O2S=xeQ!s&&S=y!us1CQ!s80=Q=B!#:a27;!#:ad!#cB~!#cB4=PQ14f:!#IL%z!#IL+z!#`$+P!#IG'!#c5E=SQ14f?!sw&{!sw,{!sw,S!sw0!#c$?=VQ14fD!su&|!su,|!su,V!su0!#bsA=YQ14fI!sw&}!sw,}!sw,Y!sw0!#<O3!#<I~!#<Ig!#`Y:!%U1,=^!%U_3;U!&BV/!#`T&=]!#`x0O!&BXC!#\#~!#=N02]!#_V-=a!#\2hY!#\2Gs!#\#b!#^eP!%V#d!#^ZC^!#\Z0!uN,!#YW&!#A?~!#A?N1:!#A?z!#VG%Mfbfif[!#VG0cfjfFfhfEfofxfy!#VA'!#9],!#Ap~!#ApG012k!#@D$!#@jGm!s+$p!sRHq!s+$r!sRH!+6#$t!#AjG!#A@~!#A@T!'[x-O2S=~eQ!s&'!#>9+>Q=A!#A4,2FAQ7J!'Hu%7ap,2Rf!#U2%7aO2!#|al2!~b'!#|aG:!&Fx3!#Bk]!#76@T!$z0/!#7cF7T!#7c$2[Q7N!#3x,!#CrE!'h6+5UO2S>!+&1+>!'hI$Q7!$zv&!#D;%2FA!#D<3!xi6!'Lq$O2S>1eQ!s&'!xd,?Q=@!$DZ+!#F~5!$Ad$!#F~k!'klB!$w%$!'klR7>Q11Q<~Q!+C#E!$7M&!vJ5=0!#GX&>2eQ!s&'7c!vJ%!'Oa6g01fQS>3!sp&!$6:$=6Q=9Q=HO3S>4O3S>5eQ>5!|J$D!$/V$>6Q>4O2Q2eQ>6g01gWQ3cg01h^S>7Q4}Q2cQ4CQ2bQ4J!s/62BQ2b!$69&S>8Q4CQ62Q8LO1g01j8S>9!+Ct'1S>:!sF-Q>9Q5>O1!s90!sG4M!sGC]O1Q2B!s9'!$7l0S>;g01k=Q3VQ8OQ9qg01lIQ2AQ4VO2Q=3O5S><O7S>=Q!v>%>dQ>>g01lip,2fxQ3cQ!u}%>8Q>;!sk%Q=3!'BX$VQ4WQ4XQ4YQ3VQ3Y!$<E$eg01n4Q56Q3fO1S>?Q4CQ8LQ4^!#L#$!s4%8E!s=-p!s=+4^Q3q!s40r!s4+5B!s/'!sF-4a!sT/4b!sT,T!s=-d!tF,GQ5]!tk$~O1O2S>@!s?'C!s/'A!s/'!sA+B!sc-CQ8H!$%k$!t&&k!tO0l!s4'g01o=S>AQ1\g020EQ8BQ8CO2!sb'g021Mg022US>BQ8DQ8CO3!t6'H!sx-!v;04!v;04r!s40s!u\,@!uC34^Q4v!sT0w!sT,I!s=-y!yf%!yc$3!s$aS>CQ4Cg023AS>Dg024GS>E!&I_%3rQ>!'H]%>DQ>E!+^G+8GQ!vU$Q5MO2!vR%!sM/1!sM,5>g025MQ8Dg026Ug027]g028eS>F!xR$!%{d%1S>G!v~%>!+v`$2O4Q2BQ>D!}q,HQ3nQ5\!v3%!&S:2!+eXR!s%~!s%?7I!&]\/>!s50!s$7S>JO1S>K!sNEL!s;7M!s,%N!s<1O!&V_85Q!t;%P!sE+!&VV'!&VE7!sn750!sn$LO1S>Q!&VM7!s=8:!s=9;!ss$MO1!&VR85Q!uP$!&VW6!u;-8!&VW-5Q!vj$!&V\615Q!wV$!sB43o!ua8!#[-&!sB8p!s=9q!s=9r!s=84_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9!xV94!x:94!x:94!x::s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=%!&^~>!s$c!tB$uQ9v!s/&5G!s/'E!s/'J!s/'P!s/'Y!s/&:4!s\4J!sA,2BQ9u!#8c+R!tG5!$T=$9uO2S>S!un$u!t-&5G!v,%!s=3J!s=6P!sT9P!sT9J!sT9E!s=%2BQ>S!#=D0Q>R!tz&=6Q8LO2S>TQ8N!s4%Q=>Q5]!sv&!s=/=!+ru+!sB4<Q5M!s=6;!sY>:Q5>!s=6!#G7+!u1%!'oN29S>UQ7f!#I>%2aQ8Kg029QS>VQ2D!'o~$2S>WQ8NQ!s9,Q!s[$O4S>X!#ID%Wg02:Z!#F@+2c!#FC%><Q!'pn&8Q>XO3dQ2dQ2aQ3[Q3YO2f6f5f4f3f2Q6>Q>6Q>4!s+$!#Jy+f0O3i3?1lpB013?f1Q>=f0O6ON!,+y-g02;[S>YQ4Zg02<`Q>UO1S>!sd$Q2gQ!,1p&Q!,1k$2=dg02>lQ8Og02@4O2Q>Z!#D^$JO3S>[Q4!'8/,32!t0%A7!$[t,>UO4S>\!,-B<!#Hq&O5S>]!,;-0!'fN%2B;!tv$O2O1S>^g02C=S>_!'eD$Mg02DD!sF%3S>`!,-u%!#B1$S>ai3@1R!v2$@S>bO2!v+&>b!,00;!,/p-Q4O!,/q7S>cO2S>df0!ss$!sj$!vt$Q>Zf1!vj+>[Q!'o9&!,D5$Q4L!#`P&!vP+Q!v<2!u|-1Q>^Q!uJ0Q!tB$!t9+3!t986!t9V4!t95!t#57!t#V5!t#2!u8%!t#29!t#V8!t#3!sT@9!sT0!ve&!sT<<!sT1!sL:=Q3gQ!,B326]O1!,?9'!'&`$g02E!&M$&g02Eeg02FCQ>F!#J+&!'y0%3!&Fz+O2S>e!s,%f!,@<$6|O1S>gQ!,@L&<DO1S>hQ40O3S>i!ty&S>j!$qx'!u+=!'oE&>?O2O1Q!|Z+Q>HO3!ukB>Q3gQ!t>+!wu%ef0O1Q>jQ3^Q2AQ6]Q2A!sf;?!vS6!se%fO3Q!uW'!uO&!t4+012Rf0Q3k!$6Q$!tj?!t&1l!s~$S>k!t%:!u%'|!u%>@!s},>k!$:U'!tu?w!+N>%!uyD>kQ3x!sr$S>l!ti9<D!ti>A!sq&>!$<='!t^71;!#]k$!uVB>lQ3{!yg&m!tS+ZQ3]Q6>!#:%$!s+$!sl-!si&p,1Rf0!#7p'!t$+C!yC$m!t^/Pf1Q3Wf0!t]2!#6t,B!s[0Q4PQ4Q!tO'g!tO3!s^-Ef0!t:64O!t:?DQ4O!t:-!w8%>e!w83!sX-FQ4O!yz4!~N1f0O2O2O3!xI'!vt'!y=4Gg02GJ!'UF'3ext!%VTu9DQ33O7S>n!$QXB!+qYI!%3+$\!'YT+!%W-J9EQ35O2S>oQ!+X6-\O!%e%1f0!'\802S>!$6k-G!vCv5qQ97O7S>q!vC+>q!uMJ75Q99!#9w$3BQ9:!uC5!'Zo02!uB/S>rO4!z_=E!#?i/g02HnQ3aQ>cfFQ10!zc@!,Qd4Q42fFQ44O2Q46O3S>s!sA39O2Q4<O3S>t!sA3!,P31S>u!sH3!,Ox3S>vQ4AQ!,N--H!#>$52NS>wO2S>xO2S>yO2S>zO2f0Q10Q>sQ>zg02IHS>{!t9+!+2:$43!,Lz&`Q43O2dO3S>|Q4AeS>}O2S>!++D-2IfS?0Q>CQ>}!}U$1Q3Xg02JjQ>B!}90O3S?1O1S?2fBQ>}O1!#HW%?2O2O6!uA&>~Q?2O3!#4F%?2Q3!#@]%f0!vz$!#4-$!#pJ%!$3^$!s_%!#7M&!sJ'R!t+&46O2Q?1g02L0!~p1>r!{V_!~TH9!%5rI!}o+9C!%5r1!}W1!{8$42fG!z'$f0O6i3A1QpB213A!xE$tQ>yQ!x@58!x@-8!x@%?3!x@$?4O2S?!+0j,!x;%?4!x;+Q3yQ1\Q4;O2S?6O1S?7fBQ?4!x/,7!x/-?5Q?7!x/,7!x/0<!x/'g02M!$=U$[!t0$XQ?6Q4!%5$&3[!$&l%3XO2!xZ'!%;Z$eQ2Af0Q4;O!,2E4!%XG;;!%X5/?8!#{oGg02M[!#7D%7MO3S?9Q6AQ?9!#|#A!xD%!s+$I!te'!&lX$:f0f1O2S?:Q?:!}_$!$,3'!#7@,!'o~%!#7=-?6g02N>!uz$!%po-AQ!'w_,!uM/!$egl7MQ!'w_/9!'w_E!$fw\!%7T'!'xo1!$#/VP!s}$}!#hY$?;O2Q2[!x+/!sc??9!#=#+>P!#=#/!$3}M!%7--gQ9?Q9BO2Q3DQ!$>=$?;Q4:f!,-Y$?<O2Q1CQ?<!t>%!%6g@!'rt1!'yk65!#3=/2O6O8!#3?%9!#3?$!#3:,uQ>x!#3:5=!#3:,=!#3:%=!#3:$>O2S??!#3:3>!#3:'!#:m%fBQ?>!#3-'!#;++2S?@!#38+?!+Jr/!#Eh%!s8'!#3F-!sM-!#8V%?@!uL&>!uL4vQ>w!uL6?!uL-?!uL&A!uL%BO2S?C!uL4B!uL-!#<q%fBQ?B!uN0!#=2&2S?D!uP,C!,fH1!uR,!s:&!uT3!sQ+!uV'D!uV&@!uV04AQ4Kf@f1g02OJf1Q4!,f$$!,fk&!,fU54!s/'!,f^-!,fM/Q4IQ2df0O5O2i3B2HqpB013B!tY$N!%9q-i3C3Hms!t[$C!s+,2M!s29!s+'i3D4__r!$5t$!|7$3Ci3E4Hinv!s4$E!$7L&11!$7L4012Mi3F3Hfr!sS$F!sSEG2H!#]:$G!sRC!s+$O!$8s'!sL-136000i3H1e!u-$Hi3I5Hacc!uu%Ii3J4Hac!uK%Ji3K4Hsok!s4$Ki3L3Hfb!s3$Li3M3Hv!s3%Mi3N5Hpin!sk%Ni3O4Hsc0!s4$Oi3P3Hs!sx%PQ3g!xg'2MQ3Y!s3/!,hZFXg02PUO1!#PS40!sC%QnO1g02SG!#FT60Q>|!#FT%!s>2?3!#FQ%!s>3=!,o[??A!,oE3!#dK/!z[&!}c&D!}c-D!,k[$!sF0F!sF-F!sF/?!s/+=!s/'A!s/&>|!{^2!#eM%!#eJ/!,nV+!#by&O2ei3Q2Hm!w]$Qi3R2P!wv%Ri3S3P15!s3$Si3T2B8!s2$To").
Qed.
End Tail.
End FXG.
