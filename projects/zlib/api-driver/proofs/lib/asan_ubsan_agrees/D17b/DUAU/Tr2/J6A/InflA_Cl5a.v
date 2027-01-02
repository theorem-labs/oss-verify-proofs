                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                              
                                                                                          
                                                                                                                 
                                                                                                                  
                                                                                                             
                                                                                                                    
                                                                                                                     
                                                                                                            
                                                            
                                                                                                           
                                                                                                     
                                                                                                                     
                                                                                                                    
                                                                                                                      
                                                                                                        
                                              
                                                                                                                     
                                                                                                                      
                                                                                                                   
                                                                                                                   
                                                                           
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Cl4a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_Cl5a () := KReplay.lz_vm "#$X0C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01I!sD+4Init5Logic3and00!s{>e!s{@2!sD=8positive!sKI3C;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr27LayoutA8amem_rng!tKG1!uw<=mod_pos_bound!sM<3pow!sC<>pow!sj$nonneg!wN84True!wO>:pow!sf&C4!sJ&9micromega9SatDivModCZ_div!sP&!sW'!u+<div!stCmod!stJ6moduloK!uU72eq!z?49Datatypes:comparison!uy>7!sL%eK!sm;4list01I!uH5:ZM!s1';!s|%!yw$00I!srA0K!sr56VarMap1t!uG/!|%60I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205!spE7!#4K=N!#3~-!ul81!vS<8B!uE&C!yb@CZ!sT$Checker_sou!w0?bool00K!sFA!#7L82eq!xQ8!tZ-=!tZ0C!z:<4findC!t376eq_ind!{Y@2!zuF8!sJF5!sJF3!xnE!xP=6option02!ua88!ua%_rC9!#9kY2E1:SymEx2Expr4zaluK4ELinuxProcessSemantics5Riscv5Instr5aluop07!tF\3J6S7InflMem>zalu_srl_small!x#@3!}&I3C<!#<tg3J6A:InflA_Cl3a;icl!tw$mod!#8n73and!#<t=7div_pos!sG<;le_lt_tran!sK=Bdiv_le_upper!#=g$!#9BA!{U7!#9B:2!w$D5Psatz06!sOK5!sOK!{m=3nat!sEC1!t5K7!v+N1!~?F!#8yE5!#@J<mul!}t_6MemRel4cell!{[kD6A6Segs6a8s6a_seg!zK=3ad!#D}=sub!}@n;!}@%Tab1aBia_shadow_of_range!wME!#71E4!#I6jS!tk$A3SHB!syr9!un+!x_n9!t'%Sym=!vu,div!t1j4J6BA7IbLib6a9cell_neg8!yP=opp!wsE6!#8\H1!#Ob?3!#<'i6szwrap!~'`SymAux>!sp%32!#;W$!vC<9mod!#;z&!uW'5Lists7ListDef6Forall02I!tdbEx28sidecond00C!stgc_denot!sr_9!sr%Tac3mkEC!#8m;app!t5i6NoVals!ssi2F0!usjF0'K!xOo1!#D2F;branch_!sX$6K!#EXie!#Mp$!sto2!uDT2!vlp5!uDp;!stp9!stp<!stp3!wLp!stg6region!z^r:!#SRA2!#:?i2e!#S783not!#FeE7!#U%75False!#8aa!#FB$<cell_read_at!#`,<of_nat!#Up5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#T]8!t_%fl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#Mq?0!#Zl9x00I45stdpp9bitvector;definitions2bv!#b{=!#X'&0C8!ySZ8PropExec3rdn!|5kzw!#Z,C1C!#9I9?!s<26BvBase=bytes_le_to_Z!#Q6M3!w@9or00!#Isw<sh_apart_!#Nym!t006sh0_rd!#T[J4!#I|=3Pol!#TPG6!#Z0<add_0_r!#l\9x!xXUZ_to_le_!x`$!{?e@!yP+!t#&!#IaB1!#Hke9scs!#Hln=!tj%_o!#76$!v3d4getrK!#4$C1!xD8!#tQ$1!uPi7pins_ok!#jM<prod00I!#>on!#kC=!t<$1!#5`jvv!vDi8vb_go!#MOk8f!sup7rg!su$I!#DOl!#S$f7flat_ok!#R5<snd!t6f6sok!t5@fst!#5[J>Riscv!sE+8store_ok!woi>symex_!s{'!#;a2Peano2l!$#e54Znat5Nat2Z6inj_leC!#3C?;bv_unsigned!#AuA7!#E?%!#F-<to_na!#6Gi8!zi&!{`]4LibA5ExecF6acc_in!sqg<rng_acc_litZ!#oe@mo!#gV<=mod_neg!$,|15!#FW$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#BQM!#?XC2!sGC!#b0_7!x[%F7accs!|Ib!sr'8run_accs!#Rbe3cfg01C=!yK[!#v^<5a3FXG5icl_F!#72e5aview0!#_Ji4RVal!sqi;entry_state!#6t;6length!xlg<symexF!$'^$!#s&t7s6a_rom!yrf9sym!v6%!#YYq4!stp@!#>hfs!xt$00K!srm1I!wIp!#@Sf3runC!#eU?7Prelude5bvm!#pLdEx27reg!#67b!vw+_reg!#E=i6reg!#<]^!#F20changed!stjsr_pins!vQf5sr_i!#Emginv_ok!{9\!#@+,7mstepsF!#\Wf4mkst!uUf4s_pc!snf9mem!#TYd!x'+_log!vC\7CatExec6wbytes!$DE=N00!#HP@5bv_eq!sJA4BvWf!#?o|:icl_addneg!$<';!$6g$!#3ofr_get!$9lv4a7icl_B1!#^C<8ltb_spec!#Wl;8BoolSpec!$K^=3ltb!u7w1a5icl_H!t&~E!#xpS5!z6}6icl_FE".
Local Open Scope Z_scope.
                                                                                                                    
                                                           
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
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
                                                           
Lemma icl_addneg : forall a p, a + Z.neg p = a - Z.pos p.
Proof. intros a p. lia. Qed.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?icl_addneg in Hms; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.

                                                                                     
Definition icl_F : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1cbc)).
Definition icl_FL : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1cdc)).
Definition icl_FE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1d30)).
Definition icl_X16 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x475c)).
Definition icl_BF : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x463c)).

                                                                   
Lemma icl_land3 : forall a, 0 <= a -> Z.land a 3 = a mod 4.
Proof. intros a Ha. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma icl_land7 : forall a, 0 <= a -> Z.land a 7 = a mod 8.
Proof. intros a Ha. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma icl_land127 : forall a, 0 <= a -> Z.land a 127 = a mod 128.
Proof. intros a Ha. change 127 with (Z.ones 7). rewrite Z.land_ones by lia. reflexivity. Qed.

                                                                          
Section Ent.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA x v : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis Hv : 0 <= v < 2 ^ 64.
  Hypothesis C536 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 536) 8 x.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.

  Local Ltac ent B st :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [B] []) 10%nat (@nil bool) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat)]
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat)] [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^64)]
      NoRegions [FA; v; x] NoVals F0 F0' RNG st R' HR Hfr Hms;
    try symexF_acc; try side;
    lazymatch goal with
    | |- exists (_ : bvmap 5 word), _ =>
        exists R'; split; [symex_pc_lit; exact Hms|];
        split; [rg HR (28%bv : reg) ltac:(reflexivity)|]; split; [rg HR (29%bv : reg) ltac:(reflexivity)|];
        fr_done Hfr
    | |- ?G => idtac "LEFT-ENT" G
    end.

  Lemma icl_r16_ent :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl3a.icl_R16) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B16) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof. unfold icl_R16, icl_B16. ent icl_B16 (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1c08))) Mb s6a_rom). Qed.
  Lemma icl_r17_ent :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl3a.icl_R17) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B17) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof. unfold icl_R17, icl_B17. ent icl_B17 (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1bd4))) Mb s6a_rom). Qed.
  Lemma icl_r18_ent :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl3a.icl_R18) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B18) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw v /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof. unfold icl_R18, icl_B18. ent icl_B18 (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1c88))) Mb s6a_rom). Qed.
End Ent.

                                                                                                             
                    
Section Body.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S hold bits cb sh i lv : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cb.
  Hypothesis H20 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sh.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H29 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hcb : 0 <= cb.
  Hypothesis Hsh : 0 <= sh < 2 ^ 24.
  Hypothesis Hshm : sh mod 2 ^ 6 = cb.
  Hypothesis Hi : 0 <= i <= 316.
  Hypothesis Hlv : 0 <= lv < 65536.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
                                                                                                   
  Hypothesis C456 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 456) 8 (- (S + 168) - 1).
  Hypothesis C472 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 472) 8 (S + 168).
  Hypothesis Clv : 0 < i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (S + 168 + (i - 1) * 2 ^ 1) 2 lv.
  Hypothesis W320 : forall y : word, FA + 320 <= bv_unsigned y < FA + 328 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS';
    assert (Hcb64 : cb < 64)
      by (pose proof (Z.mod_pos_bound sh (2 ^ 6) ltac:(lia)) as Q; rewrite Hshm in Q; change (2 ^ 6) with 64 in Q; lia);
    assert (SR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SRL hold sh = hold / 2 ^ cb)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl3a.icl_srl_mod, Hshm; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small; lia);
    assert (Hhc : 0 <= hold / 2 ^ cb < 2 ^ 64)
      by (split; [apply Z.div_pos; lia | apply (Z.le_lt_trans _ hold); [apply Z.div_le_upper_bound; nia | lia]]).

                                                                                                                        
  Local Ltac rgb HR r SR :=
    let A := fresh "A" in symex_reg HR r as A; rewrite A; rewrite ?SR;
    first [ reflexivity
          | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small by lia; reflexivity
          | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InflMem.zalu_srl_small by lia; rewrite ?icl_land3, ?icl_land7, ?icl_land127 by lia;
            first [reflexivity | f_equal; lia]
          | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?Z.mod_small by lia; lia
          | match goal with |- ?G => idtac "GRB" r G end; fail ].

                                                                                                              
  Lemma icl_r16_body : 0 < i -> cb <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B16) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_F)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 (bits - cb)))
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 (bits - cb - 2))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ cb / 2 ^ 2) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((hold / 2 ^ cb) mod 4 + 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 13; 23; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Cl5a ()) [] "#4M>p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000LS11p,1iO2g000jS12g001ES13p,2cbp,4bitsO2S14Q10!s5&g001aS15g002?S16Q!s%1g002dS17O1O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>O2p,3AmSg003Ip,1SQ15!sp/4aS1?Q!t24Q1?!s%$!t3&@O1S1AO1S1BO1!s$'S1C!s1,D!uX$5FS1Ep,2shg005mS1F!t='!so&G!s6'!t&,HO1S1IO2S1Jg006JS1KQ!sN&!sK,LO2S1MQ10Q11Q1GO2S1NQ13!s4$LO2!s?'F!s`$!sS$OO2S1PpB1!wS$Q!s/'R!s\'!sj$Sg0072S1Tg007NS1U!sf%f1O3pB0000i202HapB0120S1VQ1SQ1T!si'!t1$W!t$%pB1!sI$Xg0082S1Y!w2%!sI$Z!sW%p,1SO2S1[Q1W!s8%g008cS1\!sR-]O2!sw+!u#$^Q!v-0!s%+!vr,_O1S1`O1S1aO1S1bO1S1cO2S1dQ!vC,c!vC3!sH$e!t<'S1f!s/'g!u['!v'%c!v',!u}'h!u}1e!u%-!sF$i!u%4!yQ$jO1S1kO1S1lO2S1m!tl-l!tl3!sH$n!tl,o!s/'p!tl1l!tl5q!tl1n!tl3rg009@S1s!{t+!|G$tO2S1uQ1[!s_'!s7$v!wo+:1S1w!sY%!s@$xO2S1y!wr1z!uo-7O1O2S1{!u\-!s<'!ua1!sR,|!uf,}!s/'~!uf1!sS%!uk420!uk1|!uk221!th'=O2S22!tc-=!t^3!sH$3O2S24!tS&25!s/'6!t\1=!tW57!tW0!sn%8!se'9!t]':!t]'IO2S2;!t]-I!t],JO2S2<!sb'=!s/'>!tR1I!tR5?!v'1!sn$@!v-1A!wp-!#5F$HO1S2BO1S2CO1S2DO2S2E!tg,2D!vF2!sH%F!wy+2G!s/'H!to02D!to5I!vC1F!wt3JQ1sp,2sh!u3&K!#3G&2shO2S2LQ2@!uT'w!sO/MO2S2N!zS02Op,2HhQ12!sk'4holdO2S2P!#9i$hold!wp&QO2S2RQ12Q2PQ2QQ2<f0!s1%p,3Hs!sl$2L!s]$2sh!u0$S2SO2S2T!sA&2S!s[&LQ2Sp,3Hlv!tI-2lvO2S2U!sh%lv!#:'-!s%:<!#9g+!#9q,2VO1S2WO2S2XO2S2Y!tM$UQ2X!tM&UQ2XfAg00:QS2Zg00:kS2[g00;QS2\!vX$GO2O2Q1NeS2]O1S2^Q2GfDQ!s3%_Q2=fG!s3&`Q25fJ!s3&aQ1}fN!s3&bQ1ofQ!s3&cQ1ffU!s3&dQ1Qg00<2S2eg00<RS2fO1g00=>S2gQ!s3'^S2hg00><S2i!s8$>ZS2jQ!s3&?8S2kg00?\S2l!s;'@GS2mg00@fS2nQ2ng00AFS2og00AfS2pQ2ig00BQS2qQ2iQ11O2S2rg00C4S2sg00C[S2tQ2iQ!sG&GO2S2ug00D>S2v!{q$O3S2wO4g00D\S2xO7g00E<Q!tS&Q2oO2S2yg00E^f0f2Q!w%$FPS2zg00G0S2{O2S2|g00GPS2}Q!s>%jf0f2O2Q2{O3dg00HV!to%f1O3O4S2~i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!xZ$i247__arith!s<$4i258__sat489!s8$5i26!s8'6!s8$6i27!s8'4!s8$7i28!s8'1!s8$8i29!s8&7!sn%9i2:!s8'7!s8$:i2;!s8'5!s8$;i2<2H4!~H$<i2=2H3!s2$=f1f0O2n20010!s#$12!s/&i2>1a!sc$>i2?2H2!sW$?i2@2H1!s2$@!sc=!s^'A2H!#3e$Ai2B1H!s1$B!s]EC!u4'3!s8$Ci2D!s8'!v6%D!uL'E!s>'!v`%E!uv'F!s>'8!s8$F!vH'G!vl'!t:%G!vr'H!s>'2!s8$Hi2I!s8'!tR%I!s+$7i2J!s>'!vx%J!s+$6i2K!s>'!wJ%Ki2L!s8'!tR%L!s+$5O3!~s$NQ10Q2MQ1JO2O2S30g00I5S31!{h$M!z@$!#4O%f0O2S32Q10f0!sV&i2M1z!vl$Mf0!#I&&HshmO6!#5--cbO2S33!#5-$cb!sc&Q1MQ1RQ1VQ1XQ1ZQ1^Q1dQ1gQ1hQ1iQ1mQ1pQ1qQ1rQ1uQ1zQ1{Q1~Q20Q21Q22Q26Q27Q2:Q2;Q2>Q2?Q2AQ2EQ2HQ2IQ2JQ2KQ!#8-&!#7]-!tT+=O2S34!#7j1!#7R-!sC%!#7R,!#6H-!sC%!#6S$^Q2GQ2_Q2=Q2`Q25Q2aQ1}Q2bQ1oQ2cQ1fQ2dQ1Qp-0!vv$eQ2fO1Q!#5@+IQS35Q2if1O2S36Q!#5;+IoS37!#3a+mQ2n!s%$og00JSS38!sB:K7S39!sB7f3O6S3:Q2k!sD7Q!#5x&K[S3;!xm$7O2S3<Q2s!#5h&=O2O4Q2xO7S3=O7g00L>S3>Q2nO1Q3=O8Q2yQ2~!y~$!#34$!{4%3i2N4__x!}m%Ni2O4__p!s4%OS3?!v<&12f1!y{&!wh$@O!z2$!#Bl$!#>I,N!s+$OS3Af0Q3!#PA$fXO!|6%!}V%!|&%!}J%!{v%!{j%!#4`$:!s+$;!#4<$!#46B!sR$>!#4'$!#3}H!#3w$!#3rH!s+$C!s+$!#3Z%!s+$E!tv-F!u0-G!uB-H!s+$!~v&!s+$!~j&!s+$K!s+$!~R&i2P1Q!s1$P!s+%Q34g00L`S3B!xd%M>S3Cg00NJS3D!#A4'MO3!zu$}Q2if0Q1\!s@'1FQ1G!~?+EO2S3FO!#7y$MQ!sz$!|y%!sc'Q3CQ!s~+f0O3Q!sV,g00O6!sA&!}W&!~~R!~r/!#32/!~~Q2R!~q>!sC%!~q:!sC%!~q71}Q2a!~w$!~q;!~t7PJS3G!sA$h!}_$f1Q!#3+$2O2S3HO4!#3-&Q!#3%8!~B@Q!~2&!#@z$uQ2vQ1<O1S3IO3S3J!~@+KQ!~9+!t3V2rg00PhS3LQ3<!sz+M!szC!#5,8!t9CQ2sQ!#4c%!#Xk%2S3N!tD+OQ!#5h94O6O7!ta,!tJ93MQ3KO7O8O8!#58<!#50&Q4__x!#@9$Q!#56$!xV,10f0!#Jp$3P!#<H%!tw$QQ1!#M[%f!sC$Rf4O2!#<l+!s:$SQ10f3!sd$!#XY0!#5n3Q!#5t$f0Q10!#TG$eO2S3Tp,1S!}7'BfCp,2HSO!#32$!#62~!#62~!#62~5!#@4~!#@4?2Q33Q34O2S3U!#@2>U!#@2>U!#@2T!#495Q!#?x+!}g<=!~1DM!|pG=!|p%!|nAQ2iQ3@Q!|@&!|+$2O2S3VQ10f2!#@/$2!{~5!#Ey%fXp,3Hcb!#>h~!#>h~!#>h~!#>h&O4Q2M!#IB+!#=M-!#Y^$3S3Wg00QO!s<02O6!#>#&WQ3FO3g00S1S3X!#Z-%3FO2S3YQ10Q3F!#5Z%Zg00SL!#?8&3E!}#OY!s],O2S3[Q2!#6P%!s7&\Q3Y!#[6/3]!#]q$!#@B'^Q1NQ33!#]S%!s\%_!sS'`!s/'a!#]K-!y[%!#]M23b!sJ&3\!#]E/3c!~vq2P!#@+>P!#@+>P!~kG3`fR!#ZC$3d!~x$dQ1ffY!s9&e!#@@0!#@F6Q!#@A$!s+/!#@M&4!#@M%4O2S3fO4S3gf4!sD'O4f!sb+!sL$!y4$hf2!sG,S3iO4S3j!#4;C!#?FD!#@YWQ3L!#?F&_O2S3k!#?A'l!t?+!#@1K2BO2S3m!si&O8S3n!u+Dl!#AnY!#A1<6O6S3oO7S3p!t&,MO8O8S3q!#70D!s+$Qi2R4__x!s:%Ri2S4__x!#[+$S!s+$O!yJ332Q3S!#@{%5O2S3r!|y's!#7w%!y:$t!#AI+!s6$uf7O2S3vQ3t!#A37!#A96R!s+$S!#P;&wf0Q3TQ3E!#WU%!#AD+Df4!#8g$!#AJ$!#6>$4i2T!#Y6%9!up%T!#5x$!#62,!#Ph~!#Ph~!#PhoU!vD'!tF%Ui2V!s8'!yN%V!s+$T!#8,M3[Q3]Q3^Q3aQ3bQ!#6Hr3_!#B5>_!#B5>_!#6HHQ!#6A,Q!#6:5!#677!#OR,i!#OHD!#30D!#4?F!#NX+xO8!#44~!#4495!#N?0x!#M{F!#4%$!#3y$!#3k53V!#3?%1!#D9&Q3SQ12Q3Rf5O2Q3R!#3BKOf0Q3T!#36'Q3E!#300!|&%!#Dv$!~|~!~|~!~|~!v++U!s+$!~d&O4g00SmQ3F!#va+g00TR!#CW+!#\R'!#36~!#36=-0!#@wIg!}aa!}VF2u!}V+y!#Z+a!#@Q,HO2S3z!t$+{!}62!~CD{!~e[lQ3o!~M/!#3Ki7O6S3|O7S3}!#3Q3!#3SS!#@F%i2W4__p!#Zh$W!y&61NQ3t!#3p%!#Q'1!s?$2Q3tf6!#Zf$3uf8O2Q3u!#@JX!s+$W!#@M$2Q!#p|&!#N;$!#4D$<!#4D+h!#4I$!}y%!#4I$!~E~!~E;!}s~!}sF!}v4ig00U>S3~Q2fg00U^S40g00VJS41!sD%W3S42!s1&\S43!s1%XES44Q!s%1g00XdS45O1O1S46O1S47O1S48O1S49O1S4:O2S4;Q!sk$Q49O2S4<O3Q!t9$Q!t4$Q!sE,5O2S4=!sE1g00YCS4>!y~$!$+9C!s%~!s%92V!$,O34?!s73@!sJ5A!s93O1S4B!s;5!s?%CO1S4D!s8/EO2S4F!v`'<!vo1<!vo'6O2S4GO3Q4GO3O3O3!sH'!s`/=!sA%O3O3g00YlS4HO2!#86&O3!#R18hf2Q3f!#Qe,!#C8&5!#Qo%!x:$IO4!#8a{3L!#8a+!#6EAg00ZX!s?7O5!#DPK3LQ!#l~+4J!#8kG!s=:y!#9LM!#l[L!$C4%2S4K!tu+L!tuH8!wF[!tH&@O2S4M!wQ+|!#:uE!#;}[M!#;?:8O6S4N!#<@[!w-M8O2S4O!w%+P!t_;9O6S4QO7S4R!x<I3<Q3Lg00[<S4S!}S$KQ3<O3!#Xk'!s$,!#=^Ri2X4__x5!s4$X!#=l$!#=d$i2Y4__p!s`%Y!#9%:Q1SQ29!#=h%!$@?&!~A%T!#=a1!#h\+6O2S4Uf7O2Q4U!#>C%:!#r'%0Q11f7O2S4Vf<O2S4WQ13f6g00[_S4Xf7f6!#r;;!#>nNX!#>t-!s+$Y!#>z&Q2Sp,2sh!#LA-!#XT&6!#?+$sh!#?23!#JK$!#?2~!#?2?O5!#?4e!#~ajQ!#e[>Q!#e[>Q!#~aF!#V9D!#KT5!#dED!#}aC!#bag!#b#,KO8O8S4Y!#HO\!#ao3PQ3sQ3tQ3vQ10f4Q23!|:@!#aB>4Z!#aB;C!#aB7!zG%!z_-!#U8~!#U8~!#U8~!#U8&5O4Q12Q3YQ3ZO2p,3Clvf5O1g00\<S4[g00]DS4\p,2Mbg00^_S4]Q4]!$_,2!$Z-&_O1S4^O1S4_!#D6$`!s,%aO2S4bQ4Xg00_<S4cp,1i!$UO,4dQ1|O2S4eO2S4fQ46!$M@$5g00_YQ4f!#3]0!$Qo-!$YU$@O1S4gO1S4hO1S4iO1S4jO!$U<,!s4%!$Qt,4jO2S4k!$Qt'4l!#8o&!$Qq,4j!#sJ2!$Qn/!se,!zl$0!#dZ~!#dZD!#:x&Q4fO2S4mQ10Q4f!ts$O2S4n!#5e=!sC%!#5e9!sC%!#dxT4lf\Q2]O1!#5o$!#=M5!#35%~Q2fQ40!#JC0!#Mh$GO2S4oQ4<O3S4p!sH'GQ4=O3S4qO3Q4HO2!si:oQ4;!#Nl+!#K9$7O2S4r!sf&s!sf'!#Jl'O3S4t!#u|E7!#Je%6O2S4uO4S4v!#u[-f1!#vZ?!tS$wO4f3!sG&4If7!sd,!#K\F!#F}L?!$Zx$4xO2S4y!#DG'z!#8rB!t0M`!$DZ'!#:Zd4L!#GHY4Q!u$A4KQ3L!$F\&5!#4e,!s%+8O1S4{O1S4|!#Q}&}!s,%~O2S50!#Fg&7S51!#<qe!#J`9x!#HTC!$=g2bO1O3S5!$H~'53O7S54!tO[!#`J;:O6S55O7S56!t&,!#N[Zg00aCS57Q2iQ!s+%3<!wd&4aO2S58O3S59Q4S!#Y[$afS5:!x6&!x3,!#94$5;O3!v117!v1%<!~/$5=!v8+>!thA5=!v{34i!~t$!xh'!#LS-!#Af[Xi2Z4__x6!s4$Zi2[4__x7!s4$[!#B0%B!#cQ9!s%+4UQ4TQ4T!#Kr%8O2S5?!#:i%5@Q3uQ12f;Q13f5Q4~O2O2S5A!#Lh%!sS$B!#LW+6O2S5CQ10f6Q1e!sR%D!sE,9O2S5Ef?O2S5F!#9\,]Q4]f8!wu&GQ4XQ4cf9!w^/HQ1|!su%IO2S5JQ10Q5I!#:0%!#MSI!#DWH!#M_$Z!s+$[!#Mk-!$AR%2FAQ1nO2S5!$gp'1iO2S5L!$fF$!#Mr'!#E<%2FAp,1ip,1Sf@fEf5fep,2Hi!#EG,p,3HFAOA!x`$4i2\!#|9&!#EY$\!#BA$!#BY,!#E_\1!#E_M1!#E_M1!#E_~!#E_Ni2]!v\'!$=G$]!s+$\!$GB&g00bIS5Mg00c\Q4fO1S5N!#CW$5N!$sM,6Q16Q4gO1S5OO1S5PO1S5QO2S5RO2O2Q!$^1$5NQ2!$^1&5Mf0!$Vz$0Q!sK%!vH$Mf0Q4]Q1\Q4f!$z6$5S!#f^T?!s%B4hO1S5TO1!s$QS5U!s,%VO2S5Wg00e5!v3$!$_x'5MQ5W!v>&W!uN&g00fXp,2MbQ4]!{x&!#I81!%$i-5XO2S5Y!#Ic-?Q!#IF%5ZO2S5[!#Hc5!w3%\!#HF+5Q!#HF'5R!#H;'5]!s/'^!#H>/5Q!$<b35_!#HA/!sk,!#HA$S5`Q1Y!wl,aQ4m!%#D'Q5S!#3n0S5b!#Hr~!#HrD!$Ao$4cg00h6S5cQ4bO!${^,S5dQ5cQ5[O1S5eO3S5f!#I+=!sC%!#I+9!sC%!#I+PfZ!$>A$5gQ5]f]!s3&h!$JOD!#<D@:!#=Y$hSS5i!s7$9O2Q5;O3g00i6S5jQ!s>&!#>F0!y|%kO3S5l!#E8+!$JSC!w%'Q5cQ4]f0!#:?%m!w-/!sB+!t2%nO!z4$!$J^&1SO!t&%4i2^!#4F&!#4d$^!#4L,!#V]~!#V]~!#V]~!#V]/!s+$!#7p%!s+$^Q5f!#7&&d!wl$[Q!#V[%Q5Y!#w]&:O1S5oO1S5pf0O!#g;$Mp,4C456Q5ef0!$Wq%B!#4-/5\Q5^Q5_Q5`Q5aQ!~G\!#b\i!#At&Q5[!#7-%[!$Zp%S5q!~2?q!~2?q!#bwU!~'$Q!}|G!#JG9!#Ji-!#n\[5l!}w+!#32?lQ2s!#tx+O7!$U}F!#F$'0O2S5r!$mn%eO2S5sO2S5!$E8+Q4]f1!~S&u!w^&u!$_P2!~d+!#b6$2S5v!t@$!#C^$!~`o!#C^~!#C^~!#C^K!s+$!~`0O5!~S25pQ4cQ23!|7$S5wO5!$mk$!#?_$ig00i]S5x!#;g'y!#82'f0Q4d!$nH'!~jw!#>3o5y!t}$S5z!~]?z!~]?z!#_oU!~]M!}OA!#=21!wW'O3S5{Q5j!#=|$Q3<Q5;O3S5|!#=FR]f0!s|,Q4cf0!#=E+!#=3/i!#=3&!yg%!yy-!#=#~!#=#~!#=#~!#=#Ag00j;S5}!w2$;O1S5~Q5yO2S60g00kIS61Q5y!|k~!|kd!#L_%xQ4@O1S62!u5$Q10!u,$5!s<&!#<g$6!%+6>6!%+6>64!}0~!$,;U!$'/DQ!#c6'S65!$uOD!#=X@!~Q$6!va$6!t&${!#=cH{!%,#+63O2S67!#=nR32Q13f0Q4~O2S68!$v&'62!#=a%!#8g'69!xe%69!t:$!#=f5ip,2HiO!t5%!#=c~!#=c~!#=c~!#=cT!$lz+6!#<{$g00l[S6:Q4fQ23!#3>~!#3>e!#uy'!#Hg%6;!~~?;!~~?;!~~a!#fh?!#t>8!#sZ&2Q4v!#sw=4IO4S6<!#sp'!#to+4w!#spq4gO2S6!#k3'6>!#rJC!#t2C!#plD!$:wLAO2S6?!#4/&8!#t7d!#rdf!#q]D!#p{D!#o<H!#Mj/!#o+f!s+$Z!s+$!#ntQ!#n^$5AQ5BQ5DQ!#mk$!#m4'!%-v=!s+A!#m4X5KQ!#lsLj!#ls@!#5l$!#5~,!#9J~!#9J~!#9J~!#9JB3!#9H%1w!#7A&S6@Q4fO3S6Ag00m>S6Bg00m_S6Cg00nmS6D!#P`&g0109p,2Rbg011CQ!$,5%i!#if$!s1'cb!s1+sh!s1'!$br%!s3&bits!s3'1!sk&Q11!s/&5w!s/&4!sp,lvQ2e!}:$!$Q#+!s$,S6Eg011`S6FO3g012mS6Gg0146S6HO4S6IO3S6Jg015@S6KQ2{g016NS6Lg017@S6MQ15Q5TO1S6NO1S6Og018NS6PQ!$W]3!s%]5pO1S6QO1S6RO1S6SO1S6!tB$UO1S6VO1S6WO1S6XO1S6YO1S6ZO1S6[O1S6\O1S6]O1S6^O1S6_O1S6`O1S6aO1S6bO1S6cO1S6dO1S6eO1S6fO1S6gO1S6hO1S6iO1S6jO4S6kQ3~Q6CQ!v#'9\S6lQ!ub2!sV%mO1S6nO1S6oO1S6!u7$qQ6MQ11O1O4S6r!sr/Q6L!sB$!#r$34!u&$sO1S6t!#oj'6uO1S6vQ6qO4S6!xb$6Cg01:NS6xQ6PQ!u-%yQ5XQ5p!tn,6p!se%zO1S6{O4S6|!tS4{g01;\S6}Q1=g01<jg01>8S6~Q5~g01?FS70Q!u@%!#Fc&1O2O2!#mC,7!s'$2O4S73!t-'xQ6y!uU1k!uE+74!tt,!tj$75O1S76O4S77!uS+@TS78g01AbS79g01BnS7:Q!tv$Q70Q76Q!tF%;O2!%s/$7<Q5V!#s#%!#tH%7=O3S7>Q79Q6yQ6u!t`05P!t`,?O3S7@O2S7A!u8,!sw%44Q45O1!x9-7B!vd+g01D<S7CQ6l!sG'!sO/D!sO&78Q79Q7;!%c4%3S7EQ!t=%F!t=-!sE$46!v8&!v3%GO1S7HO4S7IQ2eQ6CO1O3S7JO3S7KO3S7LO3S7MO3S7NO3S7OO3S7PO3S7QO3S7RO3S7S!#F~~!#F~K1s!#6F'7TQ4mQ28!#ut%6!v$$U!#uw/7V!#GW;!%SD$Q6NO2S7W!#GQ=!sC%!#GQ9!sC%UQ2XfB!#sg$7XQ2GfE!s3&YQ2=fH!s3&ZQ25fK!s3&[Q1}fO!s3&\Q3`fS!s3&]Q1ofV!s3&^Q1ff[!s3&_Q5]f^!s3&`!%@Hf!#T%E!#RP%N!#tc'!%@:I13f1!s]$!#Qq22cbf!#Qo'i2_!#tB&!#<Q$_!#<,,U!#<],!#<u$!#=5$!#=G$!#=Y$E!#?W=!#^A~!#^A~!#^A]!s+$_Q13g01D\S7aQ6IQ6jO2S7bQ!s4&OO2O2eQ!#?N+!s<$kO4eQ6BQ6CQ6JQ6rQ7R!~P~!~PM7TQ!}}<g01EfS7c!#BC$!$M]$1O3O1S7d!~1?d!~1?d!#R\'!~&$Q!}{$Q!}t$Q!}m$Q!}f$Q!}_$Q!}X$Q!}Q$Q!}J_x!}J'g01F?S7e!#QuT3<Q5jQ2r!}^'6!}`G5r!#n>%1!vY$g01FcS7f!#KT4!#\d$fl!#\a/!}d~!}d~!}d~!}dX!{#'!}W'qO2S7g!s4'!#>G%2S7hO3O1!}o4r!}o1wQ7Q!}o~!}oiQ13!}d$6uO2S7i!}b?i!}b?i!}ba!#U1&!#iCk:Q65O7S7j!#<PU!v%$k!#<SI!s+$!$bJ&12f1Q68O2S7l!#<f%u!#<f0!#U}$f0Q5L!#gb+3S7m!sz$!~&~!~&~!~&~!~&^13Q!}q,v!#<X7w!}g1|Q7Pg01G@S7n!$#215wQ5wf2!$#&%5w!zk$!#|n$wf0!#~l~!$2XS!~L@!u&'Q5wO3S7o!~N?o!~N?o!~N;1}Q7[!~T$!#=2]!$=ODQ3JQ5lO3S7pQ5jQ7p!$<wT23Q5nO2S7qQ7q!$<W8!ya%!ys-!}Ec!#_`~!#_`~!#_`]!s+$_Q1wQ5w!$i[&XQ15Q19O1S7rg01HPS7s!#[l$7tO2S7uO2S7vO2Q6:Q5wQ7vg01I0S7wQ!$U>'5wO2S7xQ10!sH%O2S7y!#wo$!s<+!t<+7rQ7rO2S7zO2S7{O2S7|O2S7}g01I[S7~Q7xQ7y!s+$|g01JDS80!s4$xQ2Zp-0Q7xO2O3g01JjS8!&,x$iQ10Q2if0i2`1x!w]$`!s9%Q2ig01KOS82Q10!wq%O1i2a1y!sM$!&K>$`S83!}A%Q2Z!}M%O2Q7vQ7{g01KmS84Q!#ib41F!tB$!t=&!s19!sJ$!s%$Z!tY%LSS85!tg+M6S86Q1F!tg&4O2i2b1m!sc$bi2c1n!s1$cQ1GQ1G!tk&1GO2Q7uQ7zQ!tf84X!tfE!sJ$!tf+Q!ta'Q86Q4X!t\,!tW%!tR&!x%$!sW&!x2$87Q7tQ!yN$MZg01N?S88!tV,7sQ7s!tN:88!so'sf0O1!t8&`Q5pQ7rQ87O<S89OBOBS8:O<O6!#7v~!#7vK!$Qx$!zx$8!&Gw,7z!$Qx'7{!$Qx'8!&G}&8=!$Qx/7z!$Qx38>!$Qx/!sk,pB1!sF$?!#9A@7}!#93>}!#93>}!#93-8<Q7YQ2GQ7ZQ2=!#D[%2bQ25Q3dQ3`Q7^Q1oQ3eQ1fQ7`Q5]fa!#Yp$8@!$Dk~!$DkA3L!#9k+S8A!sVA7p!#v&/S8B!#Z\H!$DR%!$c_$!#:P$uO2S8CO2S8DQ10Q8C!#_j$8E!#E>0Q!$DL&i2d!#Zv&!#8,$d!#77$!#7U,!#7g$!#sU-!#:s~!#:s~!#:s~!#:s5i2e!vz'!sz%e!s+$dO4O3O6O8g01N^S8FQ2gg01O8S8GQ2vQ19!#hv%8HQ8H!{~$}g01O[S8IQ8HO1S8Jg01P=S8K!#t0,QCS8LQ4]!#FR&yO2S8MQ5XO2O1S8NQ5pO4g01RMS8OQ8Hf0O2S8P!#uP&g01RoS8Qf0O1!si'{O2S8RO3O2i2f2bs!wM$f!#GP5|!#GP/73Q7O!$G6&dQ2i!za$wQ4Xf0!%%h$8S!zU$Q5w!#6c%!&6R%Q4e!sU%f0!sB/!#S+~!#S+iQ4e!#?Z$8T!#5N=!sC%!#5N9!sC%!#S'd!s%1!%#K;!%#@$8O2S8UO3S8V!%#Y0!#on$O2S8W!%#^$8XO3S8YQ!%KOF!s+-4uf6!%u~,8Z!s5/f2!$2?16Q3fO4S8[!$2{-hf6!sM4!%L4$!$2fm1:O2S8\!#7%']!$/IB!t$F!$1o'S8^!$3;~!$3;'!$4v+8_O8S8`!tDD!%#}9NQ!$B^0!$30Z!t-;L!uDA4KQ2sQ!$~['!tX-!s]ASQ2iQ5|Q5<O3S8aQ3L!#Ou,7!t$&5kO3!%I7g!s+$!$3X-O!}994TQ3tQ3tQ4V!#B]&bQ12f9Q13f3!${/%Q4UQ5DQ13!$z1%6!#|a,8cQ1|O2!#=z%4]f7Q5ZO2O!%H[lZ!#\g/!$3]61Sp,1i!$3X$!$3V2O=!vG$!#Rn~!#Rn~!#Rn~!#Rn]4e!#;k$6:!s1%!#;M~!#;Mi!#Ec'e!#KD$!u9&O2S8!#rF>8!#rF>8d!#;]c!%<vM8VQ!%cs$!%<O'g01SlS8eQ4=!#<5,=!%<T%H!}r$!%<8-8f!#;ZDw!%;?-S8g!s5/!#;Z37!#;3%S8h!#;Z+ff3Q4v!s=%i!#;KB!#:kD!#:>D!#9BEx!#8\ZQ!#9di!$EL-!#:-R!%8M9;O6S8j!$W1brQ3LQ8aO!$V~F8a!$Fw~!$Fw4B!%\R?!#:`%!$G$'R!%6`'4!#:W&!%6S$5?f>!#_F$5?f@!$XA'11!#:n%8!$zf,!#Iz$k!#3&$8k!$Gc~!$Gc3!s+$Y!$Gi$3T!#;5?!$Gp%!$Gl%l!$Gl9B!wD$!#;B~!#;B~!#;B~!#;BYO3O6Q60f1O6Q13!#QB%72O2Q8R!#Q2473!#Q207Q7NQ!#qW,!%2T&74O2S8lQ5pQ4bQ4bp,4C47!#qi&4!&`X,4b!#qi~!#<br!u&'Q4bO3S8m!#<U>m!#<U>mf!$/u~!#qi@9Q5jQ59!#q[Q5mQ5m!#qP~!#qP,!#{o~!#{o~!#{oewQ4bQ!#p}&!s1$Q!#px-4bO2S8nQ10!sN'S8o!#8N$!s<,{O2S8pO2S8qQ7~Q8nQ8o!s+$pQ80!s/$n!#pX%8nO2O3Q!#pS2!v[$`Q10Q83!{T%!#kr%4b!#o|&Q!#k\}!}iS8;Q8=Q8>Q!#jEB8!%/}>8!%/}>8q!#jE@!&kY%}!#jE:Q!#j>~!#j>F!~N+S8r!~~D!%0-T!#j;/]f1!%;X$8sO2S8t!y_$s!%/j5Q!%/]/!#j'~!#j'~!#j'~!#j'Y!s+$!#iw1Q8FQ!#i[,Q8JQ!#iI+Q!#iD$8MQ74!#i9$uQ5pO4Q!#i&+Q!#h}/76O2O3!#g[%!#ht577!#>h0AQ7M!#ht-g01TXS8vQ13!%Lt%1wQ4]Q4bQ8SO2!#T;$1OO2S8wQ7=O2S8x!#?E'6uO2S8yO!z0$!#?Z'?O2S8z!u=$wQ5V!#ZQ&!#ig-f!u>$!tC,f0!t2&{!t2&|Q!s}'!sp&{!sp2g01U2!%Ku$D!%LP5!%LV'9O1S8}!$Wl&!#mx$~Q4fQ8yQ8zf9p,3AmF!#Vd~!#Vdm!uf$4f!#Ve%f!%No'DO2S90O2O2S91!#6Y=!sC%!#6Y9!sC%!#Vq{!#Ux,!#Tj~!#TjN!$s>~!$s>+!%f|<55O7S92!sg[OQ8jO7S93!#:5_!%,Y%=!#TUG!$tN$!%8o1!z=%4O3S95!#Tn~!#Tn\!$tp&12Q5Cf>O2S96!s3$Ef@O2S97!|m%f8Q5!'Mi%5I!%cx$1D!#h@O!s+/!#TU|!$uC4!#TU~!#TU~!#TU~!#TUwS98!$Q5~!$Q5l2FAQ8yO2S99!#8_>9!#8_>9!#R{~!#R{@!#4D%!#3o&7kO3S9:!#Ga&9;!%9HE3f0!%EA$6uO2S9<O2S9=!#S=+2FA!#S>~!#S>~!#S>~!#S>b!$-3~!$-3i8z!#F&'8~O2S9>O2S9?!|5??!|5??!#\2~!#\2A!#<x07?O2S9@O3S9A!|N0!sE%!ud%BO3S9C!#\dK13!|T%7?O2!s0%!sm%DO2!|[~!|[~!|[~!|[qO<Q6@f0!#g>+!#MG'!#Oa%<O2S9E!#MH$9F!#PF%!#5D$G!#NR&Q8M!y,&HQ4]Q9EQ5VO2S9I!$Z[67A!#P;0BQ7L!$:1/!#QqE!#PP-4Xf1!%~V&9J!#PZ+!#O2$1!$6-'!#R=611O3S9K!#R8+!s-$!#PP1!t]Gf1!tB?!t05g01VT!sl'!#Mv%Q4fp,2Zs!#56~!#56i[!#4v=!sC%!#4v9!sC%!$<8d!$h=kxQ3:O7S9!#Nd,M!$g`HS9M!$gc'Q5rf1O2S9NQ3Q!#Hk3OS9!&x]&!%g'&3S9!'Rm$!#>V~!#>V~!#>V~!#>V~!#>V~!#>VD!&If$DO2S9!&Ud>9!&Ud>9Q!#>Ib!|K2!$/4%!#>KH!$@\$94!#=qA!tt$!s1$!{G~!{G~!{G~!{G^!{;/!{S0!#Fw~!#FwQ9!&4f$S9!']h>9!']h>9R!{GY1Q!#q5$!$z1u53O7S9S!#8r'!|1@95Q3L!&C</5PO1O3S9T!$FY'!$z9R5sO2S9U!#GO%!#3J$!&4&2!$zA+10!+4K'!#9i/!yv%!}H~!}H~!}H~!}H^98O:!#Gg2!#D^A9IO1S9W!#En?7h!#p}?B!#Gh0DQ7K!$l[&1O2!%/0&h!sm$!sc4D!sc1FQ7J!%{h'!#Gv$Q60!#Gw'XQ!#pS-9X!&XQ$9Y!#[>%Z!#RJ$f0!#q5,!#<u~!#<ug8vQ!u/'Q9X!u^%!#FP>9!#FP>9!#FPd!#h->!$G-3g01X0S9\!s1&YS9]Q2!%|/$!+?#'9^O2S9_!$[w%5pO2S9`!'+u2!$\W&5oO2S9aO3S9b!sH';!'$u'!&]f@!s|/;!s/'pQ8W!sc/!$HQ,!$HNC!&\~$8O2S9cf8!$HI,8!$HU=8Q4uO4!$]--f!%hn35Q4wO4S9dO4O4S9e!#r{~!#r{L!$YaB!&%>'4M!&%>$9f!#b}'g!t'`!#CN$!'#m'S9h!suBg01Y:S9i!t9U!#;V$!'oz'!#\[GNQ9BO3Q!'qx-!'$:[55!w-BMQ!%z~/9jO7S9k!#w;~!#vR$!'LBt<O6O7S9m!t#+!wvW!&^C-!&^0&!zK$!&]U$9nQ2uO3S9o!#a4,NQ7k!$`H'!xPK@!xP%9n!#ww;!#w{hi2g4__x8!s4$g!s+$!#x1N!$p4%!'&_$9p!#xA&E!#BY$S9q!#<_$f4Q4cf7!&3+-S9rQ5?!#<,'f5Q1DO2f7!#^v&f7Q8~O2f5O2O2Q12f>Q13f:!$N}&!tD%:O2S9sQ!$N}$AO!'+?,;O2S9tfCO2!#=8+!&^D$:Q4aO2Q4Xf;!#=`'u!%+8$4]f<Q6u!t/'!s5$7?O2Q9u!#yzY!s+/!#z-Ng!#F-$!s+$!#z4E1i!#z8+Q60!#z7,bflp,2DS!#z>9!#DL$!$d1~!$d1~!$d1~!$d1Z!#D8%1O2S9vg01Y^Q9XO1S9w!#gg5!zd$x!#Df%yQ!#g\&!#gQ%x!sm&z!#gQ7F!#F&0!%di'!#F/%!#Et%!#H?@f1O1Q46!#H66!&}k$3S9{!#g$:!#h_G9J!t00!st5g01Z?S9|!#goAf!sm&S9}!sp3g01ZYS9~!'#p'2S:0Q3X!so&9}Q8OQ8HQ:0O2!u[-Q:0O1S:!u_'f!&FJ&1w!+Nk%!%;n-sQ46O1S:2O2O2S:3O2Q2!&FY'!sh&!v<&6:!sf%:!$iqy!'&/$tO!'%g$vQ!'%_-1tO2S:4!#4Y&S:!+Wr%!+VC0t!'%_?!se,pB!'%_$!$;Mq!+Ro,:4!vn%6!#K$=!sC%!#K$9!sC%!#K$?2bQ:5!$Jm@!#:}9!#Xs2!$j6:I!$~[/!s2;!sg18Zf3!#I,/8[O4O4S:7!$~Z_!+C^-2W!+C^+:!'HIDM!#GZb!%#{'8}O2S:!$M>'::!t$C!&4,D!#E>D!#IHE!%%^'O8S:;!#FB|OQ4NO7S:<!sg,!sP:M!x<H!&{t-:!&{&=!$~Hz!+;#$WO2S:=Q3QQ!#Cn%U!#Cn'!s8$WQ12Q9pQ10f7!~7&!#AUu!'lj'!$it:lvf;f<fAfFf5!#@~,!'GT/!$S#t!#`t~!#`t~!#`tc!s+$!$S#&3Q:1g01[V!#<y&!$hW~!$hWi!+<z>2!+<z>2Uf!%:Wu!#9k2!#8^D!#7_D!#7#f!#6-f!#5g-M!#4g~!#4g&32!$Jb+!'UN$5Cf;O2S:>Q4U!#4F~!#4F9!%3N%!%3I~!%3I$!#4>~!#4>~!#4>cS:?O3O6O4O4!#n3&9vQ!#N;$!#KqBzO1S:@!#L~9!#Nq&H!$`=AIO4eg01\iS:A!#NZ$O2O6!s$7g01]JS:B!se/!&5?%kQ7SO3O4S:CeQ:Cg01^W!#OO%!&6'%!sQ'!&5s'!&6F+!&6x&!&7M'!&9#&Q!&9q+!&;&'!&;o%Q!&<i+k!#PW&!&AO4O3O3S:Df0O4Q!u-1:DO4S:EeQ:E!#N8&GQ3IO1S:Fg01_kS:G!&Cq&a2S:HQ2v!'PQ$:IQ15Q4{O1S:Jg01aUS:KO3O2S:LQ8L!$@%%!+iT%}Q:FQ!sp&Q:HQ!sc&!sn$MQ!s^'NQ8LQ5VO1O3S:O!s_>1AO1S:P!s_+Q!t?%c!'BD$:R!sa>6sO1S:S!sa+T!sa%sh!sa%U!tD?aO1S:V!sa$S:WO2S:X!sd$4hold!sf%Y!sf?jO1S:Z!tI+[!sc%bits!sc%\!sc<t!s[+]!s[$1i!sX%^Q1TO2S:_O2S:`O2S:aO2S:bO2S:cO2p,2H9Q3XQ:OQ:cp,3H25!s5$RQ:bp,3H14!s5$UQ:a!sD$0!s5$YQ:`!s5$3!s5$\Q:_!s5$!sq%^Q1T!sb$6Q:K!%LE$!s$'!u6-LQ8LQ8M!xp2!xP$!&#g'5VO1S:dO2!sL2Q!sL$b!s<2T!sb-PQ6mO1S:e!sb4X!sL1nO1S:f!sL4[!sL1oO1S:g!sL4]!sL$g!s<%T!$\~$!s$'S:heQ:heg01b1Q6I!wu%3~g01c?S:i!#ty$c_S:jO2S:kg01dmS:lQ2iQ:jQ:JQ6yO4Q3~Q:kQ!s=,MQ:d!s=6PQ6j!s=6SQ:e!s=6VQ:f!s=6ZQ:g!s=51tQ6qO4Q2eQ:k!#3C2S:mO3S:neQ:nQ3XQ!$u9&!~<%2S:oQ5K!#f=$3!|I%!#Bd$!}8$!sS,!,>=&:pQ1>O2S:q!sF&5!,'+$1!'JH$?Q!'O3%:rO2S:!sX$!$vU$!%om,2!{m$uO2S:!,':$!$~7,!'?K-2CO1S:wO1S:xO2S:yO2S:zO2S:{!tq$Y!|I&|O2S:}O2S:~O2S;0O2S;1O2S;2O2S;3O2!{[$oQ5K!#G;~!#G;h:!%{I>:!%{I>:o!$</a9MQ9Of0Q5K!$dU%3HFAO3S;!#AZ$!$CY~!$CY~!$CY~!$CYr!z,/!zQ;!zE~!zE,5K!zE>!sC%!zE:!sC%!zEJffX!%pI$;5!zR$!&6?~!#[6S!#6I$!#_0%;6O7S;!#~&+;6!$;4T!'6/$nO2S;8O2S;9!+|z%n!$;6@2FAO2!}I2!zs%!}I5T!zO-!$[w~!$[w~!$[w~!$[w<4Q3XQ3UQ;3!s/$3Q3!'uM%f;!sB%2TQ;2!s/$!$Uf$!#YU~!#YUgL!#YU>L!#YU>L!#YUt!#l?L5!#kb,!s2;!%kp,!$6425Q3f!#FI$S;;!#Z_d!#Z=~!#Z=+!+H5-M!#Z;g!#Z5632Q3tQ8bQ4!xx$3rf9O2S;<Q4T!#Z%cO!'~~+!#Yv3sh!#Yt4!~M%!$[m~!$[m~!$[m~!$[m~!$[mk!#43,!#4K-!#4?@S!#4?>S!#4?>S!#4?/=!%EP,!#4?j!#32D!#>}Q2C!#>}/=!#3o~!#3oW;=!#3o{!#td$FO!#3v,;<Q10f5!,VB0!#3sy?!#3s~!#3s~!#3s~!#3so!#AH%RQ;1!s/$!$,6$!#AH~!#AHg!+~-f!#AHh!#AE7!#@Q&!#@l0g!#@Z$>!#@Zd!$Nw-q!~U\OQ!+xG=!}/2!zM%!#=|~!#=|~!#=|~!#=|~!#=|R!|g/!}#0!|sX!+IFf!|s21!&YzG!|sC!|QFK!|QN!+HY^Q!+GV=D!|Q~!|Q~!|Q~!|Qq!#:Z$:qQ;!#p9$pQ1>!#g>~!#g>ip!|e>!sC%!#g>:pf!$fH~!s%%!$dx19`!$dm28U!$eR1!$dm'!$dkI9O2S;?f9!#U\,!s2/2Q9d!$dY@6Q9cO!&BaG!$dSf!t%\!$C1E2w!$]$&!sr+{O8O8S;@!#>AN!u/:!%WnVk!$cY/Q!&->0!t69!$epC!tABzQ5jQ!,>5'!#M0d!$b<,!v8Q!&1A<=O6O7S;A!t#,!$69/O!$6Aj!%Z=$gi2h4__x9!s4$h!#9_$!s+$!$aFK2iQ5BQ9pQ9sQ2@Q5B!#NV-Q4UQ9!,>&%Q!%ZR$7f4O2f!-&w'f:O2S;B!$12$f:f9O3Q!$`q$;BfBO2S;C!s3&DO2S;DQ9s!#OqC!s+A!$_~Th!#PO$!s+$!$`+21>!$`+5Q2M!&0p24bitsf@fEfIf5fnfo!,N\%p!$`23!#:w$!%:k~!%:k~!%:k~!%:k~!%:k~!%:kD>!#=?=!sC%!#=?9!sC%!#}W]3?Q3Af0Q14!zb'n!,YO/!#Dm~!#Dm~!#Dm~!#DmZtQ:~Q3XQ5LQ:!%Ka~!%Kai5!#rk>5!#rk>5!#rki!#}_kMQ3:!#>/-M!#|wQQ32f1O2!%KX7f0!'8N&4~O2!'4?,!sv$!#7n~!#7n~!#7n~!#7n~!#7n~!#7nC:s!#N/>s!#N/>s!|@~!|@?!'=sM!$h8':r!'SEK!|V07l!$-;$:r!$-;6Q!'=V~!'=V~!'=V~!'=V`!#9n%vQ:}Q3XQ7xQ:u!#aD~!#aDh7x!|T>!sC%!|T:!sC%!#aDd!|TT!%L>,8A!{zP9UQ8D!{s6!%K#~!%K#~!%K#~!%K#a!{_~!{_i:u!#95>u!#95>u!{_~!{_@!%fk+8B!{_QNQ8E!{_7!%fKz!&\Y~!&\Y~!&\Yd!#8T${Q:|Q3XQ8nQ:z!%Ph~!%Phi!,-S>8!,-S>8n!#B&~!#B&=!{s/r!{sTt!{s~!{s4!#8T~!#8T~!#8TeKQ1GQ:xO2S;!-cI,:x!#bp&Q:y!%5g';F!s/'G!%5j/:x!'D93;H!%5m0y!%5m0S;I!#L-~!#L-i!+Wf>:!+Wf>:z!}&aQ8@Q;F!#B^f!%MG@9!$;y2:w!$;y,!#C@R!&YV$!xY2!#CH7!%,Y-!}x~!}x~!}x~!}xQ!s+$!&YZ'Q3X!$ek$!s/$!zJ%?!$8e~!$8eiX!|x>!sC%!|x:!sC%!#:|d!s%2!%,^S!%>aD!%,^~!%,^Y:!#vCp!%,^9:=!%,^/:>!,6>$2WO!':$t!%,[B:!%,[~!%,[~!%,[~!%,[qO4!$zq3!$zu&!$t{&g01eMS;JQ6IQ6hO2S;K!#?V$;KQ1n!%]J%!sT+Q!sO&iO2S;!/18%;L!-LG%!sO7mO2S;M!sO&MQ2F!sO;nO2S;!,5u%;N!&m1%!sO7oO2S;O!sO&O!tI>pO2S;P!sO&P!#aR$!sO8zO2S;!,2Q%;Q!tI=75O2S;R!sO&RQ:y!sO;GO2S;S!sO&S!%L/$2!$|a3O2O2S;TeQ;Teg01fW!%0G%:iQ88Q2!w&$UQ:l!s4%Q6hQ1n!${6$!s=0iQ1=O4S;V!s@4mQ2F!sW6nQ23!s=6o!sn&W!s@4pQ:rO4S;X!s@4z!sq875Q:y!s=6GQ2WO4S;YQ2eQ;UO1S;Z!%1O5;[O2S;\eQ;\Q:KQ1TeQ1!v@$gfQ6IQ;ZO2S;]eQ;]Q3Xg01i5S;^!%1{/lg01jCS;_Q2zQ7@Q7CO4S;`O4S;aQ12Q!sU3Q!sP&>!sP&bO4S;c!sP?E!sP&dO4S;e!sP?!+Ed61?Q6s!&lw,;fO3S;gQ2{O4S;hO4S;i!$}e$;jO2S;k!$}L$!yz%8yO2S;lQ!%zz$23O2S;m!#??~!#??h;l!#??=!sC%!#??9!sC%!#S=~!#S=D!$:#E!&[\+;n!#SjR!xH%4]!+,&%S;oO2S;p!#I35!%#f~!%#f~!%#f~!%#f`S;q!#eX~!#eXh;!'8h>;!'8h>;m!#eX~!#eX=;!'[=I!&[h$!',5+!|IO;9Q!&;4&7?!&~c%!|C7!$~`:!#E0~!#E0~!#E0~!#E0J!#A''9GO2S;rQ!%rO$!#Au$eg01kOS;sQ6IQ7@O2eQ2zp-0g01lZS;t!#;d%;`O3g01m7S;u!#<,,g01nAS;v!sL-S;wO4Q!sv%;wO2n!vG'20101eQ;aeQ3XQ;cQ;k!#;r+!&[M'9X!#;p%x!''f$;y!&\m$;zO2S;{!y\%Q;yQ7=!',B'!~rqs!tR'!vT'XO2S;|!+Xh+;xO2S;}!#N/-!#<vA1YQ!uF&Q;}!,PO+;y!#O50!#3xY{!#3x>{!#3x>{!#3x6fI!,pf$25fL!,pp%}Q2cQ3`Q2dQ1oQ;5Q1fQ5hQ5]f`!,q:F!s%+!$Sv2a!s/'\!s+$_!,qA$;~!'[k,G!$T+X9cf:!$Sn,:Q4u!&9b,!$TP-:O2S<0!sT2!s2+!%pU3!s+%;?!sW0!-hQ-3Q!&:5$!$w?_!'p@/6Q4{O1!,omK!%oB[!#YdD!$U<F!%9B-!/[g&O3S<1!u54MO8!->F[!tXF!,lm/NQ58O3!&5U%3m!&5U%!vpJ4J!#[E+:!u'G!#\bD!$5@@mQ5jQ!&>\'!srC!$W:D!$VFf!$Ug,!wCL!,CX+VO2S<2O3S<!'rp6!$VRr!s+$hi2i5__x1!#pn$i!s+$!,#mE!s%+13!,n_&<4!$V]%1W!-mO1!#:]+4]f5!&7O'8!'_b$<!&8Z$!#90&f=!#8>19p!$W%%<O2S<6!#8T&!$W/$Q5HO3Q;BQ9sQ;CQ;D!#KC+:!'@%%!#a<C!s+A!#aZH!$W-4i!#C4$!s+$!,%\%!#a{&;x!#a~+!&7~$i!$W-0Q;yf@fEfOfUf5fifsp!$V}?!%v7@!#Ab$!#At$!$'E~!$'E~!$'E~!$'E%!s+$!#oV%!+2N28x!#HZ%!&v%313Q8|!sC/!$Wk~!$Wkh3Q4]Q5S!#DJ+S<7!#AS=!sC%!#AS9!sC%!#Ws~!#Ws9!%O1Y<3Q2sQ!&bt+!#O;I!'+>2=O2!&Ni%!#ONW!%OX%!''}$5V!&c^%O2!#Od+=!#Od;f0Q13Q5V!,sd$5Sf!$Qx|!&Ct~!&Ct~!&Ctd6@f5!&ce$6O6!#P'/I!wl%9F!#P$&!#O'%7>!#O{'Q!#Ov+bO3Q!#Oq/Q!#Ol+bO3S<8!#Ol'<8!#Ol5c!#Ol$eQ;j!&D-/!,NU&Q9Y!}x&9!#4L+XQ;|Q<9!#dr~!#dri|!#NR>|!#NR>|f!${>eQ2!#N@H!#N%/q!#N#>!&_K~!&_KN!&^hD!#G5g!'S%C!'Rb,!#hAFn!#Ft9!#Fpo!#F[H!&;S$9qQ!&Wv$5BQ96Q97!#FH+5GQ4Xf9!&Vj%!#E<W!#E0T!#D|7!&V/Ggfqp!'Q=~!'Q=/!$@D~!$@D~!$@De!#6r~!#6rf<!'Q,><!'Q,><9f!$5#v!+O;4pQ8Y!#]bB!+94-hf7!%2,14!&p+%O4!#75~!#75n!%,V:QQ9j!+9Cg4!#7/H!&iX$!#FT,!#7,uO!xx<!$74$3tQ!-G-&!#U<%4Q8cO3!+7S'7!&gT&9p!+K+&!&g+&7!#V[$<5O2!&fz$23O2!#7;{!+K%9!#7+%!#7#1p!+K-2?!v\$!$Y7~!$Y7~!$Y7~!$Y7\!&>S&!#I#+z!#I#%y!#I#2E!#I#6d!#I#=dO3S<:!#I#+:!#I#5e!#I#$i!$Fg%12Q!$-Y$!'X#&;fO2S<;!tZ&S<<!tx&6u!sA&=!{Y$zg01n^S<>!&@W-8yO1S<?!'yn$2{O3S<@!#r7t!#~'t<<!#9i><!#9i><!#~'`Q2!#VYnxQ;!/n>E;n!#VIO!xd%AO3S<B!#6y0!,wFJ5rQ;!,w<%;p!#V@'!s~%!+p?$!#VE0!'[^%!#D1%!sx%!#V:~!#V:~!#V:~!#V:Z3XQ<=Q<@!#D:~!#D:i=!}O?=!}O?=!#D:`!}L4!#C@%!}Q+!|Q@7kQ3LQ<A!#rX&!|4:!tt$!s1$!#LP~!#LP~!#LP~!#LPYg01o!$Ca+8yQ5pQ!$9$~!$9$j!'eK%y!,/~$<D!#^u%E!{h?E!{h?Ef!$9>~!$9>d!#9^$9:!#i%&!um$FO3S<G!$9WdQ;o!sx$!$9X~!$9X~!$9X~!$9XxQ7wg0213S<H!,k]'5p!$6=%!'6=$!xR&IQ81!$Pq%<HQ7sQ13g021M!s]+!sU'!'Lm%!-YG+!,8$'!#:Y~!#:YiI!}o?I!}o?I!#:Y~!#:YB5;Q3LQ<F!#:YCI!#:Y~!#:Y~!#:Y~!#:Y`S<JO4Q:!-uV&8yg021oS<KQ3If0O2S<!$`Q%<L!#8z&tO2S<MO2O2p,4W320f1g02!ye%!si$Q!sd%1O2S<NO2S<O!sg$NQ<MO2S<P!#Hf$!s<,D!#O]$QQ7~Q<OQ<P!sB,!tA%!+Uu,7rO1S<RO2S<SO2Q82Q<OO1!+VK@<NQ<N!~8&<NO2Q<MQ<S!,E\9]!,E\E]!sV'!,E\4]!xo%!,E\38y!u?$!sW%yO2Q7tQ<RQ89OBO<O6f0O4Q<!,`|~!,`|j!xR1LO2S<T!y8&TQ<;O2O2!#44=!se2QO2S<U!se&U!se-!#4V9!se2VO2S<V!se&V!se-!#4x^!xH%!#?i2!#e+$Hf!#51'!#duD!%m/V9:Q3LQ!/Ua+<W!sVA!,/m$<G!$'A4!tL:!swJB!#SwK!s+$!vU'!wf%9<f!0o2$f1Q4]Q9<!#<s%XO!$j&&3Q;of!s3$0f2Q<C!#T=2!#bK$f0!xV&!&k]$FAfa!$']~!$']~!$']~!$']`i2j3Hx!tk%jO2i2k2H!,W2$k!#5E$O8!$rn,!$Tq$!+0x$;f!#Fj%!#7v%!#`4%Q!#`/09GO1S<Yg023@Q4cQ;f!'PD$1!#`>%!#b]%!#b=0gO4!#be4h!#be=hO3S<Z!#be+Z!#be5ie!$u@,g023`!&z+1:i!su%O2S<[Q;`Q3~Q<[Q;b!s/'d!s/'hQ2eQ<[!&li+S<\O4S<]eQ<]Q6BQ:i!s%$jQ2iO2S<^Q88O2S<_Q<_Q:iQ!s7$p-0f0!sM+p-!#<6$4oS<`p,3RNGQ:lQ:FQ88Q!,I,,f1O2f0O2O1f!,Yp%l1si2m1k!z2$12a!#?[$12l12m!s:&>!s:'a12c!xE$>S<aQ:l!tX%!t7$jQ2i!$nF$O4Q5pO4S<!uo%_!sN95X!sN+c!sN?74!sN+d!sN<7<Q5VO4!'o3+S<e!sS=;Q11O4!'LR$<f!sN&!t|+<b!wd$_O1S<gO3S<!y3$iO3S<jO3S<kO3S<lO3S<mg026:S<n!w6%!+A]&!#Tp%7tp,3FpF!,[9&tO2S<oQ<J!#=<~!#=<k99Q13Q<DQ9>!#B=$!&/6><!&/6><p!#<Ae!#U%=!#:G89;!$?[AGQ3LQ!+Cb'!+CdG2Q9=!v4$XQ9D!#9j%!+C[~!+C[%!#t&~!#t&~!#t&d:Q!#4z4<Y!~l$O2S<qeQ!s&&S<rQ6B!}t$aQ<cQ<lQ!}L4!,vG$!}L+!}A~!}Ar!+WI&5Y!$Ed&Q5Y!#[q$!}S'!%jZ><!%jZ><s!}S~!}S<!$\2@<!$Y}6XO2O3S<t!#U;'!#`6D<tQ<F!'lJ%!~FR!+X_+5XO2S<u!w@+<u!w@&!~_~!~_~!~_~!~_~!~_0!,bG%O2S<veQ!s&'!~\,dQ<k!~\5!,7?$!~\~!~\~!~\$8l!zB+8l!~\1w!~\?w!~\?w!~\~!~\n74!~\%x!~\Ox!~\f7!y}$!+}K'Q<y!~\~!~\~!~\~!~\~!~\8u!~\+zeQ!s&'!~\,eQ<j!~\+Q4]Q1]!$Zl$15Q1CO1S<{Q;z!#k~'7s!#JR'1S<|p,4FpSs!#`{&|O2!$ar~!$ark!#n<&!,`_+<!,{c><!,{c><}!#l:~!#l:H5;!#l:C}!$#m~!$#m~!$#m~!$#mb27KS<~p!1UK&!-Jm+1O!+bB$=0O1S=1!s<%!sN$4]Q4X!sF$]O2Q!1Q?&OO2S=2!/9X%000Q1E!s|,1PQ!$>I'=!#`T$Q=!+cs$!#`U&g027lS=3!s[-0!tS&2S=!#\<$!s7$!sf%3!sf$1!sf08SS=5!sf,=!$F6%Q1]!uA$!sN+99S=6!sN6=2p,1S!u7,]!s;%!~v$~!%/;'!v&'Q;x!v%,;y!v%$!sK'S=7!v$0!sc+!v#07!v#&7!v#0Q=3!t:,!un/!+13%=7!un0Q=5!sU,!u@';y!uh-Q=6!sH5=7Q;x!sH+;y!s:&!ua%!/[J%!ua,4f!ua,5S!ua%!/[o&=8!ua1!sc'!ua08!ua&8!ua4!t:+!ua/8!ua&8!ua4!sU+!u?'5S!ua2!sH4=8Q4f!sH+5S!s:&!ua$!$xL&3E!{b/3E!{b&9O!{_+!sN%!u|%3EQ3F!{b&!sf,S=:!{e2!t&-3_!v+-:!v+&:!sB$!v+-!sY010!tW&!#ix$!s4$!sa%3Q=:!v83!sa0=9!u@'F!v<1!sL9=:!s>&!sP+3F!s>%!y#&!%8s&!v@+23!v@&;O1S=<!s<&9X!v?&23Q1\!%:}'==O2Q;x!y=1!sy'2!xf$;}Q10Q;x!$A_/Q=3!%:=+0!tB&2S=>!v-&23!s|$Q1!|?%!y@2!s`'=;!u\'=!y@2!sH4;xQ9X!sH,=!s:&!{{+!sT%<!{{3!ud%!-mq&=?O2Q6@!{{4!ud-7UQ10Q6@!ud4!t2+!uY-6@!uY%6@!{s7!uY2?!{s5!sH'6A!s='?Q2i!tL$!{h%!1ZQ&!#8J,J!xL&@!{f,2sh!~b'JQ1\!s],S=AO2Q2M!{b2!s|+2<Q30!{H-!s?+10!t7&!{F'1J!sm$Q13Q2M!{F5!s_+=@!ue'A!{D3!sJ52M!'ao$!sL+A!s<%!ut'1!1ds$!us-t!us&BO!#;<5tQ!1jA&tO2S=CO2Q1x!#;<5t!uW&!1f;%=!/xT$y!s:$x!s:$!~U0!sY/t!v20t!t-$Q13!s^$!v23!s^'=!&`a%Q=C!v13!sI41x!#;,/=C!s;%!xT%!#}S74]fd!%5,$=EQ4]f!#H-$S=FO!#M<&=F!#Ga$4]Q=EQ<{O2O!#}mF4]f!%6-%=GQ4]fb!s3&H!t#,H!t#,G!t#0!#~/?4]fn!sr&IQ4]fg!s3&J!t#,J!t#,I!t#0UQ2XfDQ2ZQ2[Q!1`-%!wv$Q=DeO1!#7n'f?O2S=KQ10f?!sH&fL!s]1!1T$$2<!s]0G!xV$fG!sE&fT!sZ0!#uu%24eS=L!s]/!#AI$fO!sH&f\Q!sF1!/tT$fW!sF'k!tY1O!s}$1PeS=M!s]/!,L]$f!#;{$O2fsQ!sF1n!sF%n!sF'{!sF2v!sF%v!t0+!#MS,;EQ;GQ;HQ;I!#M_/!#MG-!#M_-!#MM-!$EM;!#M;,!#MS,!&jXG!s%2!,|y%29_g02:KQ2iQ4!s1$lQ2iQ!+]4$15Q4D!,sg$7Q!+]G+!1zE'?Q!0`0/2O4O3Q8e!%Ib0!s]+!#Nh$=N!+]W%6\O2S=OO3S=P!sX0=NQ8UO3S=Q!%J3%!0='9tO2Q!0d62Q4FQ8WO3S=R!s='!t;%]O2S=S!s:&=O!t?3!sL&ZO2S=T!+_Y:6QO2S=U!sE+9bQ4<!%jH0!-$N&!u{+!uR+!si&YO2S=!-=p06UO2S=W!s:1TO2S=XQ=Q!t$+!sy+4=!u43!tb$9`!vJ=7rO2S=Y!->v$=Z!vP3!0d'$!tM/^O2!u7'W!vJ:SO2!+a|/!ss$=YQ4r!v18!%3t$~Q2f!y83!sy,[!sy-!vC3XO2S=[!sY-r!v8G9`O3Q9a!sM1!xv+4<!z$$!sB%8X!tg=_!tg/!v/'=X!t6-aO3S=\!uh'!wJ'!zD+!w:,!sw%`!v~+!x3,S!t1,T!sC4[!zS5=X!zg<R!t~-9`!wb-!zm2!wh3!s$$!$uG+!%T,E;?!+Dx/!+Dg0!sO/!$un&>!%T<%>O2O4f5!%TP/=O2f>!%TA-!%TC9<0!sM/f4!sk0<O2!0FD0f>!si1!sL$;!t91f>!'&\K!s=;!0h~w4|O2S=]!$:>&=^O!%SP\!/%PV!,Y|%tO2S=_!/%[1!uDI4OQ5j!#hr%!%TC$=_!%X>,x!+_Y$Q3k!&;`-!$zHX8]!tYA8\!,o\1!vg~!vg33J!v\X!%X%-4O!%X%-4y!%X%%!v}33J!0oR,`!v}&8\!v}O7!uVU=]Q2s!uV,!$ANB!srF!{g&_O2S=`!s}+!'-H8@O6!uO^=^!t}C!tE:AO6!u@B`Q2sQ!}v+!{B^:!%J3A:9Q2sQ!%_b'!{B~!{B5<1!{B2S=a!{EI8\!z|3<1Q4KO3Q:9!~ne6!/]hA6=!vRi!udK!#5a4<1Q3<O3Q6=!udN!t2Ay!/|4,!~e%9O2S=bQ5;!%d5K!#:=E=b!srJ!|`QB!|`DbQ!+xD-!tNF{!ud`3k!{B0!udZ4P!y0D!-YU9!#6>V<3!$#:+4KQ<2O3S=c!u8'!#9fE=c!yD$!sl,<3!#>H%<{O2!0W/=!s$3!%fep!s+$ii2n5__x1!1}c$ni2o!s5$!$[F$oi2p!s5$!t1%pi2q!s5$!1Ux$q!s+$!'>sT!s%21NQ4TQ!%fD&!#\8&BQ!/CC&!#\Y$f4!#^u'f?!+x|%!#^g'2Q9sQ10f:!#XA&=;!se2!sc$]f6!%h8':!%h8$=d!#ZV$4XQ23f@O2f<!t#/0f>!#_$,f?!sH$C!#^u'!%hS$?!sF$fEQ10fAf@O!#_=+12Q!#Zs'OO2O2S=eQ=0!tj+S=f!uT&@!#o{'f9O2fA!tS-=eQ!sM+<!sM,:!sM2!sn+cf?!#}a+O!1dO%!-Ky%fLQ13fA!+|J0AO2!sd&!#d2$!uc%!s@'10fA!0\/%!#^O+@!#^B%gQ4]fA!s3&h!#^O+h!$nC,4]Q=g!#^T'!xT/!s+z!%ke`n!s+$o!s+$p!s+$q!s+$!'D33L!v]&w!um$fw!y?$f\fqfwQ3Ep+01Ffpp+01M!%l?-f[p,1Sp+01Gp+01Nf:fafHfvf{f|fFp+01Lf!sc$!sJ$[p+01!0];03HSa!%>l$!2+?$!$$Q$!#~G~!#~G>Ai2r2H!sD%ri2s3H1!#4I$si2t3H!sp&ti2u3H3!#4]$ui2v3H3!t>%vi2w3H4!s@%wi2x3H5!#49$xi2y3H5!$i,$y!$3DBi2z3H4!'L;$zi2{3H4!,-h${!s`E|3H4!0f#$|i2}3H4!0fB$}!s`E~2r!uW%~i302q!s2$30i313H4!v2$31i323H4!wk$32i333H43!s3$!$aB$wi343H4!vR$34i352r!s_%5i362q!s2%6i373H4!tE$37i383H3!x;$38i393H3!x<$!s9%2vi3:3H3!tZ%:i3;2r!tL%;i3<2q!s2%<i3=3H3!t,%=i3>3H3!s@%>i3?3H!tl%3!%Ef$ui3@3H3!tr%@i3A2r!sE%Ai3B2q!s2%Bi3C3H3!tr%Ci3D3H!y{%3Di3E3H!yv%3!zT%ti3F3H!zy%3Fi3G2r!xp$3Gi3H2q!s2%Hi3I3H!#;&$3Ii3J3H!#;=$3Ji3K3H1!uy%Ki3L3H1!t:%Li3M3H1!t:%Mi3N2r!sY%Ni3O2q!s2%Oi3P3H1!us%Pi3Q3H1!u;%Qi3R3H1!tA%R!ty$si3S3H1!uN%Si3T2r!s2%Ti3U2q!s2%Ui3V2H!tQ%Vi3W2H!tP%Wi3X2H!wQ%X!su$r!s+$<i3Y1!s1$3Yi3Z1q!s1$Z!sB$!&[&$!w@%@!s+$!/zf$B!$:/7!,Lq-O2S=ieQ!s&'!$:4+fQ<i!%gS/!$`26f0!,&W%O!%g]&!$FD+1SQ1DQ9XQ46Q:2p,3FpS!$:D%:!#ko2!$:D~!$:DgGO2S=j!#sV=!sC%!#rr9!sC%!$:?~!$:?D!1Ja+!$:?:=j!,ao~!,ao~!,ao~!,aoa!$Nn~!$Nnn1SQ9X!#Bj$9YQ!-D\%=k!{X?k!{X?kf!%phe!%pkD!-t15!#l,$\Q4;!#jw,!sUB9a!#k^%!-tk5!%qL~!%qL~!%qL?!,M{f9!&:GO!$S_[!%r,'!sSA!%bQ$!-E9=!%r^yB!#QyH!%rg112f=Q13f9!#Ml&<4Q12Q4Vf@O2Q!'i;$!sE%]Q4]f9!#Q9$=dO2S=!$YL+=l!,Jx'9!-Eb^!#LqZ!,J`ehfrp!,J[8!#7f$!$WC~!$WC~!$WC~!$WC\!%c^&!#CR4!+zx%O2S=meQ!s&'!#D=+bQ<hQ!$nq/bQ<gQ<rQ:A!s8%!+zg2g02;MS=!$W~&!%#W$!$zK$<mO3S=oO3S=peQ=pQ2ZQ2g!$z_$=qQ=o!#V[$=qg02<YQ4\g02=fQ;ZQ2e!$~}%:jO2O1!s6$jO!0<{%g02>oS=rQ2!0<l&Q2eg02@OO1O5S=sQ75Q2{!sS$z!s/H7C!sr$z!+np-S=tQ3~Q8I!tH$g02AZS=uQ6{!tU%!s>&Q=uQ76!s94!/u#&!sQ4H!uC%!s9&!%&E,=vg02Be!&oP,!1+h-!s5:!0:X$S=w!$29,!s$2S=xQ:mQ;[g02D7Q2iQ6EO2Q<\O5S=yO7S=zQ!wi%{dQ={g02DWp,2fxQ4\Q!vi%=tQ=v!sk%Q<\!+tJ$6EQ6FQ6GQ6HQ=xQ8LQ=xO1S=|p,2Mbg02EhS=}g02GB!0<m3!uF/!-`60!u?A~O1S>0Q3~Q:jQ6P!$^e$!s4,!$^k&!s9-6!s407!s408!s409!s40:!s4/5o!s40p!s4,y!s/'~Q5~Q70g02HQQ:g!0,c$>1Q6MQ9^O1O2O2S>2!sT&7;!st,6T!st+70Q6}Q1Gg02I_Q3DQ:fQ:eO3S>3O2!vb$LO1O!sk'6j!sk-W!ta,q!s=-Y!u-/6Z!s40[!s4+:e!s/'d!sF-^!tf,:Q>3!#9v$!sE,`!ss0a!s40b!s40c!s40d!tE,g!t-'H!sF-g!~J,O3!s$aS>4Q3~g02JmS>5g02L9S>6!&yF%5pQ>2!&|S$>5Q!s=/!x:%>!&Zy%eQ>5!tY%S>7Q44Q7G!u8%!'#B25Q4CO1!&}M'!'#6715Q4?!sK-!'#;-4E!sb,!'#&&!&~q7!sO-!&~q-15Q4B!tO/Y!sK345!sb8!$h=&!sB86!s=97!s=98!s=99!s=9:!s=85o!s=9p!s=86Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=%!'/&6!s$c!t:$_Q7@!s/'>!s/'E!s/&;gQ2eQ;_O1O3S>8!s],!%A_$;_O2S>9Q!'-F$!s_%7@!u;%!s=0>!s=%2eQ>9!#Q<%>8!sn&<_Q:jO2S>:Q:l!s4%Q<fQ7H!sn&!s=/e!0Ly+!sB4dQ76!s=6cQ6{!tI&:!#6k,9S>;Q:D!#CS%2ZQ:ig02MES><Q2g!,=h$2S>=Q:lQ!s9,Q!s[$O4S>>!#CY$>=g02NT!#?&+2{!#?,%=yQ!,>X&8Q>>O3dQ2|!t7$FQ=|O2f6f5f4f3!0+@$=qQ=o!s+$!#E6+f0O3i3[1lpB013[f1Q=zf0O6ONQ8Fg02O[Q:IQ:FO2S>?Q>?Q12g02PGS>@Q6Ig02QRQ>;O1S>Af0!#u$$8GQ:IO1S>!$Vz$zg02R\S>Cf0g02Sig02U7Q:mg02VEO2Q>AO2O2Q7CO3S>DQ!,;k&f!'~L$!,;t%f!vG$EO3S>F!#N:+3Y!t]%WN!%H1->;O4S>Gg02XXS>H!sA$3RNGg02YfS>Ip,2fx!#BW$!#B@%Q=}O5S>JQ!sC&f0!,9;'g02Zm!uX$O2O1S>Kg02\5S>L!,8g$Mbg02]B!sG%3S>M!sq$O4!#Pd$S>Ni3\1R!vz$\S>OO2Q8FQ>?Q>O!s/'?Q12Q!tt-Q!tU3!#C0$Pg02^KS>QQ>Q!u&%<?Q9~!11v$!+2u%!,A^$2S>RO2O3S>S!sJ/Q>R!#eh$>T!sD%U!ty&Q1!,@$+f0Q:WO2Q8LQ1\Q3F!,6u&!s^$V!ux%W!,D#0f0!,C|,xO1S>X!,A}$>Y!so%4]Q1w!sr$5Q18!$S\$L!sq%Z!sq=5OO1S>[!sq&\!sq$!,lC$1O3Q!yq'Q>Cf0!}D$B!tT-^O1S>]!sa$!sB31`O1S>^!sB/>Y!sK'W!s8'\!~$$BO1S>_!#4z,!zc'`Q!zC0!/^?%O2i3]2R'!x[$]S>aO2S>bf0!xT$N!xT$@!z]$Af!#~9%>BQ!{W/3!{W$>E!$#O&!{H+Q>G!y8;1Q>KQ!z40Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q>PQ!}j75}Q5~Q>RO2S>c!}F%d!sD34]Q>RQ9^O2S>e!yx$3S>f!t@&S>g!%gO'!tK<!,G0'>0O2O1Q!#4d+Q>7O3!u3B>!u3$!t?'!w=%ef0O1Q>gg02_SS>hQ8G!s8$8Gf1!$aW$2}Q8Gf2O1f1f0!,T_'<Kf3f2O2!s/%1!uB%i!sz%!sI,!#8A$!s/$!,xg'8Gf3O1!sA$!xi&S>jQ>i!sB&4O1!t$$!sB&g02`!sS$f0O3f0!#oZ/!s-%0i3^2b2!}\$^i3_2b1!s2$_!vk$cS>kQ!uM4>j!z,$^!s+$_pB1!sO$lf0Q3IQ:HQ3IQ=x!#4Y%mQ=|!#wX%=x!$1f&!%b?$Q>m!uU$!sV$|O2O3dO!#`9$BS>n!{R'!su,g02`US>o!s7%O2dO3Q=|O3S>pQ3B!#=z$Q:F!x-1!#:},f0!#:|-q!xG+@!xG0i3`1b!uy$`f1Q>mf0O6!sy<Q>m!sz/r!sz+?!sz0Q>kQ!v>2~!v>&sQ>P!v>'~!v>3s!v>+>P!v>2t!v>1~Q:KQ!v9&~!v9%>PO3S>u!v9&>P!v94!t|,Bf0!{@/!ur's!ur5!sZ,AQ>s!uX-9|Q>?Q>afBQ3X!|Q;B!v4$!#<X7B!#<X$>WO3S>v!sA2>YO2Q>ZO3S>w!sA3!#;R1S>xQ>BQ>`!sK,D!#6&6ZS>yO2S>zO2S>{O2Q>nQ>pQ31!vE$m!vK4!yE,D!u;0!vL%Q>tQ>u!sd's!w1>Ef0!sc4!1W&$>e!s+$!s]:!w4$QQ!#5m3!~x$2!#4k'!}l$Mf2Q>Tg02a8Q>RQ1!2F'&!x;=D!t,;Q>TO2S>|O2S>}!#5y+!u$&c!u$>F!sy'!#8:1f0O2S>~O3Q<?Q!sz-!u0&0Q>RQ61!u-$!%w<~!%w<l62Q>!'\%%>R!1>+%S?0!#{<=!sC%!#{<9!sC%!#{<_Q!#{3=!'<:48UQ4sO!#zV&!#zT+S?1!$fu=8g!$fc16<!2QV57!/or&?2!#{>~!#{>&!+g?D!$ObV!&l@$!%xl+?!&lx+8_O8S?!2$kZ!$Or@KQ!+h;/3=O7S?5!t9C!#{S@zQ5j!u@/!/qNC!ub-!sH:!2N/,!u]W!1I9%!1T]&4KO3S?7!#}DG?7Q2sQ!1I</!#}Bw!&`sB5BQ2@Q9p!#{Q-S?8Q3t!-JE+?9!#34$f5!3AY$0f4!'iW%S?:!#>3$f8f6O3S?;Q9pQ!/D$$>O2S?!&YN'2Q4cf8f9O2S?!+h[%?=!1J}2!s+M!&aTR!&qZ3Q2Mp!'7L$cb!+gT1p+01M!+gU4O!$>V$!#|~~!#|~~!#|~~!#|~Z!#=k=!#>r'S!#<Y1!#=U&|Q!#=U<G!sc1~!#=>5TQ61Q>T!#=>~!#=>r!&5J%>T!#=>'!+i=>?!+i=>?>!#=>y!#<e,!#;|~!#;|N!#;$D!#:7D!#9b~!#9bU?7!-]^$??!#9bH?!#9b~!#9bL?8Q?9Q?:Q!#8u$!#8k0Q?=!#bz$?!3b_$Q?@!#8m~!#8m`N!#8m~!#8m~!#8m~!#8m~!#8m2!#N_$!#QA&f0i3a3HmspB213a!s+/Q>P!2$t,=|!s3-3XQ>vQ>{g02b]S?A!#T{+HQ:IQ:V!#W=%!s2$O2dO3S?BQ>BeS?CO2S?D!#mo-c;S?EQ>4Q?CO2O2O1!#k>&WQ!#k3%?Ff>Q?CO1!#r2%?F!1a&&:FQ?DQ?FO3!#X>%?FQ:F!s@%f0Q>WO!}@$3`!$VM%!%TJ$!s_%!t4$f0!t3&!sR+2M!t4&>WO2Q3WfVO6Q:GfCQ:WO2f0O6i3b1A!vB$b!v$$wQ>zQ!u{4>X!u{,>X!u{&G!u{%HO2S?I!#bw+!uv&H!uv,!#mE%!uy%!#m@&?Jf>Q?H!u~,J!u~/IQ?J!u~,J!u~0Z!u~A!t<$!v%&!t;&!sZ+!v-,Z!v-2>Y!v-%!v%-xQ>y!v%6[!v%-[!v%&K!v%%LO2S?M!v%4L!v%+!#[%%f>Q?L!up+!#[@+2S?N!uz,M!#p-/!v%%!s8+!v0/!sM-!v7&?N!uL&\!uL/f:!&?j&!#_j$!|'%2B!s2/i3c4__rc!s:$c!su$ai3d4Hinv!s4$d!#3F&11!#3F40!sh$e3Hfr!sS$e!sSEf2H!#vK$f!sRC!sL$]!#4m'!sL-12`000i3g1e!u-$gi3h5Hacc!~h%hi3i4Hac!uK%ii3j4Hsok!s4$ji3k3Hfb!s3$ki3l3Hv!s3%li3m5Hpin!sk%mi3n4Hsc!$bS$ni3o3Hs!sx%o!#xG<!#e>-8Lg02dEO1!#eE+!#4w'!#xe$rO1!#b990Q?B!#b9%!s>3G!#b6%!s>3K!#v_K>]!{9-]!#eP$!sF0^!sF-^!sF/?G!s/'B!s/'KQ!#v_5!#v\9!x@%O2ei3p2E!#45$pi3q2E!$gS$qi3r5C456'!s5$ri3s2RL!s2$!w[%si3t2Cl!s2$ti3u3Hh!wY%ui3v2SR!s2$vi3w5Hcb6!{[%wi3x4AmS!sz%xi3y2H!#jK$yi3z3Hi!z,$3zo").
Qed.

                                                                             
  Lemma icl_r16_bad : i = 0 -> cb <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B16) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_X16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 (bits - cb))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ cb)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 23]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hi0 Hb. pre. pose proof H16 as H16'. rewrite Hi0 in H16'. unfold icl_B16, icl_X16.
    symF_open s6a_segs (CFG [] [] [] [icl_X16] []) 20%nat [true; false] (@nil (option expr))
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat); (20, EVar 34%nat); (23, EVar 35%nat);
       (29, EVar 36%nat); (16, ELit 0)]
      [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^24); (35%nat, 2^64); (36%nat, 64)]
      NoRegions [FA; cb; sh; hold; bits] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1c10))) Mb s6a_rom) R' HR Hfr Hms.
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
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R16X" G end.
    exists R'. split; [hms Hms|].
    split; [rgb HR (23%bv : reg) SR|].
    fr_done Hfr.
  Qed.

                                                                   
  Lemma icl_r17_body : cb + 3 <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B17) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 (bits - cb - 3))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ cb / 2 ^ 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((hold / 2 ^ cb) mod 8 + 3)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - cb - 3)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 13; 14; 23; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hb. pre. unfold icl_B17, icl_F.
    symF_open s6a_segs (CFG [] [] [] [icl_F] []) 30%nat [true] (@nil (option expr))
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat); (20, EVar 34%nat); (23, EVar 35%nat);
       (29, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^24); (35%nat, 2^64); (36%nat, 64)]
      NoRegions [FA; cb; sh; hold; bits] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1bdc))) Mb s6a_rom) R' HR Hfr Hms.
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
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R17B" G end.
    exists R'. split; [hms Hms|].
    split; [rgb HR (23%bv : reg) SR|]. split; [rgb HR (13%bv : reg) SR|].
    split; [rgb HR (30%bv : reg) SR|]. split; [rgb HR (14%bv : reg) SR|].
    fr_done Hfr.
  Qed.

                                                                    
  Lemma icl_r18_body : cb + 7 <= bits < 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl4a.icl_B18) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 (bits - cb - 7))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ cb / 2 ^ 7) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((hold / 2 ^ cb) mod 128 + 11)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - cb - 7)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 13; 14; 23; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hb. pre. unfold icl_B18, icl_F.
    symF_open s6a_segs (CFG [] [] [] [icl_F] []) 30%nat [true] (@nil (option expr))
      [(9, EVar 32%nat); (21, ELit 2147450880); (14, EVar 33%nat); (20, EVar 34%nat); (23, EVar 35%nat);
       (29, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^24); (35%nat, 2^64); (36%nat, 64)]
      NoRegions [FA; cb; sh; hold; bits] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1c90))) Mb s6a_rom) R' HR Hfr Hms.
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
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-R18B" G end.
    exists R'. split; [hms Hms|].
    split; [rgb HR (23%bv : reg) SR|]. split; [rgb HR (13%bv : reg) SR|].
    split; [rgb HR (30%bv : reg) SR|]. split; [rgb HR (14%bv : reg) SR|].
    fr_done Hfr.
  Qed.
End Body.

                                                                
Section FillC.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S cp i nn : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp.
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nn.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hc : 0 < cp <= 138.
  Hypothesis Hi : 0 <= i <= 316.
  Hypothesis Hn : 0 <= nn <= 316.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis C432 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 432) 8 (S + 156).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.

                                                                              
  Lemma icl_fill_go : i + cp <= nn ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_F) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_FL) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 320
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hle. unfold icl_F, icl_FL.
    symF_open s6a_segs (CFG [] [] [] [icl_FL] []) 20%nat [true; false] [RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (13, EVar 33%nat); (16, EVar 34%nat); (17, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 139); (34%nat, 317); (35%nat, 317); (36%nat, 2^48)]
      NoRegions [FA; cp; i; nn; S + 156] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1cbc))) Mb s6a_rom) R' HR Hfr Hms.
    6: symF_cut_acc.
    6: ((lazymatch goal with |- symF_todo _ ?G => change G end; cbv beta iota; symex_cbn; first [acc_pick | try symexF_acc]); try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    5: symF_cut_sok.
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
    5: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    4: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: symF_cut_sc.
    3: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    2: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    1: (symF_go; try symF_tag 7%nat).
    all: try (lazymatch goal with |- symF_todo 7 ?G => change G; (try symexF_acc); (try side) end).
    all: try symexF_acc. all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-FGO" G end.
    exists R'. split; [hms Hms|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (14%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

                                              
  Lemma icl_fill_bad : nn < i + cp ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_F) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_BF) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros Hgt. unfold icl_F, icl_BF.
    symF_open s6a_segs (CFG [] [] [] [icl_BF] []) 10%nat [false] (@nil (option expr))
      [(13, EVar 32%nat); (16, EVar 33%nat); (17, EVar 34%nat)] [(32%nat, 139); (33%nat, 317); (34%nat, 317)]
      NoRegions [cp; i; nn] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (AddrAU.f_inflate + 0x1cbc))) Mb s6a_rom) R' HR Hfr Hms.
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
    exists R'. split; [hms Hms | fr_done Hfr].
  Qed.
End FillC.

                                                                    
Section FillT.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S j rem lv : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H14 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 320.
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw j.
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rem.
  Hypothesis H30 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lv.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hj : 0 <= j < 320.
  Hypothesis Hrem : 0 < rem <= 138.
  Hypothesis Hlv : 0 <= lv < 65536.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis C456 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 456) 8 (- (S + 168) - 1).
  Hypothesis C472 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 472) 8 (S + 168).
  Hypothesis WL : forall y : word, S + 168 <= bv_unsigned y < S + 808 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in H25; pose proof AmS as AmS';
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Tab1a.ia_shadow_of_range (S + 168 + j * 2 ^ 1) ltac:(lia)) as RL;
    rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.shadow_of_div in RL; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in RL;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.cell_neg8 Mb _ (S + 169) ltac:(replace (- (S + 169)) with (- (S + 168) - 1) by lia; exact C456)
                  ltac:(lia)) as C456'.

  Local Ltac walkt C dirs :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs C 30%nat dirs [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 37%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 38%nat); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.RVal (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 0)]
      [(9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (14, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 320); (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34%nat);
       (30, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 320); (34%nat, 139); (35%nat, 65536); (37%nat, 2^64); (38%nat, 2^48)]
      NoRegions [FA; j; rem; lv; 0; 2 ^ 64 - (S + 169); S + 168] NoVals F0 F0' RNG
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x1cdc))) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R' HR Hfr Hms;
    try symexF_acc; try sh_rd; try sh_sep; try sh_sep1; try side;
    lazymatch goal with
    | |- exists (_ : bvmap 5 word), _ =>
        exists R'; split; [hms Hms|];
        split; [rg HR (16%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia])|];
        split; [rg HR (13%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia; lia])|];
        fr_done Hfr
    | |- ?G => idtac "LEFT-FT" G
    end.

  Lemma icl_fill_trip : forall (more : bool), more = negb (rem =? 1) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_FL) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if more then icl_FL else icl_FE))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 168 + j * 2 ^ 1)) (Z_to_le_bytes 2 lv)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (j + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (rem - 1)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 13; 16; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros more Hm. pre. unfold icl_FL, icl_FE.
    destruct more; [assert (Hr : rem <> 1) by (destruct (Z.eqb_spec rem 1); [discriminate Hm | exact n])
                   | assert (Hr : rem = 1) by (destruct (Z.eqb_spec rem 1); [exact e | discriminate Hm])].
    - walkt (CFG [] [] [] [icl_FL] []) [true; true; false; true].
    - walkt (CFG [] [] [] [icl_FE] []) [true; true; false; false].
  Qed.
End FillT.

                                                                                                                 
            
Section FillE.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (FA S j nn hv x : Z).
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis H15 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H10 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156).
  Hypothesis H16 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw j.
  Hypothesis H17 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw nn.
  Hypothesis H26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hv.
  Hypothesis H28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw x.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hj : 0 <= j <= 316.
  Hypothesis Hn : 0 <= nn <= 316.
  Hypothesis Hhv : 0 <= hv < 2 ^ 64.
  Hypothesis Hx : 0 <= x < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 544 <= S.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544.
  Hypothesis Zs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb S 7176.
  Hypothesis WS : forall y : word, S + 156 <= bv_unsigned y < S + 160 -> Mb y <> None.
  Hypothesis W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mb y <> None.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544.
  Hypothesis FpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis FpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma icl_fill_end :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw icl_FE) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if j <? nn then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_H else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Cl1a.icl_E))
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 156)) (Z_to_le_bytes 4 j)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 x))
                       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hv
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 19]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_Cl5a ()) [] "#+akp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,3AmSg003Ip,1Sg001aS10g002?S11Q!s%$g004aS12Q!s7'!s%-2Q12g002dS13O1O1S14O1S15O1S16O1!s$'S17!s1,8O2g00_Yg00^_S19p,1SQ10!sy/Q!t<,!s}&:O1S1;O1S1<O1S1=!ss'>O2S1?g006JS1@!sm'!s[&A!s6$2!s6+BO2S1Cg0000S1Dg000LS1EQ1AO2S1Fg001ES1GQ1EQ1BO2Q1DQ1Eg005mS1HQ1A!s<$S1IO2S1JpB1!sm$K!s/'LQ!sa&!st$Mg0072S1Ng007NS1O!sf%f1O3pB0000i202HapB0120S1PQ1MQ1N!si'!t1$Q!t$%pB1!sI$RQ1@Q!uI&!vE+!w4$SO1S1TO1S1UO1S1VO2Q1F!sq'V!u?'Q!u:&VO2S1WO2!u-'X!s/%!tO'!tw%V!tw,!tq%!tn1!se+!tk%g0082S1Y!x8%!u3$Z!sQ%p,1SO2S1[Q1Q!s8%g008cS1\!sR-]!st-!ta$^!ua-2!y$1!x8&_O1S1`!s2%aO1S1bO2S1c!un-b!un3!sH$d!un,e!s/'f!uq1b!uq3S1g!ut1d!ut1S1h!t~45!ti%iO1S1jO2S1k!ti-j!ti3!sH$l!ti,m!s/'n!ti1j!ti5o!ti1l!ti3pg009@!|q2!|[$qO1S1rO1S1sO2S1tQ1[!sl'sO2!ws+:1S1u!sf%!sN$vO2S1w!wv1x!zY11Q1r!uv%yO1S1zO2S1{!uv-z!uv3!sH$|!uv,}!s/'~!uv1z!uv4!zW3|!uv221Q1YQ1?!z$%2!uM&Q1?O2S23!zS+Q1\!sK,4!zM225p,3Hhvg000jS26!{@'2hvO2S27Q1D!s3$!tL$S28O2S29Q26Q27Q28!s/$3!uf$?!|G$O2S2:f0!sD%p,2HxQ!sz,1xO2S2;!sy$1x!sx&<O2S2=!so$;Q2<Q!se%;Q2<f<g00:QS2>g00:kS2?g00;QS2@!uK$AO2!~j$eS2AO1S2BQ1}f@Q!s3%CQ1mfC!s3&DQ1efG!s3&EQ1XfJ!s3&FQ1Kg00><S2Gg00<2S2Hg00<RS2IO1g00=>S2JQ!s3&IQS2KQ2Gf1O2S2Lg00>ZS2MQ2G!sE%oS2Ng00?\S2O!s;'@GS2Pg00@fS2QQ2Qg00AFS2Rg00JSS2SQ!sQ&Q2PQ!sG$Q!sB$?8S2T!sB:AfS2UQ!u#$BQS2VQ2GQ1EO2S2Wg00C4S2Xg00K[S2Y!sA$3O2S2ZO4g00D\S2[O7S2\Q!t,9Q!t$$Q2ZQ!sk$C[S2]!s7$!t4%AO2S2^g00D>S2_Q1aO1O3O4Q!s{%`O7S2ag00L>S2bQ2QO1Q!uX9!tLBWg00PhS2cg00aCS2d!tb'!tT%>O2S2eO3S2f!tJ+g!syBfQ2XQ!uB&^Q2_Q1U!u2-O7O8g00E<!si,RO2S2hg00E^f0f2Q!zD$FPS2ig00G0S2jO2S2kg00GPS2lQ!s>%jf0f2O2Q2jO3dg00H!wd&f!t:$S2mi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!~p$4!u4$6!#3e$f0O2S2nQ1Df0Q1dO2S2oO2S2p!}#+Q19f1!vL&qO2S2rQ1DQ2q!}_&!#3Q,4f0p,1Sp,2HSO2S2si257__arith!tV$5i268__sat549!s8$6i27!s8'7!s8$7i28!s8'4!s8$8i29!s8'2!s8$9i2:!s8&3!sn%:i2;2H2!uV$;i2<2H!ub%<f1f0O2n200100001012!s/$00i2=1a!sc$=i2>2H!#6,$>i2?1H!s1$?!sb=!s]'@!tT'!u2%@i2A!s8'8!s8$A!tl'B!u8'!sb%Bi2C!s8'1!s8$C!uP'D!s>'3!s8$D!uz'E!s>'5!s8$Ei2F!s8'6!s8$F!v^'G!s>'!tR%G!s+$6O2!xA%g00bIS2tg00c\Q1?O1S2u!#9d$2u!#9d&!#:C'SO1O1S2vO1S2wO2S2xO2O2g00I5S2y!y`$u!yf'GQ2tf0!sq$f0Q!sP%i2H1z!vm$Hf0Q19Q24!t+-!s%J2!s%CT!#G`&!s$QS2zO2S2{g00e5!v%$O6!u@+Q2{!v4&{!uB$S2|O2g02ecp,1jp,2nn!s6$fES2}!#:'$!s<'S2~Q1G!s3$p,1jO2S30g02fi!sJ/31O3Q31Q2iQ2}Q2~Q30g01N^S32g02O[Q2_Q1_O1S33g01O8S34!s9$yO1S35O1S36O2S37Q37Q26g02XXS38g00]DS39p,3RNGg02YfS3:p,2fxp,2Rbg01QCS3;!#Jk9!s/+!sA5!s%%!t_$<!v[$3=!s,%>!vk&3?!w&83@O1S3Ap,2Mbg02EhS3BO5S3CQ!tf&f0Q3;!u}$Gf2g02gFS3Dg02hbS3En!}2%0020000O1g02^KS3FQ3F!sx$Q3;!{&%3Gg01ZYS3Hg00XES3IQ!s%'g00XdS3J!t]%KO1S3LO1S3M!wc'NO3!sn$9p,2FA!z^1!uv%r!uI1OO2S3PO1S3QQ3HQ!t:-Q3MO1S3RO1S3SO1S3TO1S3U!#@D%3VO3S3WQ3BO5O4Q26Q2lQ36g01_kS3Xf0g01a2S3YQ33!tU$<O1S3Zg01aUS3[O3S3\O2Q3;!#B8$!yX$4Q33O1S3]Q!#95%2R\S3^f0g00U>S3_Q3]Q!sx,`O1S3`Q3[O3Q!sB&\Q2HQ3]O1S3aO3O3O2g01D<S3bO3S3c!tr%Q3Xf2f1O2Q3X!y`$f1O2S3dO3S3!#JE%i2I1qpB112IO2S3fO2i2J2R'!~]$JO2f1Q2~g00m>S3gg00m_S3hg00nmS3iQ39!y9&109!zi'1CQ2GQ3_Q2G!wa%!s1$Q2{!s/&1?!sC'1j!sM+nn!s1+hv!sF+xQ2HQ2GO1!uX$!s$+S3jg011`S3kO3g012mS3lg0146S3mO4S3nO3S3og01:Ng018NS3p!x^1!s%bUO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3!~Z$zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;Q1E!tY$JO1g017@S4<Q1EO1O4S4=!y;$hg015@S4>Q3bg019\Q!sI&Q!sQ-!wR$3hQ4>Q2jg02j>S4@Q!vM+!t;%AO1S4BO1S4C!sA&!s4%DO1S4EO4S4F!zL$hO1O3S4GO3S4Hg00L`S4I!xj&2GQ32Q2JQ!#5h%q!}M&4JQ4J!|c%g01O[S4KQ4JO1S4Lg01P=S4M!y|'Q3;f1O1!um'O4g01RMQ4Jf0O2S4NO3!|\$Gg01RoS4Of0O1Q1EO3O2i2K2bs!{:$KO!#?X$Hg01VT!t&'!#Oo$8Q1?p,2ZsQ1CQ1LQ1PQ!#WE'2wO2S4P!#OU+2w!#OU'2x!#OJ'4!#X+%S4R!#OJ/2w!#OJ34S!#OJ/!sk,!#OJ%4TQ1ZQ1^Q1cQ1fQ1gQ1hQ1kQ1nQ1oQ1pQ1tQ1xQ1{Q1~Q20Q21Q22Q!#O<&Q!#Nj-1[!#NW1!#N4,!sB%!#N?$BQ1}Q2CQ1mQ2DQ1eQ2EQ4QQ2FQ1Kp-0!x:$HQ2IO1Q!#M2%Q2LQ!#Lv%Q2N!#HU8!#I~9\g00K7S4U!sE7f3O6S4VO7S4WQ!#Jp'!#JY@Q2cQ2Z!#J6&4XO8Q2hQ2mpB212!#C8$!#Eb$3!#Gz$i2L4__p!#EL$LS4Y!uY'6Q2nf1O2S4!#[5%!s3%[!#G^-!s+$LS4\f0!#?/$S!#HY$4]!#Gv+3S4^!t?$!#D,$!#Cy$!#EM$!#Cm$!#G/%!#G%$!#F{70!#F?2!#Fp$!#Fk7!sR6212@!s+$!#FS%!s+$B!s+$C!tP-D!tb-E!s+$F!tz-!#Ec%!{{04PQ4RQ4SQ!zdo!#Y2$8O2S4_!zo=!sB%!zoE!zi3g00=^S4`!yW&!zs'!yjCX!#Q2&!tf$a!yu&!yp;!tl$!s1$!xb~!xb~!xb3!xV0!#5k-!xbkGQ!#jH&!v~$b!#I-$4c!xn>c!xnA1KQ2FQ4Q!#4_r4VQ2`O7S4d!#4?I!#Wb&4aO3S4eQ2c!#W,/2v!#;v$!#Wp&!#4]B!#4U$!#4R'f1Q2oO2S4g!vc%f1!va$!#9>2!#4W%f0!|m%!#i/$!#4Q/!#U>%!x_%!xq-!#4Q~!#4Q~!#4Q~26Q1G!zm%?O2S4i!#d/%4bO2O2S4j!zu>j!#4eJ!zrA!#_<VZ!z:$!#^q'4k!#^qF4e!#^a'!zWA!#;z%1Gf0Q19f0!#\g$4lO2S4mQ1DQ4l!s>&!~A$n!#\q%!#\k'O!sz%!z@]1!z@N1!z@~126O:Q19Q2{!#em$4og01Y^S4pQ2{O1S4qO6Q32Q!#Ft,Q4LQ!#Fb/Q19g01D\S4rQ3nQ4;O2S4s!sv&tO1S4u!#G%+Q!#Fu+Q!#Fp%!s]&!#IZ%2S4vO3!#Fr%KO2eQ!#Nu+!sN$=O4eS4wQ3gQ3hQ3oQ4?Q4GQ2>Q!#h&%!t+'vQ4vO3!sf4?!sf$x!sf-!#J''!#3z$!t^&CO2S4y!s4'!uC$z!t]6FO4eg01\iS4{!sw%O2S4|O6O6O6g01]JS4}!sX/!#L-%=Q4HO3O4S4~eQ4~g01^WS50!tb&!sK&F!s/'!#Le'=!#L#+O3S51O3S52f0O4Q!t4152O4S53eQ53g00S1S54!#Si'p,2Rb!#T\,;O1S55Q3[O3O2S56!#UQ$FAO1O3!#V='!s^62Q!#ZC%57!sc+8Q3;Q2zO!tg$9!sd?SO1S5:!s_+;!s_${!s_%<!s_>3<O1S5=!s_+>Q3GO3S5?!sZ<s!sR+@!uQ$1j!t4%A!uSA1qO1S5BO1S5C!sh+D!v;%nn!si%E!si?1!#^/,!#{u$5F!#PT%5G!sx+H!#Y`-S5I!sx?6O1S5J!sa+K!uE%x!s`%LQ1NO2S5MO2S5!s0$OO2S5PO2S5QO2S5RO2p,2H9Q54Q59Q5Rp,3H25!s5$<Q5Qp,3H1!s5%?Q5P!s5$0!s5$AQ5O!s5$6!s5$EQ5N!s5$7!s5$IQ5M!sq$!sD%LQ1!sD$28Q3[O4!s$1!uT,!y~$!|m&3pQ49O1S5SO2S5T!z71!yj%!#3+'2zO1S5UO2!sL2!yW$4s!s<2>!t31AO1S5VO2S5W!sO2@!sO$y!s<2D!s<$z!s<2H!s{03IQ4DO1S5XO1S5Y!tg4K!sT3!sO%ZO1S5[!sT&1NO2!s$1S5\eQ5\eg01b1Q3n!xy&_g01c?S5]!#V6$c_S5^O2S5_g01dmS5`Q2GQ5^Q55Q5SO4Q3_Q5_Q!s=,7Q5U!s=6:Q4;!s=6=Q5V!s=51sQ4C!sT6CQ4E!s=6GQ5Y!s=6JQ5[O4Q2HQ5_O!#^o1O3S5aO3S5beS5cQ5bQ5!yP$!#~/&FAO2S5d!#~/$FAQ1lO2S5e!#n<$!#sZ'2{O2S5fQ2|O2S5g!sB&!#~B+!#nD11Q!}U,hO1S5iO2S5jO2S5kO2S5l!t'/!#fT%5m!#k[%!#3:&!~L%!#i'$5n!s,%oO2S5pO2S5q!si1!#kj$5r!u>%nnQ!sQ%sO2S5t!sQ$!#6@$=!~8&uO2S5vO2S5wO2S5xO2S5yO2!}+$dQ5e!#D|~7Q28Q5d!#D]<!sB%!#D]E4YQ4\f0Q5e!x'$p,3HFAO3S5zpB!#IN~!#IN~!#INL!w>/!w\5!wPMe!wP>e!wP6efDQ2AO1!wZ$!#^c|4V!$'4E!$$k0iO!$&w,5{O7S5|!#Qg'5{!#PtT!$#M$!~q$}O2S5~Q1Df1!$6R2!#Pv32FAO2!zQ16!#Xh:E!y#-!zQ~!zQoO4Q54Q5gQ5y!s/$fQ2|!#37~!#37$f!ze>f!#fF~!#fF=!z^@V!s+$zO2S61Q2c!#Xc+61O3S62!#_5&4VO7!#ffN!s`+!{6IS63!#f[+1GQ2z!#QH$!th%4O!#u|$!$/b,!s?%5!{I7S66f0Q2|Q24fTO!$'x$!#Qr~!#Qr~!#Qr/!#Y4~!#Y4$|!z}=!sB%!z}~!z}:!#6`B62Q2XQ!#`3'S67O7S68!zj+6!#`FU1DQ64!$0;%S69!s6$5!#`G=!zn$2{O2S6:!z4~!z4~!z4>!#6G%lQ5xQ54Q23Q5k!zH~!zH&3!zH>3!zH~!z1$!#u$,g!yTP4ZQ2r!y:5Q!#sm~!#sm~!#sm6S6;!#|a%5iO2S6<!#|a+5i!#|a'5j!#|a'6=!s/'>!#|a/5i!#|a36?!#|a/!sk,!#|a%6@!#=Y~!#=Y$k!#=Y=k!z8IfM!#ER$6=!zB]!#o'J!$F|35h!#E7,!z|Qg!$Dt%!w>2!{++!$D`'M!$@\%5!sy%M!y0%!yB-!{>~!{>{i2N!uL'!t-%N!s+$M!#5V%qQ5w!s/$mQ5p!zD~!zD&m!zD>m!#<x~!#<x=X!#D40!$'GD!yt%S6A!#Cb/!$LO%6Bf1O2Q!$'<76Cf0!#r#$!#Vh$1Q!#V[%6DO2!$C7%Hj!#<Tc!#up~!#up~!#upV5p!yh>p!#Cb~!#Cb\!#un%VQ2GQ6DO2!#uF,!#5rGZ!$+L+5oO!#KXRE!#DA/Gf0!tR%2!#Se$5o!#KB8Ff0Q5m!zb~!zb~!zbB!#5`%tQ5v!s/$rQ5s!zv~!zv&r!zv>r!zvIQ6AQ!#3Y'2nn!x7$!$Oq%2Hn!#3N~!#3N~!#3N~!#3N<s!wV>s!wVKEQ!|7%r!wL~!wL~!wLC!|8%29Q5u!s/$!vX$!#MJ~Q28Q27!#MJ=7!#80PG!$<K5PJS6!sA$!$<Q%f1Q!$jR$2O2S6HO4S6I!#FUCX!#7a+!#]\m!$=]$!$j2$!#yt%!#]P+!$EV84O6O7S6J!#@]/!$E$DO4__x!$'4$O!#8w&!vT-6BQ2!$fD&2O2f3O2S6!$|P%f2!$qW0!#9-,O!#94&Mf0Q!$E8'hvf<p,2HSO!{{%!$7i~!$7i~!$7i~!$7i58!{m>8!{mbQ!{IE!#l~N35O3S6N!#]R'O!|+C!zn-6O!znE!zf1P!uM,!#mJ$|O2Q6LQ1Df2!$yy0!z\:Q!z\2;!z\~!z\~!z\>!#7_%=Q1N!s/$!yA$!zp~!zp%;!zp>;!#<AJKQ!#3D/1xf7!#3C~!#3C~!#3C~!#3CA<!wQ><!wQKPQ!|901xf6!|8~!|8~!|8A!$4]2!vI$!#U9%g01eMS6RQ3nQ49O2S6S!#aR$6SQ1lO2!$-:1!sO&:O2S6T!sO&T!#kH%!sO7AO2S6U!sO&UQ5j!sO;BO2S6!%8Z%6V!#Om$!sO8DO2S6W!sO&W!sO=5XO2S6X!sO&XQ1|!sO;ZO2S6Y!sO&Y!sO'!$4i2S6ZeQ6Zeg01fW!$A#%5]g01N?S6[Q2GO2S6\Q5`Q!s4$Q49Q1l!$2~$!s=0:Q2x!s=6AQ5j!s=6BQ5oO4S6]!s@4D!s@&^!s@35!ub$!sq45Z!s=%2HQ6\O1S6_!$4H16`O2S6aeS6bQ6aQ3[Q1NeQ1Neg01gfQ3nQ6_O2S6ceS6dQ6cQ54g01i5S6e!$C$/`g01jCS6fQ2ig01AbS6gQ!$jG$10!#Cz$3S6hQ3bO4S6iO4S6jQ26Q!sm3Q!sh$Q6gQ5V!sc':O1S6kO3S6l!sf&mO4S6n!sfBSQ3OQ!$|$45B!$tH/6oO3S6p!t#&qO4S6r!t#?lQ2jO4S6sO4S6t!sP?p!sP&uO4S6v!$5L$6wO2S6xO2S6yO2Q!$kg-26Q6B!zb$!$L0$!vT&!#>:$S6z!$jX&!$%f%6z!$%f~!$%fkQ63Q!#~0,V!#~0~!#~0~!#~0~!#~0;6z!wG=!sB%!#GSL!#aLS!#}<,!$_OE62!$f#&!zv'S6{O3Q2cQ!#Gh'!#oUO69!{r&65!{r2!#}|7!#}q$V!#}q~!#}q~!#}q94oQ4qO!#:[,4t!$07%9Q4s!v62O2eg01kOS6|Q3nQ6hO2eQ2ip-0g01lZS6}!#4H&iO3g01m7S6~!#4i,g01nAS70!sL-S71O4Q!sv%71O2!%,2,101eQ6jeQ54Q6nQ6y!#4{%1?!#4{21?Q6kO2S7!#4y%73O2S74!#4|+23Q73Q6;!|^~!|^%7!$$F=7!$$F~Q!#y&N!$7J$f!#jx&!vY$5O3S76!|\0S7!#y6T!#9S$q!s{$!wS&8!#yA=!zF%!zX-!#G0~!#G0yS79O4!zE&1EO2S7:Q4p!%4p$7;!|j/19Q5W!sJ&<!|u+5W!vL,O2S7=e!{v&6l!|n+Q!|i,mO3Q!|d0Q!|_,mO3S7>!|_,>!|_6n!|_%rQ6xQ54!th&3PO2S7?!t`%!$P3$6oO2S7@!x3&A!|I~!|I&?!|I>?f!$1i~!$1i0!%#kE!%K<03OO2S7BO3S7C!|I+D!$2WR1!$@'+!sw%!y=$F!|K6!$O`~!$O`~!$O`6S7G!yp~!yp&A!yp>A!yp~Q2RQ!$N[,!$yDH!#7;%!}4$HO3S7I!#7;1J!ypP5~!~3%f1!sz&K!~0&L!yp6!$O#;!#WG~!#WG|!#6w/T!|e&M!#6w+T!v1$!#6w'N!#6w'p!#6w6q!#6w=qO3S7O!#6w+O!#6w5r!#6w$tQ6w!#@X27!tz-!#<}$PQ!%D$%1n^S7Q!%;&-!%GX$3@S7Rg00_<S7SQ6kQ1EO2O1S7TO4Q2jO3O2!#O6-26!#A;$O2S7U!tA$!t0&Q!t'/GQ3M!se&S7VO2!}Q~!}Q&U!}Q>U!#OgI!}NX2a!}N,!#sy9gQ77!#JrD!tM$p!u,$rQ78!#J\0Q2s!sR$!#QD~!#QD~!#QD054Q7PQ7V!y,~!y,&P!y,>P!y,K!y&2!%8$ScQ75!#y<&!xq:!t\$!s1$!#62~!#62~!#62/g01o^S7W!~p+1?Q3MQ6;Q79g01I0S7Xg0213S7Y!%$3&Q3!#6P&!#P:$!#4o%Zg01JjS7[!#a^%7Yg01HPS7\Q1Gg021MS7]!sj+!sb'!%#}%!#U8'7^!tN$k!s?&!t%%_O!#qJ~!#qJ$7Z!z@>Z!z@~!z@+6{!z@JZ!z@~!z@~!z@9S7`O4Q3!#MK'?g021oS7aQ35f0O2S7!%{#%7b!#N1%7\!%Z>$7cO2S7dO2O2p,2WSf1g022YS7e!sr+Q!sm%!yo$fO2S7g!sp$fQ7dO2S7h!#l6$!s<,!#kg$7ig01I[S7jQ7gQ7h!sG,!tO%2Gf0i2P1x!vN$PQ6kO1S7!zh$lO2g01KOS7mQ7gO1Q7!{r$2GQ1D!s^$!sY&!s4$!|4$mQ1D!w8%O1i2Q1y!sH$Q!sN%S7n!tf$f!{u&!u;%oQ7dQ7lg01KmS7p!sp&!s%/19!t;/!s19!sJ$!s%$>!${r$LS!s7%g01M6Q19!td&4O2i2R1m!s]$Ri2S1n!s1$SS7qQ1?!v/$!}{%?O2Q7cQ7kg01MZS7r!~h&!u`&\Q7\!tZ:6[!uW'\f0O1!#@V%PS7s!~l&7_O<OBO<O6f0O4Q7i!#xg~!#xg$!yY1AO2S7t!zH&tQ!&1C23!&0v&7uO2S7vO2O2!#3V<!t&2FO2S7!%V;%7wQ!sd,!#AAI!$-35!$3b$Hf!#41'O4S7x!$m#wfQ2c!$6I&1!#7m'y!#L+'z!sfA7yQ2XQ76!$Hy5!t\9!swI!#Mt17uO2!%x0/!$/mF!v{'!wt$4l!$mh$Df1Q19Q4l!#::%{!#x\&1GQ2qf!$Ie%2!#N?$!tE$2!#h-5Of0!xk&OO2S7|p,1SfM!#h9~!#h9~!#h96i2T3Hx!vz%TO2i2U3Hx!~N%Ui2V2!s2&VO8O4O4Q7:Q!#^y&7!|8$!#Ku7;Q7<O1S7}Q!#Ld/e!#Ne16lO4!#O54s!#O5=sO3S7~!#O5+~!#O55t!#O5$v!$2I&6Q7?Q7AO2S80!xo&3O!#Sz$81!u36QQ3U!#N&&82!#N&~!#N&%80!#41<!sB%!#N&{!%`p:Q5{!~@FDQ7J!#NFI6Q2nQ5}!#=_%FQ7L!||1f0!%$@-!sf%!#NZ~!#NZ~!#NZ381Q8!y]~!y]'1!y]>1!#G@~!#G@&7BQ2cQ7H!#G@B81!%_Q~!%_Q~!%_Q7!#NU,3PQ3UQ!#di~!#di%!#^g$3PQ10!%Ho$83O2S84!#az$85!xy>5!#e/~!#e/S7C!#>9%!u7%6O3S87!#~z\!#e+&Q7E!sx$!#~u9!#e#~!#e#~!#e#7Q7XQ!#UM-U!#UM0!vw%8Q!#UH,Q7\Q1GQ!#U>57^Q3UQ83!#I^%!sb%9!#U-~!#U-%8!$OD=88!#U-~!#U-086!#4lC8!#U-~!#U-~!#U-78:!#U--3PQ!#Tw03PQ7\!&%p$8;O2S8<!#Tw$4W536f1Q!#Tt'3P!#RU$8=!#T3%8<O2S8>!#>1$!s<,4O2O2S8?Q7jQ8=Q8>!sB,!t=%!#P~,83O1S8@O2S8AO2Q7mQ8=!#T[?!#T6'7oQ8<Q8AQ!#S~^7qQ3P!ta$!{s$3PO2Q8;Q8@Q!#S:M7s!|`&89!#Rz/8?!#Rz~!#Rz,3PQ!#Rp,7@!#RRF3PQ!#RH-@!#RHc!#R3x7CQ2cQ!#Q{+8B!#Q&F87!#Q{K!swI7I!#Qh^19f0!#uY$8C!#Qr/8C!#6~%D!#Qr,7E!#Qr+7K!#Qk<|p,2FA!#Qb~!#Qb~!#Qb8!s+$T!#\d%U!s+$!#QN&26Q7NQ26Q!#O97;Q7MO1S8EQ7RQ7SQ6o!w7$O1!#QS>p!#QS6u!#QS=uO3S8F!#QS'8F!#QS5ve!$Sd/g023`!st/3_Q5]!sw%O2S8GQ6iQ3_Q8GQ6m!s/'q!s/'s!s/'uQ2HQ8!&;v/S8HO4S8IeS8JQ8IQ3gQ5]!s%$^Q2GO2S8KQ6[O2S8LQ8LQ5]Q!s7$p-0f0!sM+p-0f1g024oS8M!&E|$Q5`Q36Q6[!%oX$!%`_$f1O2!#dI$f!#bg%W1si2X1k!y1$12Q!#:e$12W12X!s:&=!s:'Q12S!x;$=S8NQ5`!tX%Q5`!tS%!$Or$O4!%pK+S8O!up$L!sS65V!sS&MO4S8P!sN=SQ3OO4Q3UO4S8Q!v_$LO1S8RO3S8SO3S8T!$M{/!uw7f0!&:5-!#}m&g026:S8U!sV&19Q1]Q2zO2Q10Q17O1S8VQ2{!#BZ'7\!sj+1S8Wp,4FpSs!#B`&W!#W$~!#W$%!#D\,!#rA+8X!#Bp=X!#Bp~!#Bp06{!#BpCX!#Bp~!#Bp~!#Bp6g027KS8!&n;+g01EfS8ZQ!%ww$1IQ1EO3S8[O1S8\!s<%!sS%9g00[_S8]!sK$]O2Q!&ia&IO2S8^O2O3!#8}$g005FS8_!sD+Q1J!#:-&EQ8^!#>:$8^!sB$!#9Z&g027lS8`!s[-D!t]&2S8a!sf$!s7$!sf%G!sf$E!sf08SS8b!sf,8[!uK']!uK$!sN+99S8c!sN68^p,1S!sO'!|g$!t5$2GQ8!&j6'Q!v4'!s7$9Q!v-%24!v-$!sK'S8d!v,,Q8_!sc+!v#0d!v#&d!v#0Q8`!t:,!un/d!un&d!un0Q8b!sU,!u@'24!uh-Q8c!sH58dQ1?!sH+!#_/$8d!ua%p!&o#&Q!y-,s!y-&eO1!y'0!uv$sQ!&tQ&sO2S8fO2Q1v!uw0!sy,!&<~%!sO$g!uT$w!s:$v!s:$!u{-!sY1!&$z$!v+'s!t-$!vf$v!v+3!u4-e!uc'f!v,1!sI61v!xj08f!s;%!u_$!#rv:9fA!%[Y$8hQ19f:!s3&i!th&9Q8i!#6a%9Q8hQ8V!#lw$!#rrC9fF!sq&jQ19f?!s3&k!s~,k!s~,j!s~0;Q2<f!#w3$?Q!&o?%!vu$Q8g!x%$!z;&f:!vv$f:!sE&fG!sZ1!zN$Q1JeS8l!s]/!&~$$fB!sH&fOQ!sF1J!sF%J!sh+!#9S96<Q6>Q6?Q6@!#9M0!#9e-!#9S-G!s%63_Q2Ig01SlS8mg00VJS8n!#z[$X0S8o!s1&Y!&oB$i]!#9s'pg00W\S8q!sl$UO2S8rO3S8sQ!sf$Q!s?&SO2S8t!s:1RO2S8uQ!t'$Q8p!s='!#<Q%2S8vO3S8w!#A^$g00U^S8x!si%g00W3S8y!s1%YCQ!#XR'z!sm'JO2S8{O3!tB1qO2S8|!s:'u!s/'!tQ2LO2S8}!sb3KO2S8~Q!tD$Q8zQ8v!$k--g00YlS90!wr$!vm$Q8m!sg'!v++}!s/'~Q!uP'!sM-!tg+r!tg4tO3Q8~!sX'!u}&Q8v!s/'{!sD&Q!tP%O2!#=i&!s;$!#zg1!s+-!%2`$5O2f3!#zz+f2!sD07O2f7!sD,O4f1!sj66O2f4!sj-!sX0!#PdC!s=8g01F?S91!#Q$T!$c0%sO2S92g00i6S93Q2W!#Og&6!#d&I!#|v$:O2S94Q93!#d;$g00[<S95Q2GQ92!sK&3<O2O3!sX'_O2S96!%Tu/!%65x!#~j';O2S9!#S8&!s^A97!%u'3!&1i&O3S98!#S}5!w|OQ!wwW98Q!wg1S99!#hnN94Q2eO3!wj+Q!we&8Q7yO3Q97!wR~!wR4qO2S9:!wRI:Q2XQ!w:f!vLJ!{,-!vA,2ZO3Q9:!vAO!t2@6!x:0!$I^C!#Jz?2!$[7+7y!%u+$9;!vyH!u[&;Q!$ne&!$o-18V!$-C1!s$,!#[cFi2Y4__x!s:%Yi2Z4__x!sB%Zi2[4__x5!s4$[i2\4__x6!s4$\i2]4__x7!s4$!}:%!s%48eg01FcS9<!#E+&lQ2Gf3!#DT'f7O2f4!#DF,!#>u'6!#>u$6!#>u&8[Q!sl'S9=!#C%&9f5Q1>!#A-%]Q1If4O2f8!sw77!sw%7!sw'!sk'f7!sc,5O2f9!sc/!sG$8Q1E!&8i$!#Bi$6!#B\$9>Q19f7!s3&?!#Bi'9?!$oU-9Q9>!#Bn'!s}%!s+D!%;70Y!s+$Z!s+$[!s+$\!s+$]f0fKfQfXfJp,1SfRfYfPf>fWf=f^p,3HSaO!#P:$!#Q^$!#P@j>i2^2H!sz%^i2_3H1!ym%_i2`3H2!#W=$`i2a3H2!&c{$a!#`GBi2b3H2!#i:$bi2c3H19!s3$c!s`Ed2r!{C%di2e2q!s2%ei2f3H1!u@%fi2g3H1!'+a$gi2h3H1!#c-$h!u/'i3H1!s`%ii2j2r!t+%ji2k2q!s2%ki2l2H!sw%li2m2H!v3%mi2n2H!#U[$n!v3'o2H!t<%oi2p1r!s1$!'0M$Ii2q2H!tL%q!s+$;!s+$<!s+$>!s+$?O:!$vO'!#[N4!&NV-O2S9@eQ!s&'3gQ8LQ8NQ8PQ8S!$[d/!#\><M!#\9+Q!#\4&!#L}$8!$Nv%7cp,3FpS!$B+&cO2Q7`!#mf~!#mf&4iQ1GQ72!&XG&9!$eY=9A!$4&h!%aZ9!&WrA!$uJ$!&WrR4m!uV${Q!&WT~!&WT~!&WTK!$<x&!zF57}!zB&S9BeQ!s&'!{1,QQ8R!zW-!$sZ$!$-y%8;!zX$F!#cD&;O2Q8:!#u@~!#u@+!'#\%P!#8G$84!#tf%S9C!zb>C!zb~!#?,AZQ2cQ!$s`'!sSA!$/:$!#so,!{4H1Gf0Q8C!v/&D!#sq$6o!#;B'!$<#+!{C~!{C~!{C<!{;58EQ3U!{;%DeQ!s&'4{!{;%O2!&\W&2;MS9E!sd&!#qG$8LQ8OQ8TO3S9FO3S9GeS9HQ9!#Z-$J!#mN$9IQ9FO2S9JQ2lQ9Ig02<YS9KQ39g02=fQ6_Q2H!#ph%5^O2O1!s6$^O1Q!'/F$3D!s/'E!z%$!#r,%Q2Hg02@OO1O5S9LQ3|Q2!'/f$iQ3b!s/&2j!sY$!&D1$3S9MQ3_Q4K!t,$g02AZ!&aN'!tD$!s@&!#NU$Ng02BeQ3@Q5aQ6`g02D7!tU$jO2Q8HO5S9OO7S9PQ!ut%QdQ9Qg02DWS9Rp,2fxQ39Q!th%9MQ9N!sn%Q8H!&Sr%jQ3kQ3lQ3mQ3@Q!'8l%Q3Bg02GBS9S!tj$!'7,4!%Ar0!s8%!'9v&!s$7S9TO1S9UQ3_Q5^Q3p!$4}%!s4+!#pr&!s9-K!s40L!s40M!s40R!s40S!s40T!s40U!s4+5S!s/'V!s/&!'0X&!sT,t!s40u!s40v!s4+4;!s/'C!s/'E!sO-z!tA,Y!s=-|!s=,!v4/~!t3/40!s40!v=042!s~844!s=,[!s=-6!sb07!s408!{U,!#]s-!s$WS9VQ3_g02JmS9Wg02L9S9X!%HC%3U!&X]$3_Q9WQ9X!%IB%3M!&Ya$2HQ9W!|3'YQ3IQ5ZO1S9ZQ!%L]29!zQ1!s%~!s%^y!{t=!s$]S9[!s?;\O1!%Pp7!vI%9\O1S9]!sJ8AQ10Q!t#$!sB'!%Pq'!%P`8!wC1!s|$!tU+^!%P|7!s=73J!s=9!#|h%!sB8K!s=9L!s=9M!s=9R!s=9S!s=9T!s=9U!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=840!s=9!y#942!s=93!s=94!s=95!s=96!s=97!s=98!s=%!%YA2!s$cS9_!t9$fQ6h!s/'l!s/'p!s862HQ6f!#6E&`!sk'a!#@o%6fQ6fO2O1S9bQ9`Q3_Q5]Q8LQ5^O2S9cQ5`!s4%Q8O!'E&+Q2HQ9c!#?y$dO9S9eQ52!#Bf%2>Q5]g02MES9fQ2J!&w`$2S9gQ5`Q!s9,Q!s[$O4S9h!&z^$9gg02NTS9i!#@2+2j!#@5%9OQ!&xS&8Q9hO3dQ2kQ2>Q36Q3AO2S9jf6f5f4f3f2Q4IQ9IQ9F!s+$!#DO+f0O3i2r1lpB012rS9kf1Q9Pf0O6ONQ32Q!'Tc,PGS9lQ3ng02QRS9mQ9eO1S9!sj$Q26Q!'O=&Q!'O8$2SiS9og02U7Q5ag02VEO2S9pQ9n!#rk$bO3S9qQ!'NQ&pB112p!t9%WNS9r!$8g-9eO4S9sQ38!s<$!u4%!'TE14r!tk%ZmS9t!tk$!x4%ug02\5S9v!&pN$Mbg02]BS9w!sJ%3S9x!'RD%!#Jx$S9yi2s1R!v1$sS9zO2!v$&9z!v1/!t[@!#CT${Q!'SH+3f!#Xe%JS9|O2S9}f0!s{$yQ26Q!vx$Q9nf1!vk+9qQ!&xP&f3!'R,$dO3S9~!vN2Q!v6=1Q9uQ!uU0Q!tE$!t<+3!t<86!t<,:0!t<M4!t<5!t&57!t&-1!t&M5!t&2!u>%!t&29!t&-2!t&M8!t&3!sT@9!sT0!vn&!sT<<!sT1!sL:=Q9{Q!'[p07:O1Q!'[5$QQ3VO3S:3!sl&S:4!$Mv'!sw<!&yd'9UO2O1Q!{e,Q9YO3S:5!tbB>Q9{Q!tB+!vl%ef0O1Q:4Q!'d~$7:Q2G!sf;?!uJ4!#aV$!uI06!t,+!'eM&?!#Zv$!tc?!|b+g02_SS:7Q34!t&%4f1O1Q2!&|c$4f2O1f1!#4M$l!t~$af3f2O2!s/%1O2O3S:8!#kc-Q7a!'\%%!s/$0!#z[$!ss$3O1!sA$!#l;%S:9Q:8!sB&4O1!t$$!$7h+`!sS$f0O3f0!$<%/!s-%0i2t2b!~n%ti2u2b!#iP$u!s+$SS::Q!uM4:9!{3$t!s+$u!s+$SS:;f0Q35Q3Y!s+$@Q3[O3S:<Q3A!$Tf&@O!'4{&7aQ35Q:<!uU$!sV$AO2O3dO!#h'$?S:=!|['!su,g02`US:>!s7%O2dO3Q3AO3S:?Q4I!#9d$!s+$!wx/!'fE,f0!#S8&O5S:@!x9+A!x90i2v1b!us$vf1Q:<f0O!sy=Q:<!sz/A!sz+@!sz0Q::Q!v>19T!v>&BQ9{!v>&9T!v>3B!v>+9{!v>2C!v>0!su$Q!v9%9T!v9%9{O3S:D!v9&9{!v93!t|-Cf0!t{,!ur%S:Ef1Q:B!uu4!s]-BQ:B!{j/1Z?S:FQ37Q9|fCQ5!~0<C!v<12!'3$+fCQ!'f+2S:GQ3]Q!'e&-E!#6]'!#6Z,IS:HO2S:IQ:=Q:?Q2yQ36Q:<!un4!xh,E!tV0!uo%Q:CQ:D!sd'B!vT>F!vT7Jf2Q9{f0O!#a3$?Q3A!s3-54Q:GQ:Hg02b]!uh,YQ33Q3Z!x2'3Q3Z!x2$S:KQ3]eS:LO2S:M!#?B-c;Q9VQ:LO2O2O1!vN,f?Q:LO1!#B]&!ve+2S:NO!w-'!sq$!'j,+!|K&!s8'Q3!sN&f0!sM/!v='NQ3XfD!wm$f0O6i2w1!#bK$wf;O4S:OO4O4i2x3Hm!%Hj$x!us%!s25i2y4__rc!s4$!%7/$xi2z4Hinv!s4$z!#cw&11!#cw4012?i2{3Hfr!s3${!sSE|2H!#B'$|!sRC!s+$J!#eF'!sL-12P000i2}1e!u-$}i2~5Hacc!uc%~i304Hac!uK$30i314Hsok!s4$1i323Hfb!s3$2i333Hv!s3%3i345Hpin!sk$34i354Hsc0!s4$5i363Hs!sx%6!#D#K3DO1!#C|7O2ei373HltpB0137!#8%$0!'Dp,!'i7%!'C-,>Q3bQ4@Q4!'5k$S:P!#Ij'3S:QO3S:RQ!'FD1:QQ!'En-!sY,!&qI$4zQ4y!'EX4:PO4eQ!'EH&Q!'EC9:RO3O4S:SeQ:SQ!'E>1:PQ5!tf$T!'Dx5:TO4S:UeQ:UQ!'72$!&%n$!&%R$!$ZC$!#hd$!#hQ&Q9K!#Ld/!#gZ13b!#gZ/:V!#M&$O7S:W!#fi$:XdQ:XQ!#fd3!sQ%!#fdIQ!#f_2!'}b-!s8'!'yE9:YO1S:ZQ9VQ9YQ9ZQ9_Q9aQ!#Pe$9dO9S:[Q:T!y_&2>Q!#Ow3!sF$O4S:\!#Ow&Q!#Or1!un'!#Or,:\!#Or%!#Og9kf1Q:W!#OI4!#J4&mQ:[O1S:]!#O?7Q9oQ9pQ:]!#O'+:^!#O'4Q!#N~0:[O4S:_!|H@!#F,%t!tM$O2O1S:`!#F5/w!s@%3S:a!|m&!#No%:!#>x$sS:c!#Nj':c!}iL!wn%d!#Nj8:eO2S:f!#Nj$:b!vF,:]!#Nj,:^Q!#NV4!uf=1Q:`Q!u<0Q!t1$!t$+3!t$/!#NB4!t$=4!t$5!sn,1!snM5!sn2!tn%!sn&2!snM8!sn3!sT@9!sT0!tB%!sT=<!sT1!sL:=Q:d!#L6+S:g!#MRM:ZO2O1Q!#MBE!t2/!#MB/g!#MBH:dQ!#L{U!zs0!#B^$!#Ha:!#HH/!s^/!#?G$!#HC8!#H%/!t;1!#H%2:Y!#H%%hQ:d!#H%%:Y!#H%2h!#H%':d!#H%1i!#H%/!su$!#H%%:Y!#H%$:dO3S:j!uY&:dQ!#GS$h!#GSAh!u,/F!}}$e!#GNA!ua1!#FYO!vy5Q:iQ:j!sd'hQ:Jf2Q:d!#F':!#CP$p!#CI?p!#CA,!#C9H!#C2H!#C+h!tl$}!s+$~pB213!#B/$1!s+$2!s+$3!s+$!u\$35p!#B@QE!#B@>83HgepB0138f0O1n200212v!tq%2!tz$!s'$i392b!tg%!$&{$v!tO=!tL%!#>h%;g02k0O1!#Q8+!tm12i!~G$1Q3DQ!+7{4!#N>90Q:K!+5D2!#<d/!+52-3`!#Ky,`!#T@%!sF$:KQ!+5-&Q3bO3!#=-0!$fA%!vI+:4R1!+C'$3:!s+%i3;4AmS'!s4$;o").
Qed.
End FillE.
End FXG.
