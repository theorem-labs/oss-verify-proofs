                                                                                                                             
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                             
                                                                                              
                                                                                                                       
                                                                                                                                  
                                                                                                                
                                                                                                                        
                                                                                                               
                                                                                              
                                                                                                                                
                                                                                                                                                                                                   
                                                                                                        
                                                                                                            
                                                                                                                      
                                                                                                                  
                                                                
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Head3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Head3b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA2.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflGzHdA3 () := KReplay.lz_vm "#$01C47Corelib4Init5Logic3notI!s?72eq00!s@,7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z4landK!sb?2!sD=8positive03!si@1!tM<6moduloC;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3J6U<InflA_Head3a;!s3,12hx!u7G1!w986eq_ind!v\=ones!sD<3pow!tJG2!sh<9land_!t3$4!sI&9micromega9SatDivModCZ_mod_nonneg!s,&!sz<2le!sB<>pow_pos!sjE!zH94True!z+>:pow!t&&!sf83and00K!{K;1!s[29Datatypes:comparison!tM>7!sL%eK!sm;4list01I!w35:ZM!s1';!s|%!ze$!}-/!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!#3~-!u'81!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!z~4!sF31!t@A=!t@0C!y7<4findC=!#67^4DUAU3Tr23J6A:InflGzHdA33FXG=ia_mod31_cellC9!t6Z2E16MemRel4!sn$<!t~iD6A6Segs6a8s6a_segs!v%}8IA_MOD31!xG<3nat!#;o-!sE71!to}<!tl$_MAGICA!#<:pb!#<:,27hx_exec!#5&?2!#4dE8!~_E2!~_I5!spE7!#@&=N!w|>6option!uGH5!#>C<ad!#>~<3div!sC=mul!tk,5Lists7ListDef6Forall02I!}O_SymEx28sidecond00C!stgc_denot!sr_9!sr%Tac3mkEC!|f<app!#=bA2!tUi6NoVals!ssi2F0!v;jF0'K!xoo1!#:YA2K4ELinuxProcessSemantics5Riscv5Instr;branch_!sx&!tn^:!tn%Expr4expr0;!stp2!stp1!wPp5!w0T6!uDp5!stp3!stp:!stp9!#Qq?3C!t:i2ed!#LE9x01I45stdpp9bitvector;definitions2bv!#K,=!#:D&0C8!twZ8PropExec3rdn!uekzw!#<FC1C!{I:?!s<26BvBase=bytes_le_to_Z!scSZ_to_le_!sk$!wQ83and!#Pq3!wl,0!#Ux75proj2!#Ca|7ihd_m31!#UVBdiv!#UV0!#>xB1!#>&e9scs!#>'n=!tj%_of_rev!{7e4getrK!|kD1!x}8!#Wr$1!uPi7pins_ok!#PI<prod00I!#50n!#Q?=!t<$1!#FWE!#5Vkvv!vhi8vb_goals!vi<3nat0!#B@i8f!t<&!xujrg!su$!#I+e6region00K!srm!#Z6E3!#3=e7flat_ok!#IN<snd!t6f6sok!t5@fs!#4gi8!xF&!y=]4LibA5ExecF6acc_in!sqg<rng_acc_litZ!#Pw<sub!#kh<of_nat!y0E4!vi_7!vi%F7accs_ok!srg8run_acc!#[`}6ihdM_C!y[i4RVal!sqi;entry_state!{e<6length!w1g<symexF!#dM$!#`rt7s6a_rom!#5Ae9sym!v6%01!#7+fs!w0$!#=O`!ti5!#Z#f3run!#F178!#u'$_rC!#Pq?7Prelude5bvmap!#8Efreg!~:c!w=+_reg!#='i6reg!#6n^!#=x0changed!stjsr_pins!vQf5sr_i!#<Dginv_ok!{W\!#:=,7mstepsF!#Qsf4mk!#=d`!uU&4s_pc!snf9mem!#M2d!x'+_log!$'i=N00C!#LV?;bv_unsigned!sPA5bv_eq!sJA4BvWf!#86j!#<E/26ihd_Z!#p;}5ihd_M".
Local Open Scope Z_scope.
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

                                                         
Definition IA_MOD31 : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_inflate_5.                                                                                                          
Definition MOD31_MAGICA : Z := 595056260442243601.
Lemma ia_mod31_chk : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.chk_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs IA_MOD31 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.RomRead.tab64_byte (fun _ => MOD31_MAGICA)) (8 * 1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ia_mod31_cell : forall mem, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.roda_clear mem ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem IA_MOD31 8 MOD31_MAGICA.
Proof.
  intros mem HM.
  pose proof (tab_cell8 s6a_segs mem IA_MOD31 (fun _ => MOD31_MAGICA) 1 0 ia_mod31_chk) as C.
  rewrite Z.mul_0_r, Z.add_0_r in C. apply C; try (unfold IA_MOD31; lia).
  intros x Hx. apply HM. unfold IA_MOD31, IbCtx6a.RODA_LO, IbCtx6a.RODA_HI in *. cbn in *. lia.
Qed.

                                                                                                       
Lemma ihd_m31 : forall hold, 0 <= hold < 2 ^ 64 ->
  ((((hold * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + hold / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601
   <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31 = 0).
Proof.
  intros hold Hh. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)).
  change (-38083600668303590433) with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.INV31X. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.inv31_exec.
  assert (Bx : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold < 2 ^ 64).
  { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx. pose proof (Z.mod_pos_bound hold (2 ^ 8) ltac:(lia)).
    assert (0 <= hold / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). lia. }
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.mod31_magic _ Bx) as Mg.
  change InflRod6.MOD31_MAGIC with 595056260442243601 in Mg.
  destruct (Z.ltb_spec ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.INV31) mod 2 ^ 64) 595056260442243601);
    destruct (Z.eqb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31) 0); try discriminate Mg; split; intros; try assumption; lia.
Qed.

Local Ltac rom_rd C := exists (Z_to_le_bytes 8 595056260442243601); split; [exact C| vm_compute; reflexivity].

Definition ihd_BH : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x240c)).
Definition ihd_M : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x3518)).
Definition ihdBH_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ihd_BH] [].
Definition ihdM_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [ihd_M] [].

Section Z1.
  Variables (Mb : word -> option byte) (Rb : bvmap 5 word) (wrap hold : Z).
  Hypothesis H13 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw wrap.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis Hw : 0 < wrap < 8.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Mrod : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.roda_clear Mb.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FpI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).

                                             
  Lemma ihd_z1_w : Z.land wrap 1 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_BH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H1. assert (W1 : wrap mod 2 ^ 1 = 0) by (rewrite <- Z.land_ones by lia; exact H1). unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 20%nat [true] (@nil (option expr)) [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x23d0))) Mb s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1W" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1W" T end; fail]|].
    fr_done Hfr.
  Qed.

  Local Ltac pre :=
    pose proof (ia_mod31_cell Mb Mrod) as Crod; unfold IA_MOD31, MOD31_MAGICA in Crod;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)) as Ex.

                                                                 
  Lemma ihd_z1_ok : Z.land wrap 1 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31 = 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_M) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflGzHdA3 ()) [] "#$~dp%1p%2p%3p%4p%5p'2g0000S10g000IS11g000cS12g001AS13p,4wrapg001_S14g002=S15O1O2g002bS16O3O1Q11Q!s[$3@S17g003`S18p,4holdO1Q!s`$5>S19Q!s%,5O1O1S1:O1S1;!s2%<O2S1=Q16O3S1>g005cS1?Q12Q!tY/6?Q14!sf&O2!sD$0!tP%f0!sb$O1i201zpB0120f1Q17!sc-]S1@!t_%7:S1A!tV+B!s{+2O2S1Cg007_!s^&!sA'g008BS1DQ!uS0!u+$Eg0093S1FQ16!sE/O2Q!s:&<!s1,=O2pB1000!s+%S1Gg009OS1HQ!tV&A!s%4!ue%1S1IO1S1J!s2%KO1S1LO2S1Mg00:7S1N!t/$BO2S1O!t='LO2Q!s?&@!t/$!sX$P!tS'S1Q!s/'R!sY'!sg$Sg00:SS1Tg00:oS1U!sc%f1O3pB0000i212Ha!w-$1S1VQ1SQ1T!si'PO2S1W!u^+!sI$Xp,2Hhg00;SS1Y!sP%!vI'2S1ZQ1N!s5&!sf&[O2S1\Q1YQ1ZQ1[!t&'!wp'S1]f0!sA%f6g00;nS1^g00<Hg00<n!uA'O2S1_Q1OeS1`O1S1aQ1Qg00=OS1bg00=oS1c!xL$>[S1dQ!s3&?;S1eQ12!s3%YS1f!s3'@7S1gg00@[S1h!s;'AFS1ig00AeS1jQ1jg00BES1kg00BeS1l!|0%CPS1m!zr$6O2S1ng00D3S1oQ!s<&!uP,pO4g00DZS1qO7g00E:Q!t;&Q1kO2S1rg00E\S1sf0f2Q!un$FNS1tg00FnS1uO2S1v!|#$tg00GNf0f2O2Q1uO3dg00H:!tU%f1O3S1wO4S1xi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q1]f0i257__arith!s<$5i267__sat25!s7$6i272H0!y=$7i281H!s1$8f1f0O2n20010!s#$12!s/&i291a!sb$9i2:!ss&4!s7$:!sy';!s=&6!s7$;O3O6!~f+Q1C!~g&g00HYp,2Mbp,4MrodO2g00JAg00KIS1y!sA$g00Ldg00NGS1zQ!s%7g00NfS1{!}+%|O1S1}O1S1~O1S20O1S21O1S22O1S23g00OEO5g00Pl!{4+EQ1GQ1MQ1RQ1VQ!{o&Q!{A0\!{1'Q!z_$!u>$b!zK$Q!zS,ROQ12f1O2S24Q!zP,RmS25!y6,iQ!zA$Q1kQ1g!s=9!zN&S!t6%5O2S26g00T4S27g00T[!s>$!zS%B!vT$U>S28Q1KO1S29O3S2:O4Q1qO7S2;g00U\S2<Q1jO1Q!tYVQ1nQ1oQ26!sz+=Q!su&g00V>S2>!sc82=Q2;O7O8O8S2?Q1rQ1x!z|%!zp%!zg%i2<4__x1!z7$<!t=$Nf0!#3j$2@!#3\$!vs%AQ!#4F&!|;%Nf2!sM$!#7X0pB112<S2Bf0!xP&f2f3O!t<%!{\&!{V%!{QC!{L%!{A/!{6&2!#<C'VbS2Cg00W?S2DQ17g00W\S2E!yr+@!#9+3:O1S2F!#9$%2GO2S2HO2S2I!ui&J!s[7A!#=,,2K!s,%L!s,%MO2S2NO2S2OQ2D!tG5IO1S2!t$$QO2S2RO2S2S!#;M/3g00X9S2Tg00XZS2Ug00YhS2VQ!};,[4p,2Rbg00\>!uq%\[S2WQ12!#<v&!s3'!tM%b!x}$O3O3S2Xg00];S2Y!t8$^HS2Zg00_QS2[O4S2\O3S2]g00`[S2^g00aiS2_g00bIg00c;S2`!#={,dIS2aQ!~j:!s%T23O1S2bO1S2cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vO1S2wO1S2xO1S2yO1S2zO2S2{g00eWS2|Q16O1O4S2}Q2WQ!wL$feQ!s>&!x}19!s/1!#C;$!y,$!yn'~!s3,O1S30Q23!sq$4!sc-A!s21!s5~!s5UJ!u6/!s$KS3!sKF!s$9S32!s,%3O1S34O4S35!wM%Q2^Q!zM$h3Q2`Q1Lg00heg00j3g00kAS36!s>+lOQ!z[%!xN$37O1S38Q2GO2O2Q2MO2Q36Q38Q2P!s8%|g00m]S39!v09!tb%!tu1:O1S3;O2S3<O2S3=Q!t{%>Q1bQ2UO1O3S3?O3S3@f!#HK+g00n;S3AQ2\Q2{O2Q!s1&!z2&2S3BO3O1eQ!~R,!sF$}O4eQ2T!u|$]Q35Q3?g00oES3CQ1dg00o_S3DQ28Q1I!to'EQ3EQ1YQ11g010BS3FQ3EO1S3Gg010dS3H!#3]+11jS3IQ2CQ16Q30O2S3JO1Q23O4S3Kg0134S3LQ3Ef!sB$MO3!uF'13VS3Nf0O1Q33O3O2i2=2bspB012=g014SQ23Q33O2S3Og015PS3PQ11Q3GQ3KQ!s{$Q3OO2!sy'Q3NQ3O!su&S3Qf1Q1^!s>$3O2Q3QdO4O4g015kS3RQ!u\-!sx$!uJ+Q!uE%3B!uE&SO1S3T!uH$Q!u6,Q!u1'!wM$34O2S3UO3O2!u6%O2!wP335!wP1!x]+g016EQ1NQ17Q2EQ2SQ3:O!#;]$!ut&VQ1>!#;`$Q1>Q3V!s2%g016`!#A81HQ1B!zd$S3WQ!#Ki'!zu$!#Ki$2N!#K^'3X!s/'Y!#Jy&U!se%!#KI+!#KC%3Z!#KC/2NO2S3[!#KC/3\!tL'GO2S3]!tL-G!tL,H!tL,^!s/'_!tL1G!tL5`!tL1H!#>l,!sF$a!tI'PO2S3b!tI-P!tI,Q!tI,c!s/'d!tI1P!tI5e!tI1QO2S3f!tL1g!#EO-Q1DQ!#>F&3h!s]'IO2Q1W!s4'JO2S3i!#A#-S3jg018BS3k!x?'!t9%lQ1ZQ3f!s`'R!#R813mQ3kQ2J!wX&nQ3iQ3!#O,&2O!sT3o!#G=8f7Q1_O1Q1Qf:!s0%3cf=!s0&^f@!s0&X!#GY5Q!#GM+Q!#DN%!#MF%vQ1wO4!#DZ4!#DR%!#Cb-5f6!#Cb&i2>!#K?$3!sa%>i2?!s7&!sl%?i2@!s7&!#Cc$@i2A!#Kr%8!s7$A!#D6Ni2B!sc&7!s7$B!si%i2C!s=&!sZ%C!t9'D!tJ&1!s7$D!ta'E!s=&!u<%E!u1'F!s=&!#F1$FO2f3O4Q1N!#3;&=O2Q3U!#315>O4eg0193S3p!#36$O2O6O6O6g019TS3q!#82/!#;&$}Q3@O3O4S3reQ3rg01:a!#3s%!sH%3>!s/'!#;^'}!#9j+O3O3S3sf0O4Q!t-13sO4S3teQ3tQ!#7$%DQ29O1S3ug01<5S3v!#E1%1=<S3wQ28!#;T&!#Fn$3xO1S3y!#@J%!#F|%3zg01=_S3{O3S3|O2S3}Q3I!#Ec%O1O3!#7D&uQ!t/&Q3wQ!sm+19Q!s~%~!su$40Q3{O3O2S41!sm%!#GB&S42Q1TO2p,3H13Q3PQ!s7$p,3H23Q3{O4O4!t9-}Q3I!#<L&zO2!tW1!t&$!x-'8!sD'TO2O2S43eQ43eg01>;Q2\!u$%2Wg01?IS44!#;;$?iS45O2S46g01A7S47Q12Q45Q3zQ2zO4Q2WQ46Q!s=+40Q38O4Q1bQ46!#H]%48O3S49eQ49!wW$!#[1+!vX$2S4:!#[1$!#IL$PO2S4;O2!sO$\!t|$!u{$:Q4;!#9/%3WQ3YQ3ZQ3\Q3]Q3_Q3`Q3aQ3bQ3dQ3eQ!#5<13hQ3jQ3lQ3mQ3nQ!#3`64:!#\&'9Q1`O1S4<Q1Qf<!s3&=Q3cf?!s3&>Q3^fB!s3&?Q3Xp-0!#3uB!#Rd8!#R#9!#R{B27!#R{+g01AW!sU7f3O6S4@O7!#SB&Q2=O8!#Rt:!#5@$i2G4__p!#Rz$G!uM'Y!#:4$f0O2f1O2Q2A!#9J,<!s+$Gf0Q4;!x3&p,2Hw!#R_/>!#4&$!#4G$!#4d$!#Rq`!s+$!#5V%!s+$C!t&-D!t<-E!tN-F!yV~;!#ZO'!yO$Q!yH$Q!yA$Q!y:x4@!y=A26Q27!#ZS%!|c%A!#YE&4B!y'-4B!y'C!x{2f1!#Y#$!#Jr%1Nf1!s2$!y&8!yO$!~I+!y6~!y6hO4Q3P!#3|$!s/$!#?[$!yJ{1Z!yJC!yGZ=!~PN!t1$F!~<&!~82!#A'+6O!sa%!~+~!~+~!~+T1[!w`z;!w`,;!w`G2@!|n%1!|n2!#Ee,!w`~!w`\O4!#@7-!#>/%g01B;S4CQ2\Q2yO2S4D!#L^$4D!#3R'!sT,Q!sO%37O2S4E!sO&E!#eU%!#@R'FeQ4Feg01CE!#E2%44g01DTS4GQ1!sI$HQ47Q!s4$Q2yQ2PO4S4I!sP$!s@-37Q1P!#@F%HO1S4J!#@I$KO2S4LeQ4LQ3{Q1TeQ1Teg01E3Q2\Q4JO2S4MeQ4MQ3Pg01FB!#E`-47g01GPS4NQ1tg01H!#XO'Q30!#eE5!#_&14OO3S4PQ2_O4S4QO4S4R!#4G&!v@$3!tM$SQ1F!#Ww%4O!#T8%S4T!#;1}S!|'E!|$2!#v9%!|,+!#lkDg01IhS4U!s7'm!wl$0O2O3S4V!#:g%!|N;!tq$!s1$!#?d~!#?d~!#?dRT!wY~12Q!wN24!#]]%oQ!#rU'!wQ=T!wQ~!wQ\!#4H%!|U%SO2!|R&3B!|R,O2eg01JKS4W!~'$PO2eQ1tp-0g01KVQ!~4$Q4QO3g01L3!~W-g01M=!sF-S4XO4Q!sm&XO2n!uS'20101eQ4ReQ3{O4g01MZ!#S1144!so%O2S4YQ4QQ1bQ4Y!#P6$ZO4S4[eQ4[Q2T!sP$4Q45!#5M%\Q4GO2S4]Q4]!s?$\Q4Gp-0f0!sM+p-0f1g01NiS4^p,3RNGQ47Q3uQ4G!#b5&AQ2\f1O2f0O2O1f2O4O2i2H1yi2I1si2J1k!wt$12H!wt$012I12Ji2K1n!s?&9!s?'H12K!xU$9S4_Q47!tb%!s/$5Q12!#5s,O4!#ei$4`!uf$]O1S4ag01P4!tu&!$/=8!s%/K!#i>0!#6R&bO1S4cg01QE!skF!s%%!#jK'!$3u&!#u`$!s$ES4dQ4cO2S4eQ3JQ23g01Qb!#rb$4fp,3FpI!#fs%4fO2!#@^}F!#u#&!#J%%g!#7i~2Q1pQ1oQ!#K7'!~{=g!#7N~!#7N~!#7NX!#3z$4cQ3J!#3z+J!#fw$2CQ4cQ4eO2!#@i$h!wid!#V[W!#8/$!zs$i!x3$!#<[+!#8pD4VQ4A!#8h$!s7&ig01RB!t$-dO2Q4iO3O3!s~&!y5?h!y5^1!#92{:Q!#6,5!#q%$O2S4jeQ!s&'3pQ4]Q4_O2O6g01ReS4k!s`&!#8,%]Q4`Q4aO3S4lO3S4meQ4m!~r$d!#5N%nQ4lO2Q11Q4ng01T1Q1yg01U>S4oQ2wQ1uQ2WQ1tQ2_!s/,1bQ1t!#_f&pQ2WQ3FQ45O1g01V_Q34O1Q1b!s;'!#9E$qg01Wj!#5l,9!s%1!s85!#y9,3x!#5G$rO!#5jCsQ48Q4Kg01Y!#LR$XO2Q4ZO5S4tO7S4uQ!v%%vdQ4vg01Y\p,2fxQ1yQ!uh%4pQ4q!sk%Q4Z!#c?%XQ2YQ2ZQ2[Q4sQ3IQ4sO1S4w!#xG&ZmS4xg01\G!$#}&!u[+!#874A!sD19Q!uNGyO1S4z!xD$5Q2aQ1{O1!s4-z!s7$!s90|!s40}!s40~!s4/20!s40!sl022!s403!s40b!s40c!s4+3<!s=-e!s=,;!s='|Q39Q!$$l$!sB'4!sY-i!s~0j!s40k!s40l!s40m!s40n!s40o!t9,8!s=-q!sK0r!s40s!s40t!s40u!s40v!s40w!s40x!{s%!{p$3!s$aQ1bg01]VS4{O1Q1zQ37!t9&HQ!#Q+8!#?jI!s%~!s%34b!{PA!s$gS4|!#mS%!v,-1{Q!s=8!|H%!sB9|!s=9}!s=9~!s=820!s=9!tA922!s=93!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=%!#\9$!s$c!t+$NQ4PQ1bQ4N!#wo$b!#P,%4NO2!#4r%N!#3u%4Q4]Q!#wa$}!tb$]Q45Q4`Q34!#]}%}O1O3O9S4~Q3s!#Mm&^!#^~$^bS50Q1d!#|[$2S51Q47Q!s9,Q!s[$O4S52!#@%$51g01`1!#=:+1u!#==&tQ!#}K&8Q52O3dQ1vQ1^Q3uQ4wO2f6f5f4f3f2g01a8S53Q4nQ4l!s+$!#Ac+f0O3i2L1lpB012Lf1Q4uf0O6ONQ3Rg01aVQ3yQ3uO2S54Q54Q1Yg01bBS55!#T@$cMQ4~O1S56f0!#{i$3DQ3yO1S57!$R6&1dWS58f0g01edg01g2Q48g01h@O2Q56!$;I$_O3S59!#~$'f!#ui$!#~1%f!vL$:O3S5;!#f-$i2M1rpB112M!tb%iI!#aZ/~O4S5<g01jSS5=!sA$3RNGg01kaS5>p,2fx!#@q$!#@Z%Q4xO5S5?Q!sC&f0!#}z'g01lh!u]$O2O1S5@g01n0S5A!#}v$Mbg01o=!sG%3S5B!sq$O4!#K8%5Ci2N1R!w#$NS5DO2Q3RQ54Q5D!s/'4Q1YQ!tt-Q!tU34!vo$E!tw,O4Q!v~'Q58f0Q2WQ57!$%P+3!wZ$FQ3{!{J%57Q3|!sK32FO1S5G!sK0!$&9';O1S5H!sB%1bQ57O1S5I!|H+!wx'JQ!wX,O1q!wX$OO2i2P2R'!uj$PS5KO2S5Lf0!uc$C!uc$5Q2\Q56f!$&6%57Q!xk/3!xk$5:O3!#kd,M!sO$<!vG;1Q5@Q!wC0Q!tB%!t9'3!t986!t9V4!t95!t#57!t#V5!t#2!u8&!t#19!t#V8!t#3!sT@9!sT0!tS&!sT<<!sT2!sL9=Q!z~1S5Mf0i2Q1x!y<$Q!s^=!$09'4zO2O1Q!}-,Q1bQ4{O1O3!tKB>!tK2!vW%ef0O1Q5Mg020FS5NQ3D!$Bl$Df1O1Q1!$1e$Df2O1f1!#55$!$EK$20dS5Of3f!y{$O!zm%O3S5P!t#%!$Cc%5O!#4t%!s/$0!$E:&3Df3O1!sA$!x0&S5QQ5!$5j%f4O1!t$$!sB&g021Nf2!tO%f0!#ZE/!s-%0i2R2b!$Da$Ri2S2b!$,>$S!s+$KS5RQ!uR45Q!yL$R!s+$S!s+$KS5Sf0Q29Q3wQ29Q4s!~[$S5TQ4w!#_5&s!#:6$!uS$Q29Q5TO!s1'4wO2O3d!$=E%8S5U!zq'!su,g0222S5V!s7%O2dO3Q4wO3S5WQ53!#:Z$Q3u!x51!#7S,f0!#7R-X!xN+@!xN2i2T1b!uu$Tf1Q5Tf0O6!s{<Q5T!s|/Y!s|+?!s|2Q5RQ!vB2y!vB&ZQ5E!vB'y!vB3Z!vB+5E!vB2[!vB1yQ3{Q!v=&y!v=%5EO3S5\!v=&5E!v=4!t~,B!v=/O4!uv,Z!uv5!s\,AQ5Z!u\03CQ54Q5KfBQ3P!|`;B!v:47Q5J!#4S+D!#4S6OQ5UQ5WQ1?!u<$T!uB4!x@,D!}h4012TQ5[Q5\!sf'Z!v&>E!v&82Q5Ef0O!#]>$8Q4w!s3,f:O4O4i2U3Hms!s9$U!s?%!s2/i2V4__rc!s4$V!s{$Ui2W4Hinv!s4$W!#^l&11!#^l40!sh$X3Hfr!s3$X!sSEY2H!#>x$Y!sRC!#<Z$!#`;'!sL-12Q000i2Z1e!u-$Zi2[5Hacc!u]%[i2\4Hac!uK%\i2]4Hsok!s4$]i2^3Hfb!s3$^i2_3Hv!s3%_i2`5Hpin!sk%`i2a4Hsc!#aJ$ai2b3Hs!sx%b!#@t<!};/3Ig022UO1!w},!x;+0!sD%42!sD/!#A9?5F!|X&!s2$!|X%!sF/3z!sF,3z!sF55G!sf-G!sF6H!sF-H!}`&!#AT2!#AQ'!#AL&!wj%O2ei2c2E!#eq$ci2d4Crod!s4$di2e2W!$J7$ei2f2Hd!s[$fi2g2H!#7~$go").
Qed.

                                                                    
  Lemma ihd_z1_bad : Z.land wrap 1 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Head3a.InflA_Head1.hx hold mod 31 <> 0 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzHdA2.ihd_Z1) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ihd_BH) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [11; 13; 14; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).
  Proof.
    intros H1 Hd. assert (W1 : wrap mod 2 ^ 1 <> 0) by (rewrite <- Z.land_ones by lia; exact H1). pre. unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 30%nat [false; true] [RVal (ELit 595056260442243601)]
      [(13, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst Rb (zw (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate + 0x23d0))) Mb s6a_rom) R' HR Hfr Hms.
    all: try rom_rd Crod.
    all: try (apply (proj2 (ihd_m31 hold ltac:(lia))); exact Hd).
    all: try (let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try (apply Z.nlt_ge; let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1BAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1BAD" T end; fail]|].
    fr_done Hfr.
  Qed.
End Z1.
End FXG.
