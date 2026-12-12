(* unit-d (ZIB_P DIST,           ): the P twin of           's               on the plain dsl build: the distance
   code's first level (infback.c [:520-526]). P's code +0xbe0 .. +0xc74 is LEN's first level (       's IbA_LenSym1p)
   with distcode / distbits (state + 112 / 124), shifted by 0x280 from the pull on:
   - the setup (dd_S, +0xbe0, a2 = -1 from IbA_Dist1p) reads distbits (a1), distcode (a0) and the entry, and tests
     bits >= here.bits (+0xc00): a hit goes to here (dd_B, +0xc74), a miss to the have test (dd_H, +0xc5c), s0 = bits;
   - from dd_H with have != 0: one byte off next (+0xc18), the entry again, the test (+0xc58): dd_B or dd_H;
   - from dd_H with have = 0: in() (a0 = s9, a1 = &next, ra = dd_R +0xc6c); in() answering 0 goes to in_fail (+0xf08).
   The pull / call / return lemmas are generated from IbA_LenSym1p (                  ). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbA_Dist1p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Dist2p () := KReplay.lz_vm "#$@yI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!sC<6modulo!sc=add!sC=mul!u#>e!s_=sub!y<9or00C:!y<VZlibSpec6zmodel;InflateArms5BITSv!x$Z6MemRel5cells!thW4D17b2DP5DPImg5psegsK!}i;3nat!zb4!sE21!u@a4cell!{PA;bv_unsignedC!zj8notK!#3}B2!x6g<!x6&State9code_bits!#4/=N00!uTA5bv_eqK!#4S:1!uh86eq_ind!#519x00I!#51U6CatSim6msteps!#5ubmkst!z_\3D6P6Segs6p7s6p_rom!t\W7CatExec6wbytes!#9o:?!s<26BvBase=Z_to_le_!sc$!#:v;4bool00!{mZ9!#71$Tac6reg_in!{/<4lis!}D?!sF%1K!tvA2!#5\;=pow_le_mono_rI4!sM&9micromega:ZM!s1';!sb%!u]$!#<P3!ta30K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!|_5!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!y|B1!sxA=!sx0C!xo<4fin!#>-<>pow_pos_nonneg!#5c7!#B%$!#@V<:pow!sf&!tU69SatDivModCZ_mod!sP&!s,&!{=@2!zwF8!sJF5!sJF3!ybE2!ybI3!#4tV3J6S7InflMem>zalu_sll_smallK!xu@!#3L/!tpE5Psatz06!sOK5!sOK7!sOK!w/?3Pol!u;8!sG0!shD1!tZK2!vzN1!zi@3!yyF!#4]E7!sIE5!#Kvd4zaluK!#PP?5Instr5aluop!|&G3!|&I1!#Dof?!#Do%GarbBase;BITSv_bound!}2c?!#Ef'_range!#7J+5Lists7ListDef6Forall02I!#I0Y!wT%8sidecond!#A2[!so+c_denot!#Ayc3mkEC!#:8:3app!#C'dNoVals!snd2F!#D_d3F0'K!x1j1!|aG;branch_!sX$2K!~&ee!#:9$!soj1!v'k5!sok3!soa6region!uO\!v@43!sok9!sok6!sok8!sokA!#]n?!v`l@!}#T6!#==E7!#G'75False!#7M[!#ad-ed!#[5`<cell_read_at!#X%78!#X%$_r!#a[<of_nat!sF<9mod!#EU$!#II5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#R|;3na!#R{8!#BH14!#\A_3rdn!#`uC1!#['Rbytes_le_to_Z!yj<7add_0!zS>4la!#Qa=4lxor!}5e5zaluw!~fF6!t:W4J6BP9IbA_LenSp=ls_idx0_probe!#P#cctab!~W%bits!#ErB1!#E%`9scs!#E&i=!t`%_of_rev!#e~73and!u$\!t8,7pins_ok!#\s<prod00I!#9yi0K!t7A1!#8~evv!v5d8vb_go!#HCf8f!spk7rg!sp$!#MX`!#Cf&!#MVa7flat_ok!#Lh<snd!t1a6sok!t0@fst!#6wJ>Riscv!sE+8store_ok!w[d>symex_!sv'!#AA2Peano2l!#aD54Znat5Nat2Z6inj_le!#;UA7!#>w%!#@1<to_na!#4'd8!y~&!zpe;!v;&oundC;!#8kUD17b4J6BP:IbA_Dist2p3FXG5ddB_C!tnd4RVal!#ME`9sym_state!#MHl<!~@bsentry00K!smh1I!v?k!#3ya3run!zQe!uK$!t_%!#3`;6length!#5xaregs!#3i\!wL+_reg!#93echang!#M`[!so-sr_pins!uMa5sr_i!#8nbinv!v~d4s_pc!sia9mem!#C~_!v2+_log!$&s9x!$&s98eq_tra!wVc6sr_ge!u7[!#4p,6szwrapC3!$,U$7tactics<f_equal_help!ty^Aux>!t0%32!#Su%!#9Nn4dd_H!sxtB".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side_step :=
  first [ match goal with |- context [szwrap 32 ?x] => rewrite (szwrap32_small x) by lia end
        | match goal with |- context [szwrap 64 ?x] => rewrite (szwrap64_small x) by lia end
        | match goal with |- context [?x mod 2 ^ 64] => rewrite (Z.mod_small x (2 ^ 64)) by lia end
        | match goal with |- context [?x mod 2 ^ 32] => rewrite (Z.mod_small x (2 ^ 32)) by lia end
        | match goal with |- context [if ?a <? ?b then _ else _] =>
            first [rewrite (proj2 (Z.ltb_lt a b)) by lia | rewrite (proj2 (Z.ltb_ge a b)) by lia] end
        | rewrite Z.sub_0_l
        | rewrite Z.sub_0_r
        | rewrite Z.land_m1_l
        | rewrite Z.land_0_l ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ => rewrite ?szwrap64_32_small by lia; repeat side_step; first [ sep_solve | lia ]
  end.
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; rewrite ?ls_idx0_probe, ?ls_idx0_probe' by lia; f_equal; repeat side_step; lia.

(* the decode's side goals: the index is BITS(lenbits); here.bits / here.op / here.val off the entry *)
Local Ltac ls_side TAB :=
  rewrite ?ls_idx0_probe, ?ls_idx0_probe' by (first [lia | nia]);
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_bits _ =>
      apply (ctab_read_bits DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 1 = Some bs /\ bytes_le_to_Z bs = code_op _ =>
      apply (ctab_read_op DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (ctab_read_val DPImg.psegs _ _ _ _ _ _ TAB); rewrite ?Z.mod_small by lia; lia
  | |- _ => rewrite ?Z.mod_small by lia; lia
  end.

(* the code points: the setup, the have test, here, in()'s return *)
Definition dd_H : Z := (addr! (AddrP.f_inflateBack + 0xbf8)).
Definition dd_B : Z := (addr! (AddrP.f_inflateBack + 0xc10)).
Definition dd_R : Z := (addr! (AddrP.f_inflateBack + 0xc08)).
Definition ddH_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xbf8))] [].
Definition ddB_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xc10))] [].
Definition ddI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition ddF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** the setup, here.bits <= bits: to here *)
(* zlib 1.4 (                 , STATEMENT EDITS in this text, read off inflateBack + 0xb78 .. + 0xc0c): the setup
   sets its own a2 = -1 (+ 0xb80), so dd_hit1 / dd_miss1 take no `a2 = -1` premise; here.bits is in s9 (x25);
   dd_call1 loads in()'s descriptor from the frame cell FR + 120 (+ 0xc00) *)
Lemma dd_hit1 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n bits hold db : Z) (tab : Z -> Z),
  getr R 19 = zw S -> getr R 22 = zw bits -> getr R 18 = zw hold ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell DPImg.psegs M (S + 140) 4 db -> cell DPImg.psegs M (S + 128) 8 A -> cells DPImg.psegs M A 4 4 n tab ->
  code_bits (tab (BITSv hold db)) <= bits ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R' (zw dd_B) M s6p_rom)
    /\ getr R' 10 = zw A /\ getr R' 11 = zw db /\ getr R' 12 = zw (A + 4 * BITSv hold db)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold db)))
    /\ (forall q, reg_in q [10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n bits hold db tab H26 H21 H18 HS HS2 HSa HA HAn Hb Hh Hdb Hix C124 C112 TAB Hcb.
  unfold dd_S, dd_B. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold db))) as Rb.
  symex DPImg.psegs ddB_C 30%nat [true]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (22, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 16); (36%nat, 2^63); (37%nat, 256)]
    NoRegions [S; bits; hold; db; A; code_bits (tab (BITSv hold db))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb78))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDH1" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (25%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the setup, bits < here.bits: to the have test with s0 = bits *)
Lemma dd_miss1 : forall (M : word -> option byte) (R : bvmap 5 word) (S A n bits hold db : Z) (tab : Z -> Z),
  getr R 19 = zw S -> getr R 22 = zw bits -> getr R 18 = zw hold ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= bits < 64 -> 0 <= hold < 2 ^ 64 -> 1 <= db <= 15 -> BITSv hold db < n ->
  cell DPImg.psegs M (S + 140) 4 db -> cell DPImg.psegs M (S + 128) 8 A -> cells DPImg.psegs M A 4 4 n tab ->
  bits < code_bits (tab (BITSv hold db)) ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_S) M s6p_rom) (mkst R' (zw dd_H) M s6p_rom)
    /\ getr R' 8 = zw bits /\ getr R' 10 = zw A /\ getr R' 11 = zw db /\ getr R' 12 = zw (A + 4 * BITSv hold db)
    /\ getr R' 25 = zw (code_bits (tab (BITSv hold db)))
    /\ (forall q, reg_in q [8; 10; 11; 12; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A n bits hold db tab H26 H21 H18 HS HS2 HSa HA HAn Hb Hh Hdb Hix C124 C112 TAB Hcb.
  unfold dd_S, dd_H. symex_pc_lit.
  pose proof (BITSv_bound hold db ltac:(lia)) as Bi.
  pose proof (code_bits_range (tab (BITSv hold db))) as Rb.
  symex DPImg.psegs ddH_C 30%nat [false]
    [RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat)]
    [(19, EVar 32%nat); (22, EVar 33%nat); (18, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 64); (34%nat, 2^64); (35%nat, 16); (36%nat, 2^63); (37%nat, 256)]
    NoRegions [S; bits; hold; db; A; code_bits (tab (BITSv hold db))] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xb78))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DDM1" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (8%bv : reg)|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|]. split; [regv HR (12%bv : reg)|].
  split; [regv HR (25%bv : reg)|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have != 0: one byte off next, the entry again; here.bits <= bits + 8: to here *)
Lemma dd_pull1_hit : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
                           (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 11 = zw lb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 8 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 1 <= lb <= 15 -> 0 < have < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  BITSv (hold + byte * 2 ^ bits) lb < n -> (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPImg.psegs M A 4 4 n tab ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)) <= bits + 8 ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_H) M s6p_rom)
                (mkst R' (zw dd_B) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 8 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ (forall q, reg_in q [8; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Dist2p ()) [] "#-H6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000g002]Q!t@$3IS1?!t7$!t/&@O1S1AQ1:O2S1Bg003nS1CQ!s%@!s|+4LS1DQ!tU$4fS1Ef:g005hS1FQ1Ag006KS1G!t</Hg006iS1Ig007ES1JQ1AQ1HO2dO3O2g007hS1Kf9O1O3Q!t%$Q1Ef;Q!sw$Q!sr&!u%$LO1S1MQ1IQ!sk&M!sk&Q!sf5<!sf-?!sf&NO1S1O!sf-O!sf-6!sf1=!tN1?Q!w]%PO1S1QO1S1R!sn-R!sn$S1S!tY8>!sq1N!v5%T!sf-T!sf&U!sf8?!sf-!x[$V!sa-V!sa&W!sa%:!sa1@!u|1L!tI%X!sf-X!sf&Y!tI-g008mS1Zg009HS1[g009dS1\f@O2Q1[f@g00:BS1]Q1H!t%'!s%/!xg&^O1S1_O1S1`O1S1aO1S1bO2S1cO2O2!ts$Cg00:_S1df!tr%!{W$eO2Q1\O3Q1[Q1\fAO2S1fQ!tU$;?S1gfBg00;\S1h!sZ$!w^$ifA!s{%cO2Q!u0$<9S1j!sf+kQ1[fAQ!u%$f@O2!sS%ZQ1kQ1jf!wb+2!vB$S1lO1S1mO1S1n!sP+j!sK$3O1!sx%o!s_,!uZ$p!sO+f!t:-!sF$!uu$qO2S1r!sK+o!sK$g00<US1sQ1c!t+'O2S1t!tm/[!tm0!~g$uO1S1vO1S1wO2!|R$=2S1x!tr$gfC!sq,Q1gfJ!s5$!sY$y!s~%j!s=,!#42'?!yr$!s$'S1zO2fC!sU%[g00=LS1{Q1gfHQ1hfC!vg&G!vg%fFO2fIO2Q!tQ+KQ1hQ1ifJ!sh%gfLQ!tK0LQ!t/$K!u4&>bg00?fS1|fOfLQ1ig00@nS1}Q!s%'g00AMS1~!tk$20O1S2!s0$2fKfDO7g00AlS23Q1|fPQ1gfN!t>$Q!sh-Q22O1S24O1S25O1S26O1S27fGO5Q!s_%QfH!sQ$~O1!s<$1:!xf'gfQ!sv$g00BoS28Q19f0O2S29!v>$Q29!sJ&z!v/%g00CYS2:!{J$>fTf1O1g00D2S2;Q1=O1O3O1!#6P$i201xpB1120Q1jg00DTS2<fHQ!w5%NQ1hfI!w5&M!w5&LO2O1O1Q1gfM!~`$!t@$EoS2=Q10f0O1Q10f!sH$Z!tQ$0f2O1f1f0!~z&CQ28f3f2O2!s/%1O2O3S2!#91%!sI,2f1!sI%2f0O2!sc&0f3O1!sA$3!sV%S2?Q2>!sB&4O1!t$$3!#9#'FMf2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S2@Q!uR42?!vU$1!s+$2!s+$3S2Af0Q19Q1F!s+$G!#<W0!#4V1!s;/Q!{_&2B!{l,!s$/S2CQ1IO3S2DQ1KQ2CO1S2Eg00G1S2F!vN$CO2!vY+Q19Q2D!v[$!s1$EO2O3dO4i241HpB2124S2G!#7O&!t{$!t/$Q1J!s2%O2dO3Q2EO3S2Hg00GKS2IQ1:Q2!#<k%GgS2JQ1B!s%$Zg00HAS2KQ1|g00IES2Lp,2fxfVf1fWg00JGS2MO5Q!s>'0Q1K!~`4!#?~1?Q!v+=NO1S2Og00KSS2PfW!su$gfU!~F%1g00LVS2QQ27!{,&!#4A&!y^$2MO5O3!z]':Q1Ef0!#:I&R!w-&RO2S2S!s~&RQ1hfM!{n&QO2S2TO2O2S2U!#;7$!so7T!so&VO2S2!to'Q!|?%1S2X!s^;V!s^&YO2S2ZQ!sO=X!sO&[O2S2\!t/$sfO!ua-!ti<G!w;-!#;t$2]O1S2^O1S2_!s}&`O2S2a!u-&T!#6P$Q1{Q2UfPO2S2b!vk$!t2??Q2^!t+%c!sz&dO2S2e!{$$<fLQ2b!x@&3Q10Q1AO1S2fQ1Dg00MSS2gg00N3S2hf0g00O;S2iQ2fQ2YQ!s/&`!s/&!tA0]!tA%j!tA$!sP'R!s/'[!s/'V!s/'dg00O[S2kQ2fO1S2lO3!s$02g00P;S2mO3S2n!u`,2f1O2S2oQ1EfX!#4r$!#6R&51q!~o$5!#60$!s$'i262R'pB0126O2i271b!s3$7Q2@Q!#3A02N!vP&pQ2OQ!~@&N!~@3p!~@,O!~@&!~;'q!~;1N!~;-N!~;&OO3S2rQ!~6&p!s+$!~1,Q!~+$!}g+WQ2DfXQ!}{1f1Q2PfX!y:&V!}3&Q!}-+O!}-B!|n+SQ1hfN!|n&R!|i%sO2S2t!yw1!|V+R!|V+u!sF0ZQ!s72!{~'P!{~;!{I+U!{I-t!~C%v!{I5!z|+MQ2v!z|+2fQ!y1+!y$%Y!y$/!x{7!xu'!xp%g00P[Q1HfPQ1nQ2kg00QBS2wO1g00QnS2xQ!s3&RNS2yQ1C!s3%lS2z!s3'SJS2{g00SnS2|!s;'TYS2}g00U8S2~Q2~g00UXS30g00V8S31!#G'$VcS32Q1CQ1\O2S33g00WFS34Q!s<&HO2S35O4g00WmS36O7S37g00XMQ!t9&Q30O2S38g00Xof0f2Q2FQ!}x$YaS39O2S3:Q1D!s9%ZAf0f2O2Q39O3dg00Zm!tK%f1O3O4S3;i284__ff!{5$8i298__varmap!s8$9i2:5__wit!s5$:!#Hz$!tv&<f0i2;7__arith!sG$;S3=g00[LS3>Q1HQ1bO2S3?Q3<Q1j!s`$b!#B%$1\Q1cO2!w}+000S3@!sK'!t,$Ag00\4S3Bg00\PS3C!sw%!#?w$!#?8$<2Ha!xF$<S3DQ3AQ3B!si'!t'/!sF$EQ!ta$fRO2!t]+fSO2S3F!t_'!{|$TO2S3G!ti1!t%&!tQ$fU!tP,!tJ%!tG1!sk$UO2S3H!tQ1!tN%Q1qO2S3I!v1-q!v1,r!v13J!tI/Q1q!tJ3S3K!tM1r!un3Lg00]4S3MfZQ!#N2$!up$ZO2S3N!s\'eO2S3O!s4'df!s9%!t[1p-0Q1CQ2k!|0$Q!|8,]eS3PQ1Cf1O2S3QQ!|8,^CS3R!zx+2}Q!|%$Q!{|$^gS3S!sB:_KS3T!sB7f3O6S3UQ2{!sD7Q!|u'_oS3V!{P$3O2S3Wg00`RS3X!|u'nO2O4Q!|m%YO7S3ZQ2;Q2~O1Q3YO8Q38Q3;!{y%!{m%!{d%i2=4__x!#F7$=i2>4__p!s4%>!v<&1Zf1Q1jf0!t3$S3[O2S3\Q1jf1!s8$!wb-=!s+$>f0!wX&XO2S3]fXfFO3!|[%i2?7__sat22!s7$?i2@!s7&!sH%@i2A!s7&!#:/$Ai2B!s7&5!s7$Bi2C!s7&6!s7$Ci2D!s7&7!s7$Di2E!s7&!uc%EO5!t`$!{/$PO2!#R@&!uF$^O2!|V&QQ3=Q3?Q3@Q3DQ!|m'!sM&_!{E-n!{E+3^!{E3`!{E1n!{E5a!{E0!sh0!sF$b!t]&U!~5/VO2S3c!~50WO2S3d!~5>X!~5F!wi$e!~53IQ3JQ3KQ3LQ3Mf]!|t/]O2S3fQ!|i/_!|iLQ!|Z,Q!|U9Q!|P9!|,@Q33Q3XQ3W!{h+gQ3UO7!{h,g!{h=!{`%!{X%S3h!{[+!ue&0O2S3if1!uv+!~p$j!{[5S3k!{^$f[!y6$f[fI!{[,F!zM%41!s7$Fi2G!s7&!{l%Gi2H!s7&!sY%Hi2I!s7&!{l%Ii2J!s7&!{l%Ji2K!s7&!{l%Ki2L!s7&!{l%Li2M!s7&!ug%Mi2N!s7&!ur%NO4!yg&2TO2g00a9fNfR!{i1_Q3`Q3aQ!zU+!zH$l!zX,!zE$m!{v'e!{v3n!zQ0Y!{u5o!zT6YO2S3p!|#3q!zW3^!#85%r!tY&^O2S3s!zZ0`!zZ6S3tQ3hQ!ww%[fXQ1wO2!#4T-!wl%!wa%!wV%!wK%!w@%!w5%!w&%!vw%!vl%!vV=lQ3nQ3oQ!u83rQ3t!|4p3gQ3Y!{_/!sM<!|^AWQ!#CG+G!#`I$3u!#9X'O7!|]C!|Q&3iQ3[O2!s1$jQ1[f1Q!sm$!#9&/f0f\fJO2!wA~!wA&>Q1H!tO$S3v!#7t+3u!#@;+]!sH,w!yJ3x!#8#/3u!{05y!#8#0!sh+S3z!{%'{!{%3`!#6Z-`O2!z{0b!#6W8!s%%Q!#oM-2iQ2wg00bHS3|g00c4S3}!#>x$c]S3~!s1%dFS40!xC'2!s%j!#\t$aO1S41O1S42!#Ym6!s$B2S43Q!tt+oS44!s1%eXS45!#A+$g00f9!s<%fZS46!u='!#gT%3Q!s9&\O2O4S47!#T,%g;S48!v@$!t4$9O3O3Q!v9$!t>%Q!v/,?!uW@!s%4!u_CS4:O1S4;!uU%<!t='!t[%7O2S4=Q!t^7!sP+=!sS&1~O2S4>O3S4?!u3<2!s%j!u{;2Q4!ud@!s$L2!v#16O2S4@!s4'2O2!v/5!y0&Q4@Q4>!sE%!usz!s%~!s%?!y:$!s$~!s$H!w^24O2S4A!z_&!s$,g00gdS4BO2!#:S&O3!#MN,hPS4C!sl$!s+-!#M`$!sw$Df4Q!#W%%O4f2!s2-1!sM&3O2S4EO4!#;GCR!#DU[5!#DU&4F!#;o+!#O::hn!s?7O5S4G!sc+!tCEg00iRS4H!s7$5Q19O3S4I!#<=&8O8S4J!tZB!s=;!u;DQ!txPQ!#Pt%!$%<%2S4K!vM+LO8O8!tuZ37!s_C!tjM5O2S4M!te+N!uUM4Q!uE-O!uEG4O!u-`4KQ3XQ!xg,1Q1mO1O3S4P!tV&!vnD!#CI9!#VK86O6!#CaMwO2S4Q!v/+R!t\\4N!t_;7O6S4SO7S4T!t&Z!xCF!y-&?!zr+U!uJ+V!tg;8O6S4W!uh-!#YwAj5S4X!v`&4KO3S4Y!yf$!}|/!s$/!#GG@i2O4__x!#fA$Oi2P4__x3!s4$Pi2Q4__x4!s4$Q!#QP$i2R4__p!sV%Ri2S4__p!sV%S!#D@83AQ3z!#EV%4Z!#Ep-f4!#V22!#O1&6O2S4[!$-<%!|t$\!sO0!s?%4O2Q1jf5Q3^O2Q1Zf9Q1[f5!ye$O!$,H'\f9O2S4]f;!s:&[!s:&f=!#H>%hf8f9O2Q!#H92!s+J!#T$&O!s+$P!s+$Q!#T:$!s+$R!s+$S!#OJ$b!$0-%jf^!#Z]$3Nf^fb!#P}%^O2S4^fZf4f6f7f<f=fHfLfQO?!#K[^i2T!#Su$50!s7$Ti2U!s7&!#U^$UO5!#qK$g00jXS4_g00k_S4`fNfRO3Q2sO3!#T;AW!#[j$3]!#T-&p!#[V=Z!#[VEZO2S4a!#[V@_!#Kz-_O2S4b!#K}/a!#K}5!zW,!#RK2!#>c-2O2S4cf1Q4EO4S4d!#>D'!}SBlKS4eQ1CQ4YQ4UO3g00lnS4fQ!s<&UQ4YO3!#6p&!#[PDO!}@%!|_-D!s+$gQ1hf0f1O2S4gf!$2@%2Q4g!#qg%!zR2f0f^!vv&]O2S4hfY!#Vaa!tV/O!t%&SO!vU$ifT!t^%TQ4iO2!yQDX!#b=-YO2S4j!y[&!xn0!y[3[!y[F[O2S4k!y[3vQ3xQ3yQ!#Rc4b!yg/b!#Rc1d!#Rc;!#5F/!#Rc&Q3|!#J]0!#MZ$!$5b'7O1S4lO1S4mO1S4nO2S4o!sX1!#N7&25O2S4pO3Q4p!#K]4oQ!#NR$q!s7'9Q4o!#GL$Q!#GG$!t]8!#K{~!#K{~!#K{21v!#JsE!s$-S4r!s;7sO1!s$OS4tO1S4u!s>5v!#>8$w!w-'4!s+$!#V;$!#FK$Q!#Uk$Q4A!#U[U!s%~!s%&4:O1!s$aS4x!s;7y!v8%z!zw-!ux6!sE/!{d%0O2S4{!#Y#W!tW7O1O2Q4q!#WhR4!y~7!#Qc04mO2S4|Q4@!t{5!x~+|Q!uB@2!s%~!s%~!s%'!xS$!s$~!s$H2!#6?,A!#ZG-wQ4?!#VF0!#5z'!#VC&!#VE+Q!#V@:5O2S4}!#V@=!#V6F!#Sn~!#SnO!#Kj'!#S[~Q!#R{,4V!#RNGV!#RN`U!uR$!#R;a4L!#S\D4Q!#Qp'!t6E!#Q3[!#p8H!x:,7!#RC~Q1CQ14O2S4~!v~'!#Qx/!#|%\!#GM$3WQ!#RA$4KQ4UO3O3S50!x8+!sl?50!#Rj07S51!#Ro2!#|qG!#HG%!#RY$i2V4__x5!s4$V!#Rg$!#R_$!#D-8!#RE15O2S5!#RH97O2S5!$Y^&6!#Fm14\Q1jf6!#R>&Q4[Q1[f6!#R?3:O2!#R<&!sr$f7f9!sH+!t$$;O2f>!sY-Q1gf9Q1hf:f;O2O2S54!#Rk$54Q3w!#Fd3!s+O!#Rm<V!#Rs-!#Rm$d!#Rm'`!$$<$`fd!#I2%`O2S55f\fa!#Rl%>f?fJfNfOfSO@!#L'^!s+$T!s+$U!v00UQ1hfPQ3G!v1%6!v1&6!v1&g00mU!$Cl%hfQQ3H!sN%7fT!#LQAY!#R|%N!#LG&k!#LG=\!#LGE\O2S58!#LGLc!#LG-cO2S59!#LJ/e!$/`~!$/`G!#}z'!#^x$5:!$/p05;!$/pY5<!$/p0!$aw%0O2S5=f1O2Q!$/k75!$8K$f`Q1p!zU$N!#S7`!z2/!$Gr%!wB%{Q57fTO2S5?!z,&?!z?&g00o5fQ!$\u%WQ1hfR!xm&VO!$\u$UO2O1S5@!$\V%!sx$2<Q5@O1S5A!sv&A!#36%g010ES5Bg010fS5Cg011oS5DQ1|f]g0136S5Ef\g014;S5!$N,$iQ1Cf[!s-&Z!s-&V!s-&X!s-&W!s-&U!s-&T!s-&S!s-%Q2<fR!u<&XQ1hfSQ3dO2S5GO2S5!$1>$5IO1O1Q2k!y6$!#C%2O3g014XS5J!s0$5`S5Kg016dS5LO4S5MO3S5Ng017iS5OQ39g0192g019dS5P!$ba/!s%e4nO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kg01:mS5lQ1\O1O4S5mQ2iQ!xF$<6S5nQ5PQ!sj%oQ1yQ27Q!v&%!se%pO1S5qO4S5r!s]+=?S5sg01>HS5tQ5q!z_$!}I&3S5uQ5tQ!ss%1zO3S5vO2S5w!se%Q5n!sX'!$f?$!t<'!t7$xO1S5yO4S5z!sU'sQ5tg01?OS5{!ty$!u`$|g01@Xg01Aag01Bjg01D3Q4`Q5lg01E<S5}!$ZN&5~!s]$gO1S60O3S61Q5~O2Q5{g01EZ!s[$y!sI$iO1S62O3!s3$hO1S63O2S64O2Q1!#7j$65!u_'Q1HO3S66Q!uT$67!uT,!sJ/!uY1xO1S68O1S69O4S6:!sZ'!zI&FcQ5{Q62Q5lQ1VO1O2S6;Q!sR%<Q2kQ5!{Z$S6=O3S6>O3S6?O3S6@O3S6AO3S6B!#9VA[O2S6C!#?<+\O!$2h&4h!$2]16D!#9c/^!$2\36E!#9f/4!$C]26F!#9_<>!#=O&6G!t[,aO!$4E/fbO2S6H!te3I!te0c!te5J!#;M5c!#:R/!sM$KQ3Mfg!$<>$6L!tQ&g!#`Y1i!$<;66M!$Cr~!$Cr74!#;$,6NQ3UO7S6!#x7'g01GU!t#VWQ4fQ3!#h4&O6!#;pH!#;m,[Q!$D_%6Pf!zl$Q!#fn$f1Q1\O3g01H9!#C|9>!#C^$cQ1rO2fcfQ!#;}li2W!#nt%!$<Q$Wi2X!s7&!t2%XQ!$rN%Cg01HVS6RQ5MQ5kO2Q!s1&!#6&%2O3O1eQ!#;A%!s@$mO4eQ5B!}m$NQ5rQ6Ag01I[S6S!sK%1gf[!$u$$27fTfTf<g01JfS6T!#;9$1!#kb%fUf0O3i2Y1z!vv$Y!}q<6CQ6DQ6EQ!|`>6GQ6IQ6JQ6KQ6LQ6M!z^B!y/GW!#n=GS6U!uJ,0f0!#mm&S6Vf0fbO!#s@$!xEf!s+$W!s+$XQ1dfT!$R3&hQ1Vg01KDS6W!#jM$6XO2S6YO2S6ZO2g01KdS6[fTQ6Zg01LGS6\!#M'+TO2S6]Q1!sF%O2S6!#M\%!s;'!t5-Q1VO2S6_O2S6`O2S6a!t,$M2S6bQ6]Q6^!s+$ag01M[S6c!s4$]Q2Fp-0Q6]O2!{{$NAS6d!#Oi%1[!vV$!vj$!#zN$C!zV%NfS6eQ1[f1f0O2O1i2Z1y!sM$Z!sS%S6ffTfT!$ig$fTO2Q6ZQ6`g01ODS6gQ!#Pz11!$~H$!t:-!s19]!sS&!s}$g01OjS6h!td+PMS6iQ1]!td&4O2i2[1m!sc$[!s+$3S6j!vN$H!$kQ%1HO2S6kQ6YQ6_Q!tg9h!tgFh!tg/Q!tb'Q6iQ1h!t],!tX1l!wz%!tX'!x'$mQ6X!yH%Q1S6ng01QVS6o!t\,6WQ6W!tT:6o!tN'Wf0O1!t>&0S6pQ27Q1VQ6mO<S6qOBOBO<O6!~3`!$I6$6_!#uN,!s4%!#;l$6`!#P'<Q6_!#P+?!sb0!$c_'!#<a$rQ3<Q59!#<z/dO2S6s!#;O2t!#<z/e!#<z4u!#<z5eO2S6v!#<}2wQ3M!#<]%S6!%,r$\fiO2S6y!#=$/k!#=$7zQ!#<}n5;!#_&Eg01R5S6{Q1C!$5E0a!#C&$|Q5:O3S6}!#=N'~!$Q^j!#]M,!$QNI5=Q1[f0Q1tO2S70O!$QX0!#Zf0!$QX$dfRO2S7!#7dwi2\!#<~%!$[2$\i2]!s7&!$[2$]O4O3O6O8Q2JQ2xQ1=O1S72Q7!#]/$DQ1;Q72O1S73g01RXS74Q1|f^!$tL$Q6RQ5Ef]Q!#QR-\!#QZ1!#QB&Y!#QZ1V!#QZ8Q2<fS!#QR%YQ1hfTQ3!zF$fW!%1X%!#QI;Q5JO3Q5KQ5LO4S75Q5oO2!$xM'7O4g01SYQ72f0O2S76!%1o&g01T;S77f0O1Q6RQ75Q5qO2S78O3O2i2^2bs!xS$^O2!#@20r!#@20wQ6@Q!#?e-!%7a&U!$P^-gf\!tc$S79!#[G%!s8$zO2S7:f0O!$w,&Yf@!$':$1\O2S7;g01U8S7<fTO1O6!t'+!#B$&!u$$=!t70!sA'oO2S7>!tC&?!tC'Q7>!tD&@!s4$=!$R@$2!u[3w!u[1zQ6?!u[/2JQ!yG/73Q!y:%_Q1K!%6-$!#NY$O4Q!w9,Q!w4%fUO3!ud&^!ul'Q!#Cf%fT!s`'fSfSf;!tB&S!vw$D!tM$!#A:$!#CYu6UQ6Vf0fa!#B3|S!#@|/6W!vE+1S7AO2S7BO2S7CO2Q6[fSQ7CQ!#B%$3FQ1!s7%O2S7D!#3g%!s;&!#Aw/!#`H'7EO2S7FO2S7GO2Q6bQ3FQ7D!s+$GQ6cQ3FQ3F!#Ar%3FO2O3Q!#Am<6ffSfS!#AC%SO2Q7CQ7FQ!#A>^!#@V'6kQ7BQ7E!#@K_!#?r'6mQ7A!#Ux'6nQ!#?bKp!#VN'!sd'!#@f%!vr,HO<!#?aP>Q1HQ7E!#?I-!s4$!#>;$7F!#?I=7E!#?I?!sb0!#hE>6rQ6tQ6uQ6wQ6xQ!#=cq3gQ!$I^0!#<h_!#>#'<!$<L'!$gCN!#<s$wO2S7I!#<s0!|2&!#f/%!#<{1cfQO!$gU_!s+$!~Q6!s+$\!s+$!#<b+7;Q!#7u'!#6E:!#<Y&78!#7E$!#6N?!#:\&yO2!#6W-!#7v0z!#7v/67Q6>!#6Z$Q5G!v_$!#9O&!#Sg$hg01UYS7Jg01V7S7Kg01VUS7LQ4`Q!#a2%fWO3!s2'O2S7MQ1gf0fYO2O!${X'HO2S7NO2O2S7O!s5$Q!#;G&7:!uX$!%6W0!#8]'!ti%H!ti7Q7JQ7Mf0O2Q!t%'P!t%8P!t%?I!t%7f0!sy$S7QO2S7R!s|8R!s|8!$}}5!ur$SQ3!}n$!~O&N!#H%17T!~R01H!#I[37U!~U1N!#IQ17V!#bg5]O2S7W!tI$s!#K//_O2S7X!tS3Y!#K//`!tR5!#|7/Q55!tR3[!#4+L!$Pl'!#}G5!$BR44p!$6^6iO2S7\Q4AO3!$Bn,~!zE%]O!$Ah@7\Q4@O3S7^!t2,!$g-%!$3IM4}f6!$3?<!sO-!$3r$6O2S7_!$3r-S7`f3!s5,!$c$E!$/B;!$'{0!sd8g01W]S7a!#cMT!$+91!#xo%!wH$b!$,Z&@O2S7cO3O3S7d!$+n+4U!sU'yO2S7eO3S7f!$+nG!sf3zO2S7gO3S7h!#z-/O7S7i!$3g`KQ34Q7c!#PU&7j!$1$v!#|5%!vL%P!%5q+7k!$\=:9O6S7l!$_#u:O6S7m!t#]!$^?;;O6S7n!t#-!z+]!$3E5!#UY-!%j0&!#Og$S7oQ35O3S7pQ3XQ!yxJ!y_%!t7%7o!#VK$7q!#?Z,!$3m\!s+$Vi2_4__x6!s4$_!s+$!$3s&B012Si2`4__p!$_|$`!#5lA1ZQ3jf6O!%aO,1!%aO%4!#<]$gf3!%aO03!%aO$1!#;g$rQ1[f3f5O2S7s!$&b18O2f:O!$46,8O2f<O!$3},7O2S7t!$4$$!#;x,6Q1hf7!#<s'u!#;u$1gf8!tY18!tY$Q1gQ7u!#<'2!#9}+!s+>!$4:B_!#oZ$!s+$!$`5%!s+$`!#ol$k!$4L'g!%;r%jffQ1pO!#HV${Q1gfhQ1hfc!#;l%gO2S7vO2O2ffO2S7w!s>&!s3$xO2fffgfifkQ7wfjfAfNfOfTfUfZ!$5#l!s+$!#Du5Q7JQ7KQ!#Bg0V!#Bg-Q5HO2S7yg01XAS7zQ5HfV!#odt!#=E%!$_c2d!#:eB51!#3#'51!|kOS7{!{w0!#?r$1gf0!#hp$!yg$S7|!xD%7|!#__%!sQ01Q1hf2f3!sQ%}!sQ&}!#`25!z-/S7~f0Q6vfafff@!%W?%!#Utr!#tM~!#tM2!#f-t!%In'p!#:{+80!#O~j!$9L+7O1S81!%8HMS8!sb%!#e{$jf0!tq$S83O!#P-/!sz$!xo0S84Q!#evxO4S85O6Q1gQ5GfXO2S86f3O6Q4_Q4`fSfWO3S87f4!#`~465O2S88!#K^%!#`c%!#`X$88!#6Y0!#Oe/67!#Oe0:Q6=!#Oe/!#`^>!#8<%\!#N9&!#4+2X!#Om/89!|w$fZ!}3$!#8j$!th-!#R$@2<fT!#77%ZQ1hfUQ3pO2O2fX!#g,$S8:O3S8;O!#au3!#P>,!uBN89f1!ttH!tA=I!tANf1!#Pm$8<!t<Sg01YR!#dP$ZfYfR!tF$g!vF'Q5I!u:4f=!#3Yp!#@#+!$q#84cf1!#LL,8=!%Da]!#E784O!$UXE!#\TF!%'9'8>!#4NE8>!$YJ%!#:HJ>!#CJ,ZQ3i!$r6$[!#:A$!#BD+!s<&!#:+%!#A$?!$1D$!|#&fQ1hfaQ6!#@-$dO2S8?Q6sO2fgQ8?f?fMO!#rE$!#:@~7SQ7TQ7UQ!#V}17WQ7YQ7ZQ!#UiN!yn:!yY-!#IA@qQ!$w@+!#JX07bQ4KO3O3S8@Q5:!$wYO!x1'!$ux'gf0Q8<O2S8A!#q#0!#?j%Q1i!#H=%8B!~<-!$wn/f0Q7wfjO!#bM~!#bM$:Q7yQ85O6Q!#9T%!#9H%!#bQB!#b'$65!#7\M!sY&9!#b^=6:!#9w0!$Af'f9Q1j!#:|&9!$81'6;!#:b4<O4eg01Za!sk%O2O6!s$/g01[BS8C!sW+!$CD%mQ6BO3O4S8DeQ8Dg01\J!s?$!t%$^Q75!%vZ$5C!te$!s/%!$D&&!$Dg+!$Fo'!$GO'r!t0,!$D''!s$/S8Ef0O4Q!ta%^Q75Q8EO4S8FeQ8Fg01]YS8!&$H'Ef^!%xK&HQ1IO3O2S8HQ1Kf]O!%z82!sP+M!sP+IQ1Kf\O1O3S8J!sS9O!sS+KQ1KfX!sS%L!sS22RO2S8MQ1KfZ!sH%N!sH3VO2S8OQ1KfY!sH%P!sH3YO2S8Q!sH-R!sH3[O2S8SQ1KfW!sH%TQ3BO2S8UO2S8!t0$WO2S8XO2S8YO2fSQ8GQ8JQ8YfR!s1$LQ8XfQ!s1$NQ8WfP!s1$PQ8VfO!s1$RQ8UfN!s1$TQ3Bf!vK$4!s$/!tc,!w0$!$$h%^!$$h/]Q!$$p0!$$X&!$SL&!$$p&!$%$&!$$p1Q8:!$$JJ8ZQ5o!%wK2!xG$Q6RQ8ZQ5|!sD4K!sD,60!sD4M!sD-3!sD4O!sD-2O2O1S8[!sG0QQ!s72S!tZ-k!sv&3BO!%x[/S8\eQ8\eg01^4Q8Zf^Q2ig01_=S8]!$&V$_]S8^O2S8_g01`fS8`!vG$^Q1HQ5oO4Q2iQ8_Q!s=,MQ5|!s=6OQ60!s=6RQ63!s=6TQ62!s=6V!s=9XQ5kO4Q2kQ8_!~75aO3S8beQ8bQ8GQ1Z!#k,$f^Q1cO2S8!&A1$!s>$fQ1[f]!s>&dO2S8e!sA&4jQ1[fY!$6R$8fO2S8g!sA&!#>_$!|1$hQ1[f[Q3!vN$iO2S8j!t%'NQ1[fZQ1!$|$$l!#GF$kO2S8lO2S8m!sN']Q!%b3$rO2S8nO2S8o!sA'mQ1[fW!tl&pO2S8q!sA'cQ1[fV!#vL$8!sa$s!tl/Q2<fU!#?x%[Q1hfVQ4aO2O2fY!#Hy&tO2S8uQ1[Q8t!sn&vO2S8w!~H&xO2S8yO2S8zO2S8{O2S8|O2S8}O2S8~O2Q8GQ3sQ8c!$S=A^O2S90Q3<Q4b!#oT%!#na/000S91!#oJ/a!#oJ392!$;S5aO2S93!#oT194!$S@AcO2S95!$S@+dO2S96!$>U&v!th37!th0f!th58!#r`0x!t^39Q3Mfj!y_%9:!tC&j!$S21l!$=069;!$S2[!$R>+!$fCL9!$fC&6Q!$f,89=!#`@$l!zQ%9>flf[!$Q1l!s+$!#YgB90Q91Q92Q!xV>95Q97Q98Q99Q9:Q!ve^!#K>:U!#L8F6|!#L8&9?O7S9@!wY+9?!$V+Qf1!$%t%!w>$AO2S9B!$%q%!s8$C!wt5!#K[%\flO2!wn}O4Q8GQ8eQ8~!~n$fQ8d!x&q!{fZN!{fN!{Z$P!{Z2f0fkfY!#J%x!{Dt!#n_B!#}P3!#|M'!#|d+p!%5D'4{!%@;$9DO!#|f4!#|d@3!#|@%7O2S9EO4f2!sB&7_f7!#|>-!#|v'!s:&f7Q4D!#|W]!}FA!%[V,2^O2S9F!#Py&!#wlF!t&@9FQ34Q!%'&+!#w_X7m!u8B!#z;$LO2Q34Q!$M-'!%,Xx!#{V$!%^r+9GQ!#y1/!w`z1^!#hl+9H!#\V:<O6S9I!w{b!#W/5~!{R$!#7]-!#|rZO!u1;=O6S9J!t#-9?!%/Y`!s+$!%/Q$_i2a4__x7!s4$!&=k$!#zp/!s+$`i2b4__p!%03$b!#3@G1ZQ4[f7!#^N$7f!#ka$f:!s4$Q!&_i,!#zQ+7!#z@+53!#z6$[Q1gf5!#Y}%7!sZ%!#HV%7tf!$|3$f7!&@a3!s+D!#yrHa!#;Y$!s+$!#yx/!s+$bf0Q9>Q1jfh!&6|$9K!#z+%pO2S9L!uQ/eO2S9M!#`}+iQ1h!%/s'hO2S9!#|]$9OfgO2S9PQ7vO2Q9PfefgfhfjflfkfBfPfSfUfVfXf[OC!xS$!#=/xgQ8}Q8GQ4jQ8f!#=/q5<Q5>f0Q9LfgfU!#D6~!#D6~!#D6a!#vE/!#v'Le!#u{+!#D8S!#ut$[f1!sm$!#D$8!zp,gO2!we%S9Q!s~$!z#yjQ8|!s/$hQ8i!z#r!&6<,iQ9NO2fifW!z-~!z-o!#6[;!$AA2AQ9D!#BKQ5!$@1/4E!#B455!#B4I!#?cE2]O2S9R!%I$f9GQ4S!sd]H!$AJF!#BH;l!}]G9R!#B@b4OQ!$<w/!#uQF!vu'!#>Pg!#><5!#>'?jf2!%FB'!#3F,5O2!$:9$ZQ52f8!#><&7s!s:%4\!#>%$[!%r@%!#=Hc!$8689>Q6yQ9K!#9c$hQ9NflfifGfUfVfWf[O>!v6$!#52xmQ8{Q8GQ3NQ8l!#52y9KfhfV!#<3~!#<3~!#<3HZ!#;oT8k!#;oX3\!#;h$8k!#;h=\!#C8$S!w@}!yW&oQ8z!yW$]Q8n!yWr9<Q!#_~&f!%2-$ffT!y^~!y^D!#eG-!u<-!#_{~!#_{M!$K1/`O1!$#['S9T!#NX-T!#`0ZrO2S9U!#C$'r!z>;[Q1\ff!wu~!z;'qQ8y!z;$mQ8p!#Iyy1[feQ1tO2fefS!#J$~!#J$~!#J$a6~O7S9V!#U3/!yYS70O2S9WQ!#fO99M!v~}!yD&sQ8x!yD$cQ8r!#I>|d!&XT$dfR!yD~!yD~!yDd!$pe/4R!#qYJX!yD0I!#3m'w!#3m6S9Yf0Q96!w,}!yK&wQ3B!s/$uQ8v!yK|Q2<fcQ9PO1O1S9Z!uk$Q9ZfA!yY~!yYlQ9XQ!wU$!#xA$9Z!u2~!w^$!$/t2!$/x'!#~a%g01aFS9[Q5Ef_!$/z/^Q!$0&0!$/j&!%\P2!%\H2!$0&%Q8t!$/zJ9\Q5eO2S9]!#aZ$9!$&i$!#KJ%!$$Z&9[Q9\Q5fO2S9^!sO&^!sO>gO2S9!%=@%9!&mD&!sO7hO2S9`!sO&`Q3^!sO;iO2S9!%S$%9a!#Ek$!sO8jO2S9!&}8%9bQ!'E^,!sO2pO2S9c!sO&c!uC>xO2S9d!sO&d!%mk-!sO168O2S9e!sO&e!sO'!$1v2O2O2S9feQ9feg01bKQ9\Q2iQ8]!%&$$O2S9gQ8`!%&6%5eQ1c!$0N$!s=0f!s=9gQ1eO4S9h!s@4hQ3^!sW6iQ8kO4S9i!s@4jQ1r!sW6p!tG9xQ1wO4S9j!s@368!s@&kQ2kQ9gO1S9l!zU5S9mO2S9neQ9nQ1IQ3BeQ3Beg01cUQ5Ef`!|/0_Q!|71!{w'!%;,2!%:}2!|7&Q2<fV!#gf%\Q1hfWQ4!yh$fZ!%:mOQ9lO2S9oeQ9oQ8Gg01d_S9pQ1|fbQ5Efa!u'0`!u32!ts'!$;H2Z!u39Q2<fW!u'&]Q1hfXQ5!z1$qO2S9rf[O2S9s!%<{N9tQ8`g01ehS9uQ2gQ5vQ2mO4S9vO4S9wQ1ZQ!uD'!sR$Q!sM&u!sM&xO4S9y!sM;66!sM&zO4S9{!st<vQ39O4S9|O4S9}!$4k$9~O2S:0!$4R$!$0r%gf`!$u@$:1O2S:!$it&`!$it$3wO2S:!&A;<!$Sw-!#M8:!$3e$eO2S:4!$3e+f!~1%1\Q7!$3b2:5!$3b/h!$3b3:6!$3b/9!%#D2:7Q3M!$3B%S:8!t@&l!$3b1n!$3b6:9!#AK[!$3b,!#xjE!#wQ'7eO3S::!#Nm&:;!#H,O6Q!x7,1!x7&<O2S:=!#N]9fnQ1cO2fnf]!#=:xS:>!yEI!#?I9:4Q:5Q:6Q:7Q:8Q!wW^!$3`,!#{|H7gO3S:?!we$!%L}&S:@!wWP9!zT%!wT$zO2S:A!|S&B!#S6=n!wW'S:!#v4z!#<F'!$S4$9t!%GR$:D!yK&EO!%GR&:D!~Z,O2S:Feg01foS:G!s\$vO2eQ2gp-0g01h5S:H!#3y%9vO3g01hRS:I!#4?&g01iWS:J!sI-S:KO4Q!ss%:KO2n!'U$&20101eQ9weQ8GQ9yQ:0!%G/%YQ1!%;3'j!$au%!$Wq'!$ol&012Y!#xa%!sK%Y!sK2!#4s_!zT4!#Uz-g!#Uz$!#x|~!#x|8!|^~!|^7V!|^R5:O3!|[0!|XQW!|X,!x70!|W5Q!#xR{!y^%\O2Q7<fY!%QD$!|X5qO2S:L!%Pc%!|U'L!zc4e!{]&5u!|R+Q!|M,xO3Q!|H,Q!|C,xO3S:M!|C,M!|C6y!|C%{Q9~!$lR%9q!|D&!t{+!#=m$!$ou8\!$ou/:NQ1gf0f!#JX$!%%a%:!%@C/!u\'!%@n%!}<0!tO&r!tO>:N!%@Y-:P!t%7P!t%=s!t%87QO2S:Q!sr7Q!sr6!|d/!$gA:!$fu-!|p;!#@o$g!%L]$9SQ!%?a-iO2S:R!#?K0!#@l/j!&6/EjO2S:S!#@s0Q3M!#@P%!sQ%fn!#@m1pQ1!'-u<!$AIV49!%>p-S:TQ!%?P;!&P_$lO2O3S:U!#~@-!sX1:U!t&'=!t<']!t3&!sX1:T!#~{+!sD&!$#%?7!%@4A7`f3!s1&9E!$B`0!%?z^!$AlF!%=QD!%<|[!$AdIN!$Adj7k!$A7^4NQ!$@?c7d!$@%O!$Lm-!tzQVQ!$@0/!$CZ\!%<]'!uOBp!#<#0!&up3!$AL`!s+$!$AD;!s+$!$A<K3jf7O2Q7rQ7sQ1Zf;Q1[f9!$A98!&th'ZQ4]f!&>s%!%<C%Q1i!&Ip&cO2Q7t!sb$[Q!&JB%C!ss,!#8@&!&I{$!#9;'V!#8G6V!#8G0!#5b,!s+O!$'dB!$B-J1[fp!$Ch%jfl!%=-'k!%=-%!vG,i!v9&{Q1gfmQ1hfh!#8[%lO!#^+$:WfkO2S:X!s>&!s3$YO2fifkflfnfpQ:XfofFfSfTfWfYfZf\f]f_OE!y>$!#Abq!s+$!%=E>[!%=E/9rO2Q7zQ9rf[!#F]pQ7{Q7~f0Q:SfffkfE!%:Y~!%:Y6!#JlW82Q84f0fifWO!$YRwO4!%6{$9qf]O2f8!%6x'Xf\O3f9!#FW765O2S:Z!|f7Z!|f/!#FW&66!#FW6z!#FW:zO3S:[!#FW+[!#FW5{!#FW$}!#qA%1ZQ:2Q:3!~k,y!#Sn%\Q!'hl%1j4S:]!t=%1KQ:1O!%ui$Q39O3S:^!#OpJ!z/L!#vAn6NQ9?!#9_D:;Q:@!%gKK6PQ9A!vP%:=Q:B!#MY0f0fnf]!z4yQ8GQ:\Q:^!v@4!#BP%!%/SIeQ3XQ7g!#<%&!uk:Q:\f!'+T$;g01k4!xr%:1Q27Q!#]+~!#]+}::!$M1&VO2S:_O3S:`!#SZ]!#]4%Q:<!sx$!#SV:!#\uxQ6\g01lDS:a!%s|'27!#;?/!u^&bQ6d!#oQ%:aQ6WQ1jg01l^!%t[37H!&5:,!y{a!$`m$:_!y{Db!y{'O4Q1!+7K,a!#_1%cQ!+7?/Q:cQ6X!#=L$fAf1g01m@!s\,b!s\&d!'~H$f1O2S:eO2S:fQ1[Q:e!si$d!si$S:gO2S:h!~&&!sG1!%rF&S:iQ6bQ:fQ:h!sJ4!%xS,VO1S:jO2S:kO2Q6eQ:fO1!%{T?Q:eQ:e!%xo%:eO2Q:gQ:k!%za9gQ!%zaD!s_'!&<-5g!&<-8Q:dQ:d!tR'dO2Q6XQ:jQ6q!%z@$f0O4Q:!$Sq=!$$P,!#np@h!#U#$6y!#U#%!#T0/!#Tu2k!#Tu?:Y!#Tk4o!#Tk-o!#Tk1q!#Tk5!vI'!{J2!%EJ[!{s@:!$ib$!%Dc':!$P,A!%gx$:`!#Pa5!#:`9!swI?!#Lo,!#L_F!z;'!|l'0!|l&m!'mS$[f1!{p$m!|<+!sQ&:<!%Eq'Q:AO!%Xf7f0!}Y&@O2fqf>!#fkxi2c3Hx!#3h$cO2i2d2Hx!uS$d!|D%O8!$-r&:F!s+$!#A0%Q!#A'-EO1g01mgQ1sQ1z!&8$%!#A:%!#C8%!#Bp+5vO4!#C=4|!#C=:|O3S:n!#C=+n!#C=5}e!$0x,g01nG!so+!$&u$!sr$O2S:oQ9vQ2iQ:oQ9x!s/'z!s/'|Q2kQ:o!#[>+S:pO4S:qeQ:qg01oQp,2fxQ1|g020^S:rQ68Q2iQ2gQ39!s/-kQ2g!sl%S:sQ2iQ1;Q8^O1g0221S:tQ5qO1!s>-Q:tQ5y!s9469O!#~H$!s9%!tf'S:uQ8aQ9mQ:pfb!$#I%aQ!$$10!$#q&!$3O2!$3G2!$$1%Q2<fX!#Oh%^Q1hfYQ4hO2O2f\!$&-BS:vQ5J!$#y$Q2CQ2EfcQ2Mg0237Q5lQ2NO1S:wQ2iQ8^Q5P!#<y%!s4+!&6^&!s9'o!sB,2!s=-PQ22!s404!s405!s406!s4+6;!s=,4l!sK,|!sF'0!s/'5!s/'!so-5S!s}/5T!s40U!s40V!tA,4!s=-X!sK0Y!s4'g024AQ81Q5{Q5kQ5~!~}$!u%55\!sf0]!t3,9!s=-_!sK0`!s40a!s40b!s40c!s40dO!xT$!z%$3!s$aS:xQ2ig025JS:yg026QQ!&j{+{Q5qQ5l!#OP'!%bL$2kQ:yO1O3S:zQ1}Q68!tl%!$5b2GQ4tO1S:{!$5j7!s=-!$5Y71GQ4sO1!sK,!$5M7GQ4rO1S:|!$5U7!t2/!$5D&9k!sO31~!sn$uO1S:}!sn5!#E3&!sB720!s=9!sT:2!s=94!s=95!s=96!s=97!s=84l!s=9m!s=9n!s=85Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=%!$=X6!s$c!t:$uQ5v!s/'u!s/&66!sA-kQ9u!#3,$~!s],!#={$9uO2S;0Q!$9P$!s_%5v!u;%!s=/5u!s=&kQ;0!#5D$Q:~!sn&!s%&^Q1CO2S;1Q6oO2S;2Q8^O2S;3Q8`Q!s4$!s/$1Q6oQ8`!sV%!&uP,O4!%Zo,69!tR&!sc@5qQ1\!s^05y!s^HoQ1!sO$7O4Q5q!uN&3!#7l'9S;4Q8EQ2FQ8]g027XS;5Q2x!%YG$2S;6!s{$!s9+Q!sU$O4S;7O2Q1DQ;6g028bQ1|Q!#A%$39Q:sQ:ug029dQ2C!#?u$g02;!#IF$vO2Q:pO5Q!%ZT&8Q;7O3dQ3:Q2FQ1:Q2EO2f4f3!+^m%L!+Os-g02;QS;8Q5Efc!$Av/!#@{2!#@c&!$D;2!$D32!#@{%Q2<fY!#@s%_Q1hfZQ4^O2O2f]!$C{OS;9g02<WQ;4O1S;:!+bJ$ZQ2f!#GC%!+VC$2=\g02>eQ8ag02?nO2Q;:!#=~$mO3S;;!%UK%!+O&$e!+U+0e1rpB112e!v/%A2S;<Q1|fdQ;9Q;4O4!+S91cQ2EfdQ!+^646RQ!t}$B7!t}&=O2O1g02C:S;>Q;9fdg02DB!sD&?!+S@'!#Ky$i2f1!#qf$fO2!+Ta/!wg%d!wg0c!wo2!wW'!$Fw2]!wo9Q2<fZ!wg&`Q1hf[Q7X!wg$^!wgR@Q!w]0!w22f!+S63e!uH$!w$$eQ;@!w$7dQ2Efe!w$:@Q!vv%Q;>Q;@feQ!vg4!vb%!+XC=eQ2Dff!t-32pQ2Pff!%ga$fd!+XD3]!#jN-!+XD>aQ1hf!%Te$O2S;AO!+X:8`!+X:&;B!sF0ZQ!s72!+X:&^!tO-!+X:8cQ!+X:';Af_O2S;C!t|$!+X:8[Q;CO!'Pm$!+X:6g!+X:Jf0!zg0f!zg0e!s-&d!z_2!#3h2!#3`2]!zg,\!zg&bQ1hf]Q9!xV$f`!zgRD!zg@h!zg?gQ;D!zg7fQ2Efg!zg:D!zg/Dfg!zg5!vQ,g!vQ0f!vY2!vA'!~R3`!vY9Q2<f]!vQ&cQ1hf^Q6H!vQ$a!vQREQ;:f1!vQ51E!+r=$Q1Efi!vW?hQ;E!vW7gQ2Efh!vW11!vW'E!vW/Efh!vW3!~8>iQ2Dfj!~89j!|3&h!~84a!~8KeQ1hf`Q6s!~8%F!~8:d!~8+G!~83G!~88b!~8Dg!~8-FfcO2S;H!~8>_Q;HO1O1S;I!~;:k!~;N!zb%i!zb0h!s-&g!zZ2!~M3!#Y+9Q;I!zDJQ;:f3!zA86!zA'l!zA?kQ5Efj!u20i!u:2!tz'!}-3c!u:9Q2<f`Q8?!|YPJ!{m7jQ2Efk!zm14!{m'J!{m/Jfk!{m4!v057!v0'm!v0?lQ5Efk!v00j!v82!ux'g!v82d!v89Q2<fa!#3x%gQ1hfbQ7xO2O2fe!#3xQK!vE7kQ2Efl!vE15!vE'K!vE/Kfl!vE1!#32=mQ2Dfn!#328n!},&l!#323e!#32G9O!~y:h!~y+L!~y3L!~y8f!~yDk!~y&9P!~o;9Z!~c:of1O2S;M!~fJ!z+2!&8~$!sd2!y~-oQ5Efn!y~0m!s-&l!s-&h!z>:!z63e!y~,d!y~&jQ1hfeQ:R!y~$h!y~RN!y~7nQ2Efo!y$18!y~'N!y~/Nfo!y~2!ul+pQ5Efo!ul0n!ut2!u\'k!ut2h!ut9Q2<fe!ul&kQ1hffQ:S!ul$i!ulRO!ul7oQ2Efp!ul19!ul'O!ul/Ofp!ul/!|j>qQ2Dfr!|j9r!zv&p!|j4i!|jH:W!|j:l!|j+P!|j3P!|j8j!|jDo!|j&:XO!#<[<gQ:X!#<[$Q!|v:s!#<[N!y\$rQ5Efq!y\0p!s-&o!yT2!|b3!|Z3!yl&Q;Q!#<`K!y;5rQ2Efs!x?1<Q!&,='r!tx0q!u$2!th'!{n3k!u$9Q2<fh!{V&nQ1hfi!$@Z%m!vK%fl!{]RR!{'/Rfs!{'1!u^0sQ2Eft!sB$S;S!s=+=Q2OQ2Pft!y-&r!zz4k!zz8S;T!$%L'!t7%!s{0!v^+s!v^0r!vf2!vN'o!vf2l!vf9Q2<fi!v^&oQ1hf!+pl&n!v^&m!v^RUQ:w!v^+UftQ:z!v^;tQ2Efu!y>1>!v[&u!v[&s!v[4l!v[8!|=%ef0O1Q;TQ2GQ2HQ6T!|e$E!s+$!tI0vf0fw!tH1@!tH&w!tH&u!tH4n!tH:0127f1Q2Df0O6!t72uQ2Dfv!t81?!t8&v!t8&t!t84m!#5382qQ2r!uL'O!uL5xQ2Dfy!zO&V!s=+Bf0Q2Pfy!t=&w!t=4p!t=1S;W!uR4p!uR6wQ2Dfx!uR1A!#7_%x!t;&v!t;4o!uR8g02EF!#8p:yQ2Dfz!t71!#8p&z!t7&x!t74q!#NhJuQ1hfp!{^&tO2O2S;XO2S;YO1S;Z!#967t!#96'[!#962[!#967r!t\,S;\!#999w!#Nx,YfsO2S;]!t^%^!#9F9oQ;]!#Z5$S;_!#9F7{!#9FHfBQ8G!#3~&!yR-Q2pQ!x~+!tO,1EfBQ2RO2!v-,hfo!vb&s!t#%S;`O1O3S;a!s^3V!s^+s!vf+bO3S;c!sP3YO2Q!sA%d!sA3[!sk&s!xX0!t?$e!sR3`!t?+v!w%-`frO2S;f!t}$!s_$g!s_3d!s_%2<fnQ;f!w-%hO1S;iO3S;j!w601EfD!#Mk&z!w<5S;kO2S;lO2S;mO2S;nO2S;oO2S;pO2f0Q8GQ;aQ;pg02E`S;q!tT+1SQ2feS;!t|$sQ!#8X'x!#8X/w!s-&v!#8h1t!s-&s!#8x1!#>b1Q;h!#83Ktg02F>S;uQ:xQ;r!v^%!w#%!$Oy%ofsO3ftO2S;vO1S;wf>Q;rO!'8%$:Q;wO2O6!vV&;sQ;wO3!#5/%!sl/pftO3S;xfuO2S;yO1!sG$DQ1:!#^y$!x>&fq!z7&u!z7'zO1S;{!#4o&!$la%;XQ1C!wr'!sc$0fvO2S;|O1Q!sT+!$m7&;Y!sT/!#9O$!sJ,!u=&ZO2Q1gQ;X!tp%}fPO6Q;xfQO6Q1EfC!|1$f0O6i2g1!$sg$g!xV$cQ;oQ!xQ/U!xQ%~O2S<!#aM'tQ!w%&~!w%&;bf>Q;~!vf,bO2S<1!vi+<0!|<$!vi&;[!vN5u!}#&!v:'S<2!sr'[O2S<3!u-&V!u-%!u%-dQ;n!u%0W!u%$<4O2S<5!u%3<4!u%/<4O1Q!tv/5!tv2<2Q!tI+Y!tI4eQ;m!tI0Y!tI%6O2S<7!tI46!zO+g02GCS<8Q81!#8a$!$\,'O2O1S<9f>Q<6!vm+<9!zU-<7Q<9!zU/!sm+r!$u>,<:O2S<;!zY5sfs!#8A,<<!w9,g02HLS<!$Sa$!zI%KQ<;Q;\!'A/&:!$C5&KO2S<!'9#&<:!zP'Cf0Q<<O!'H]B!$E[$xO2S<!,@6+fyO2!$sf/zO!%402<@!$Eo/{!%5T3<A!$si5{!sn0!sM$B!$uGA}O2S<!'qn,~!ti1p+01@!tl5!'qx/p+01A!to5E!to5!sP$!tr5FQ3Mp+01E!%7R$<!%:5%!s9$!$Gy0p+01G!%7X6<!&j]$!$Tv<!%$zH!$TT$!z`,3S<IQ4fQ!'Z'$!%%C%!$PiA!uv$=!y>+Q1gf0!$db,1sf0!#;s,!&_I%f0!v:%!'N=x<;g02HiQ<:!zg<<?Q<@Q<AQ!yH><CQ<DQ<EQ<FQ<GQ!w:D!$^sTT!$qTb!x-'4rO1S<JO2Q3XQ<I!$qdG<I!%ka+:|!,0qT6PQ!%dJ$ZQ1jQ<JQ1gf1!#4V-K!|j%<K!t,%!$`N1!|U%nO!$g_x2O6O8!#8+%[!#8+3gQ;l!#8+/FQ1AQ2_!,rB+2_!,rB$<L!#8F$MO2S<N!#8F3M!#?o-!#Cp$!$m]6rO!$m]-;v!%+s'O1S<Of>Q<M!#8`+O!#8`-NQ<O!#@70!#I%$!t47s!t4/S<PQ;y!t7-!#=/4x!#Eo,zftO2S<Q!tc'R!#@XCx!tU;t!tU1SQ;|!tU/!t%+!#A,8!t%/<S!%0>,!sa8]!sa57Q!sR3!#;>1!va';]!&w0&;^Q<>!%0$G!#9;$zO2S<T!#9;+{!#:~1|!#7V4U!#:~/}!#954V!#:~5}!#924W!#:~@!#:^%S<X!tl+!#9{%!#;+2B!tr5Y!#;+2C!tu5Z!#;+8C!tx5[!#;+%!#:^$S<\!t],G!#;+4I!#;+7!'vA'!$\,<!$kI@oQ4fQ8@!#:aG!s+$!&sR08AQ8BO!&ru21{Q1gp+01FQ1h!v}$!v#,EO2S<^!u@$+01D!s,%HO!&sK~!&sK$8!|?$PQ;Y!$zB$;Yfs!{9H<TQ<UQ<VQ!yr><XQ<YQ<ZQ<[Q<\Q<]!$zN'<^!uw$!v+$f_!$zTx!u^/!uI~!$zl%!w~$fq!wy~!wy'4O6Q!#O#6`!#:N3jQ;k!#:N5c!#:N,c!#:N%_!#:N$`O2S<a!#:N3`!#6H%;if>Q<`!#O<+i!#9k-aQ;i!#MA+_!#9012<fpQ<!,xJ%!#8u'!sn&_!#W3$CQ2d!u</f:!%i52i2h3Hms!sE$!,cu$4!s2/i2i4__rc!s4$i!t2$hi2j4Hinv!s4$j!$k0$n211100001012!s/$!#4Z%4i2k3Hfr!s3$k!sSEl2H!$@,$l!sRC!s+$6!sL'0!sL-!,}5$i2m1e!u-$mi2n4Hsok!s4$ni2o3Hfb!s3$oi2p3Hv!s3%pi2q5Hpin!v,%qi2r4Hsc!$d}$ri2s3Hs!v$%si2t3Rb'!s3$ti2u3Bi!s3%ui2v3Hh!s3%vi2w2E!vi%wi2x3Sll!s3$xi2y2P!t#%yi2z3P4!s3%zQ2O!wu+4Q2E!s3/!#vG;T!#RO$J6O1fU!#d\2!sA$KHO1Q2PfU!#<h%S!#dc3L!#dcA!,wE$S!#_5'PQ1hfK!#;h%O!s[$2S<b!#c40!s[%U!s[+O!#a'&<c!sM5WO2Q!s>7Y!#`}'M!#w1:!sO$<L!t6+R!#B1+<bfNO2S<d!}%%!s\5_!#`w'JQ<dO!$@8,!$Is+Q!,x=$1W!s/&<L!s8'!~`%j!~`-j!,ux%!sF%S!s/'!,yn&1U!sj'_Q!,x}4Q2mO!-:b&!#fD$V!#xdJei2{3Hc!,xd${i2|2WN!s2$|i2}3Cb!+6&$}i2~3Cn!$m'$~i303TABpB0130i313DtF!s3$1i323Hi!sM$32i333Dn!s@%3i343H!st%34i353H!st%35i363Hh!~v$36i373Hl!t\$37i382H!s2%8i392Hh!s2$9i3:3HAn!s3$:i3;2HA!s2$;i3<4HFRa!s4$<i3=3HF!~v$3=i3>3H2!~c$3>i3?2H8!s2$?i3@3H21!s3$@i3A3H1!s@%Ai3B3H1!s@%Bi3C3H1!sf%Ci3D2H!va$3Di3E3ta!tt%Ei3F4byte!s4$Fi3G2!u\&Gi3H4hav!s@%Hi3I2!u\&Ii3J4bits!s4$Ji3K4hold!s4$KpB0123i3L1!uX%Li3M2!uI&M!sC$fi3N1!s1$3No").
Qed.

(** the have test with have != 0: one byte, the entry again; bits + 8 < here.bits: the have test again *)
Lemma dd_pull1_miss : forall (M : word -> option byte) (R : bvmap 5 word) (FR A n hold bits lb have nx byte : Z)
                            (tab : Z -> Z),
  getr R 2 = zw FR -> getr R 10 = zw A -> getr R 11 = zw lb -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 8 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < A -> A + 4 * n < 2 ^ 63 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 40 -> 1 <= lb <= 15 -> 0 < have < 2 ^ 31 ->
  1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 -> (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  BITSv (hold + byte * 2 ^ bits) lb < n -> (A + 4 * n <= FR + 128 \/ FR + 136 <= A) ->
  cells DPImg.psegs M A 4 4 n tab ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  bits + 8 < code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)) ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_H) M s6p_rom)
                (mkst R' (zw dd_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 8 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1) /\ getr R' 12 = zw (A + 4 * BITSv (hold + byte * 2 ^ bits) lb)
    /\ getr R' 25 = zw (code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb)))
    /\ (forall q, reg_in q [8; 12; 13; 18; 21; 22; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR A n hold bits lb have nx byte tab H2 H10 H11 H18 H21 H8 H20 HFR HFRa HA HAn Hh Hb Hlb Hhv Hnx Hby DnF
    Hix DtF TAB Cnx Cby WN Hcb.
  unfold dd_H. symex_pc_lit.
  assert (P40 : 2 ^ bits <= 2 ^ 40) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Sll : zalu ALU_SLL byte bits = byte * 2 ^ bits) by (apply zalu_sll_small; nia).
  assert (Eh : byte * 2 ^ bits + hold = hold + byte * 2 ^ bits) by lia.
  assert (Hh' : 0 <= hold + byte * 2 ^ bits < 2 ^ 64) by nia.
  pose proof (BITSv_bound (hold + byte * 2 ^ bits) lb ltac:(lia)) as Bi'.
  pose proof (code_bits_range (tab (BITSv (hold + byte * 2 ^ bits) lb))) as Rb'.
  symex DPImg.psegs ddH_C 40%nat [true; false]
    [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (11, EVar 34%nat); (18, EVar 35%nat); (22, EVar 36%nat);
     (8, EVar 36%nat); (21, EVar 37%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 16); (35%nat, 2^40); (36%nat, 41); (37%nat, 2^31);
     (38%nat, 2^63); (39%nat, 256); (40%nat, 256)]
    NoRegions [FR; A; lb; hold; bits; have; nx; byte; code_bits (tab (BITSv (hold + byte * 2 ^ bits) lb))]
    NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: rewrite ?Sll, ?Eh.
  all: try (ls_side TAB).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DPM" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  split; [regv HR (22%bv : reg)|]. split; [regv HR (8%bv : reg)|]. split; [regv HR (21%bv : reg)|].
  split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; rewrite ?ls_idx0_probe by lia; f_equal;
          repeat side_step; lia|].
  split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; rewrite ?Sll, ?Eh; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the have test with have = 0: up to in()'s entry (a0 = s9, a1 = &next, ra = dd_R) *)
Lemma dd_call1 : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP : Z),
  getr R 2 = zw FR -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw dd_R
    /\ (forall q, reg_in q [1; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP H2 H20 H22 HFR HFRa HCP C120.
  unfold dd_H, dd_R. symex_pc_lit.
  symex DPImg.psegs ddI_C 10%nat [false] [RVal (EVar 33%nat)]
    [(2, EVar 32%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0xbf8))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-DCL" G end.
  exists R'. split; [exact Hms|].
  split; [regv HR (10%bv : reg)|]. split; [regv HR (11%bv : reg)|].
  split; [symex_reg HR (1%bv : reg) as Q; rewrite Q; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: to in_fail (+0xf08), no register written *)
Lemma dd_ret1_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw dd_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros M R H10. unfold dd_R. symex_pc_lit.
  symex DPImg.psegs ddF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0xc08))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  exists R'. split; [exact Hms|]. intros q. apply Hfr. destruct q; reflexivity.
Qed.

Lemma dd_R_ret : ret_ok (zw dd_R).
Proof. unfold dd_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity. Qed.
End FXG.
