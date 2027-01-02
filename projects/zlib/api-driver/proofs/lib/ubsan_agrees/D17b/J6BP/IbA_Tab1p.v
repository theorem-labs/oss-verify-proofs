(* ZIB_P, IbA_Tab1p (mmap-port): the P twin of              (       ), re-cut on the plain image's code: inflateBack's
   TABLE arm, the header (            the arm +0x18c; NEEDBITS(14)'s loop head +0x1cc, a0 = bits, s0 its copy, s9 = in()'s
   descriptor from FR + 120; the byte at +0x1a0; in() at +0x1dc, its return +0x1e0; on to the counts at +0x258). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6BP Require Import IbCtx6p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_IbA_Tab1p () := KReplay.lz_vm "#$5/I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!tAG1I!uQ=Z00!t_25Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8PropExec4getrK!w>D1!w>>Z!vq/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2lt!uO@1!s`<3pow!sC<6modulo!tE>e!t#=sub!xZ9or!u@>3add!veZ6MemRel4cellC:!siU4D17b2DP5DPImg5psegsK!|M;3nat!yF4!sE2!yIB;bv_unsignedC!xc8notK!}vC2!|}>N00!tQA5bv_eqK!}I;1!te86eq_ind!~#:x00I!~#V6CatSim6msteps!~kcmkst!xq\3D6P6Segs6p7s6p_rom!t\W7CatExec6wbytes!#6e:?!s<26BvBase=Z_to_le_!sc%!|=<mul!#81;4bool00!|]Z9!#4D$Tac6reg_in!zI<4lis!{s?!sF%1K!tvA2!u[<=pow_le_mono_rI4!sM&9micromega:ZM!s1';!sb%!u]$!#9c3!ta30K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!||5!u@-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sound!y|B1!sxA=!sx0C!xo<4find!yT@2!y6F8!sJF5!sJF3!wyE2!wyI3!};<>pow_pos_nonnegK!ve@!}<0!tIE5Psatz06!sOK2!tLN1!wl@!vXF7!yh,5Lists7ListDef6Forall02I!#@>Y!#6_$8sidecond!#7P[!so+c_denot!#8?c3mkEC!#@i;app!#9IdNoVals!snd2F!#:}d3F0'K!x1j1K!#Md?5Instr;branch_!sX$2K!#JSc4e!~@%!soj1!v'k5!sok3!soa6region!wcV6!#6{E7!#6XH1!#GV75False!~X\!#PH-e!#MNa<cell_read_at!#Io78!#Io$_r!#P?<of_nat!sF<9mod_small!#<I5;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!uv9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#DM;3na!#DL8!#;+14!#N/_3rdn!#Q`C1!#LqRbytes_le_to_Z!yj<7add_0_r!#==B1!#<L`9scs!#<Mi=!t`%_o!{E$!#T+73and!#399!#\}$!#;=d7pins_ok!#Jx<prod00I!#9Mi0K!t7A1!#5Zevv!v5d8vb_go!#@&f8f!spk7rg!sp$I!#;Mg!~lF3!|:a7flat_ok!#Dr<snd!t1a6sok!t0@fst!#3vJ>Riscv!sE+8store_ok!w~d>symex_!sv'!~,3Peano2le!#d=44Znat5Nat2Z6inj_le!#8TA7!#;v%!#=0<to_na!#4jd8!zI&!{;e;!v;&oundC;!ssU4D17b4J6BP9IbA_Tab1p3FXG5itE_C!tmd4RVal!#EN`9sym_state!#Gz[!#6D33!sok@!#G3F5aluop!tCm<!#nd?3!#56asentry00K!smh1I!xkk!#U-a3run!||e!uK$!t_%!#63;6length!#8Karegs!#6<\!wL+_reg!#<%echang!#M2[!so-sr_pins!uMa5sr_i!#;Abinv!v~d4s_pc!sia9mem!#G8_!v2+_log!#t39x!#t398eq_tra!wVc6sr_ge!u7[!#56-zaluC3!#vk$7tactics<f_equal_help!#BTD5!tUW3J6S7InflMem>zalu_sll!#Sj%!#>K::pow!#fF%!#?>59SatDivModCZ_mod!sP&!#fw<!#ez75!sOK7!sOK!#f&>3Pol!#g=7!sG0!shD1!#[6E!#Kne6szwrap!zy^Aux>!sk%32!x[&!#Ayntab_H!sxtE".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* the code points: NEEDBITS(14)'s head, in()'s return, the counts *)
Definition tab_H : Z := (addr! (AddrP.f_inflateBack + 0x1bc)).
Definition tab_R : Z := (addr! (AddrP.f_inflateBack + 0x1d0)).
Definition tab_E : Z := (addr! (AddrP.f_inflateBack + 0x248)).
Definition itH_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x1bc))] [].
Definition itE_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x248))] [].
Definition itD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition itI_C : cfg := CFG [] [] [ELit AddrP.f_ib_in] [AddrP.f_ib_in] [].
Definition itF_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0xe94))] [].

(** bits >= 14 at the arm: s9 = in()'s descriptor, straight to the counts *)
Lemma tab_skip : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 22 = zw bits -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 14 <= bits < 64 ->
  0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  (* zlib 1.4 (                 , STATEMENT EDIT, the 1.4 code +0x17c .. +0x248): the arm sets s9 = 19 (`li s9,19`);
     in()'s descriptor is no longer kept in s9, each in() call reloads it from 120(sp) (+0x1c8) *)
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw tab_E) M s6p_rom)
    /\ getr R' 25 = zw 19 /\ (forall q, reg_in q [10; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H21 HFR HFRa Hb HCP C120.
  unfold pcb_arm, tab_E. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex DPImg.psegs itE_C 5%nat [true] (@nil (option expr)) [(2, EVar 32%nat); (22, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 64)]
    NoRegions [FR; CP; bits] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x17c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-SKIP" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** bits <= 13: to the loop head (a0 = bits, s9 = in()'s descriptor) *)
Lemma tab_head : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 22 = zw bits -> 0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits <= 13 ->
  0 < CP < 2 ^ 63 -> cell DPImg.psegs M (FR + 120) 8 CP ->
  exists R', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw tab_H) M s6p_rom)
    /\ getr R' 10 = zw bits /\ getr R' 25 = zw 19 /\ (forall q, reg_in q [10; 25]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H21 HFR HFRa Hb HCP C120.
  unfold pcb_arm, tab_H. cbn [Z.eqb Pos.eqb TABLE STORED TYPE]. symex_pc_lit.
  symex DPImg.psegs itH_C 6%nat [false] (@nil (option expr)) [(2, EVar 32%nat); (22, EVar 34%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 14)]
    NoRegions [FR; CP; bits] NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x17c))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-HEAD" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (25%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop: one byte from next (have = s4 > 0), back to the head (bits <= 5) *)
Lemma tab_step_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_H) M s6p_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits have nx byte H2 H18 H21 H10 H20 HFR HFRa Hh Hb Hhv Hnx Hby HnF Cnx Cby WN.
  unfold tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex DPImg.psegs itH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (10, EVar 35%nat); (21, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; have; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1bc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-STEPH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's last byte (6 <= bits <= 13): to the counts *)
Lemma tab_step_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits have nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 10 = zw bits -> getr R 21 = zw have ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < have < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_H) M s6p_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (have - 1)
    /\ (forall q, reg_in q [8; 10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  ltac2:(KReplay.run1z (kr_t_IbA_Tab1p ()) [] "#'&zp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1S1>pB1000g002]Q!t@$3IS1?!t7$!t/&@O1S1AQ1:O2S1Bg003nS1CQ!s%1g004LS1DQ!t@$4fS1Ef6g005hS1FQ1Ag006KS1G!t#/Hg006iS1Ig007ES1JQ1AQ1HO2dO3O2g007hS1Kf5O1O3Q!t%$Q1Ef7Q!sw$Q!sr&?Q14!su%LO1S1MQ1IQ!sp&M!sp$S1NO2Q!sn58!sn4!u_$O!ss%P!sn-P!sn&Q!sn89!sn1!sk$RO1S1S!si-S!si&T!si%6!si1:!si-?Q1R!tQ%U!sf-U!sf&V!sf-g008mS1Wg009HS1Xg009dS1Yf:O2Q1Xf:g00:BS1ZQ1H!t%'!s%/!wL&[!s,%\O1S1]O1S1^O2S1_O2O2!tp$Cg00:_S1`f;!sl$!y|$aO2Q1YO3Q!tM$;?S1bQ1Yf;O2S1cQ1Xf;Q!tF$f:O2!sp%WQ1b!w2-!tK&dO1S1ef;O2Q1b!t/&?Q!s=%fO1S1g!sd+X!t/&!t+-!sU$!u/$hO2S1i!t823O1!sW+g00;[S1jQ1_!sB'O2S1k!sY+!u+'G!|u'!|R$lO1S1mO1S1nO2!zR$<8S1oQ1bg00<RS1pf=!sv,Q1pf!x4%!s^$q!t'%b!s=,!}z+?!}?$!s$'S1rO2f=!t0'oS1sg00>2S1tfDQ1pfBQ1q!sB$?:S1uQ!s%7g00?YS1v!sv%wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}f>O5Q1sQ1tfEf?!sg$vO1!s<%:!v`'pfE!tE'@8S1~Q19f0O2S20!vr$Q20!sJ&r!xR%g00@bS21!yL$>fHf1O1g00A;S22Q1=O1O3O1!#3u$i201xpB1120g00A]S23Q10f0O1Q10f1O1!tR$DQ10f2O1f1f0!|=&CQ1~f3f!vv$~f3f1O2O3S24!s}%!sI,2f!wU$~f2f0O2!sc&0f3O1!sA$3!sV%S25Q24!sB&4O1!t$$3!#5h'B;f2!tJ%f0n20010!s#$12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S26Q!uR425!uq$1!s+$2!s+$3S27f0Q1!#3S$9!yC-?!s+'!s//?!s8-L!y^,!s$5S28Q1IO3S29Q1KQ28O1S2:g00B_S2;Q1CQ28!~F'Q!xQ$Q29!vX$!s1$:O2O3dO4i241HpB2124S2<!#4g&!tx$!t/$Q1J!s2%O2dO3Q2:O3S2=g00C9S2>Q1:Q29!#8h$CUS2?Q1B!s%$Wg00CoS2@Q1tg00E3S2Ap,2fxfIf1fJg00F5S2BO5Q!s>'0Q1K!|X12!vG1!s82!v;BCO1S2Dg00GAS2EfJ!t+$pfH!{^$!z|$HDS2FQ1}Q1pfD!~H,!yj$2BO5O3!zi':Q1Ef0!#7p&M!w=&GO2S2H!s~&Gg00IAS2IfC!#5u%FO2S2J!sv$1!sq;P!sq&KO2S2L!sq&F!tZ$5O1S2M!sc?U!sc&NO2S2O!sc$jfE!u?-!s`$0Q1AO1S2PQ1Dg00I^S2Qg00J>S2Rf0g00KFS2SQ2P!s}&2!uU%Q!s:/1S!t9&T!s=1GQ1OO1S2U!sY/2G!s/'N!s/'Kg00KfS2VQ2PO1S2WO3!s$-2g00LFS2XO3S2Y!u_,!~G$S2ZQ1EfK!~m%!#3i&51q!|j$5!#4M$O2i262R'!}O$6O2i271b!s3$7Q26Q!}612C!uC&[Q2DQ!|8&C!|83[!|8,D!|8&!|3'\!|31C!|3-C!|3&DO3S2]Q!|-&[!s+$!|%,Q!{|$!{_+JQ29fKQ!{s1f1Q2EfK!y%&I!zt&Q!zo+E!zoB!zW+HQ2IfD!zR&G!vN&!yj0!z7+GQ!z/5!yo+F!yo22PQ!ws+!wj%L!wj/!we1!w_'!wZ%g00LfQ1HfEQ1gQ2Vg00MMS2^!}L$N9S2_Q!s3'YS2`Q1C!s3$O7S2a!s3+US2bg00P9S2c!s;'PdS2dg00QCS2eQ2eg00QcS2fg00RCS2g!#A$$RnS2h!xY$YO2S2ig00SQS2jQ!s<&HO2S2kO4g00T8S2lO7S2mg00TXQ!t9&Q2fO2S2ng00U:f0f2Q2;Q!|e$UlS2oO2S2pQ1D!s9%VLf0f2O2Q2oO3dg00W8!tK%f1O3O4S2qi284__ff!yw$8i298__varmap!s8$9i2:5__wit!s5$:!#Af$!tv&rf0i2;7__arith!sG$;S2sp-0!{>$V!vh$Q!vp,WWS2tQ1C!|j%uQ!vp,X5S2v!uX,dQ!va$Q!v\$XYS2w!sB:Y=S2x!sB7f3O6S2yQ2b!sD7Q!wU'YaS2z!v0$3O2S2{g00ZDS2|!wU'gO2O4Q!wM%}O7S2~Q22Q2eO1Q2}O8Q2nQ2q!vY%!vM%!vD%i2<4__x!#=N$<i2=4__p!s4%=!v<&1Wf1Q1bf0!t3$S30O2S3!s8$1!s8$!{0-<!s+$=f0Q1bQ1efFO2fFf:O3!w8%O5!s>$!|r$EO2!#FA&!s|$!#Au$ZkS33Q1HfFQ!wd;Q!wU,Q!wP9Q!wK9!w$@!ve'eO2S34Q2|Q2{!vn'35Q2yO7S36!vq,!sq@i!sf27!wF=!w>%!w6%S38!w9+!v_&!w2$9!zD$3:!s:$Y!s3%;!w<5S3<!w?$fG!vq$fGf;!w?+4!{t&2JO2!t2'CQ2SQ2^g00[SS3=g00\?S3>!z,%\hS3?!sM$wO2S3@Q!s?$Q!s:&!#GT$O2!s6'vO2S3AO3O3g00]QS3BO2!w~'O3!|f-^=S3!tI$!s+%!|r%2O2S3Df2Q!#4s%O4f1!s2,!x[D!wQ@!|A%4O2S3EQ2|g00^[S3F!sB$kQ11Q1fO1O3S3G!wt&!xQ,!yrQ!~:94O6!toB{Q2jQ3E!tL&!tN/!s]F!u''O8!yxCi2>4__x!#9Q$>!~>1C!~&%3!#Oo$f3Q1Xf1f!#Ql%Xf2!s@$!z-+!z41>!~P0YfIO2S3H!~B&HO2fIf2f=O5!zF%Q1XfHQ!~J&_>S3Ig00__S3Jg00`hS3KQ1tfLg00aoS3LfKg00c4S3M!zl&1CfJ!s-%!{3$!s7$I!s-&H!s-&G!s-&F!s-&EQ2V!ya%!#B+-3g00cQS3N!s0$dYS3Og00e]S3PO4S3QO3S3Rg00fbS3SQ2og00gkg00h]S3TQ!#Q89!s%a}O1S3UO1S3VO1S3WO1S3XO1S3YO1S3ZO1S3[O1S3\O1S3]O1S3^O1S3_O1S3`O1S3aO1S3bO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3iO1S3jO1S3kO1S3lO1O1S3mO1S3nO1S3oO1S3pg00ifS3qQ1YO1O4S3rQ2SQ!wp$joS3sQ3TQ3lO1S3tQ1qQ1}Q!v7%!se%uO1S3vO4S3w!s]+l8g00mAS3xQ3vQ1Y!#Aa'3S3yQ3xQ!sp&rO3S3zO2S3{!sb%Q3s!sX'!#4$$!t9'!t4$|O1S3}O4S3~!sU'!wx&nH!ts$nO1S40Q3qQ1eO1S41O4S42Q2VQ3J!tL$43O3S44O3S45O3S46!#9p~!#9p4iQ2j!#8},47!#9e$48!~j'g00o:!t#V{g00o^S49Q2i!#30&6!#:&H!#:#,XQ1Yf0O2S4:f1O2S4;!#Iz$f1Q1YO3g010E!~|:!~v$XfHQ1iO2fHf<!#:/&Q!#Xs%Cg010bS4<Q3QQ3pO2Q!s1&!z5&2O3O1eQ!~v&!s@$rO4eQ3I!xV$RQ3wQ45g011gS4=!sK%1pfJQ1qO2Q1}fFfFf7g0132S4>!~u%1C!u6&Gf0O3i2?1z!uj$?!xaC!#77A49!x3,!w%AS4?!tT,0f0O3!vR%S4@f0fGO1!#6+&`fF!#A[%2IQ2Mg013PS4A!#32$4BO2S4CO2S4DO2g0140S4EfFQ4Dg014SS4F!#?/&YfFO2S4GQ1X!sF$O2S4H!#a,$!s;'!t5-Q2MO2S4IO2S4JO2S4K!t,$5>S4LQ4GQ4H!s+$Kg015gS4M!s4$GQ2;p-0Q4GO2!y'$6MS4N!#9V&X!u`$!ut$0!s4%!xj%72S4O!#9f$0O2O1i2@1y!sM$@!sS%S4PfFfF!#Q7$fFO2Q4DQ4Jg017PS4Q!t-'!s%/Z!t:0!s19Z!sS&!s}$g0186S4R!td+8YS4SQ1Z!td&4O2i2A1m!sc$A!s+$3S4TQ1H!vQ$;!s^$HO2S4UQ4CQ4IQ!tg82I!tgE!sJ$!tg+Q!tb'Q4SQ2I!t],!tX1V!wz%!#TS&!x'$WQ4B!yH%9=S4Xg019bS4Y!t\,4AQ4A!tT:4Y!tN'Af0O1!t>&0S4ZQ1}Q2MQ4WO<S4[OBOBO<O6Q1!#Ht~!#Ht5!#i5'4\!#H904]!#AnEg01:AS4^Q1CQ!#D9/]!#8\$_Q4\O3!sy+`!#Bs-!u&937!#C5G!t:+9O3S4a!#Cz'!#79B!uj$!#lC/0O2S4bQ1Xf0Q1kO2S4c!~,%3;!|\$!#m4,8O1S4dO2S4eO2!#Nl0f0fGf;O2!#JC&O3!#8m$?Q2_Q1=O1S4fQ4f!#X5&;Q4fO1S4gg01:dS4hQ1tfM!#Xd$Q4<Q3LfLQ!#C2-K!#C22J!#C:D!#C26Q3NO3Q3OQ3PO4S4iQ3tO2!#[2&1}O4g01;eQ4f!v6%j!#jI&g01<GS4kf0O1Q4<Q4iQ3vO2S4lO3O2i2B2bs!w$$BO2!#9[0w!#9[0{Q44Q!#96-o!#m6%G!#oa0KQ!#oY/KQ1rO!#kF$!|Q%?f8!#cA%YO2S4mg01=DS4nfFO1O6!s}+!#;K&!tz$o!t10!sA'tO2S4p!t=0Q4p!t>$!s1$o!t1$O2!uO3{!uO1~Q43!uO/2?Q!xa/4gQ!xT%NQ1K!#nT$!#Oa%4Q!w,,Q!w$%fGO3!u^&B!uf'Q!#='%fF!s`'fEfEf6!tB&E!vk$D!tM$!#;M$!s[%?Q4@f0fF!#;P-E!#:A/4A!tY+1S4qO2S4rO2S4sO2Q4EfEQ4sQ!#;F-EO2S4tQ1X!sA$O2S4u!#;F%!s;&!t'/!#3f,!wI$wO2S4xO2Q4LQ4tQ4u!s+$xQ4M!s/$t!#;A&tO2O3Q!#;<<4PfEfE!#:j%EO2!ts$wQ!#:e^!#9}'4UQ4rQ4v!#9r_!#9A'4WQ4q!u~'Q4XQ!#91KZ!#Hr'!sd'!#;g%!vr,yO<!#90w!#7+H!#99%n!#^n+4z!#80t<!#97'!#8,O!#H7%{!#8$%nO2S4|!#8$62M!#gY&!#7u/Ff:!#7u34mQ!#3h'!~>;!#7l'l!#3>$!~G@!#6I&}O2!~P/!#3o0~!#3o/!#N,+!#Mq[!#_d,35!#L3O!#^x%ef1!#c3;fI!#^r$If=!#Ki'1b!#6k%41!#K^'40!#6Q342O4eg01=e!ub%O2O6!s$'g01>FS4}!sS+!#QV%rQ46O3O4S4~eQ4~g01?N!s?$!s}$MQ4i!#s-$3J!vX$!s[%!#R<'!#Rt'w!sv,!#R''!s$'S50f0O4Q!tK%MQ4iQ50O4S51eQ51g01@]S5!#r+$:Q1EfM!#t\&HQ1IO3O2S53Q1KfL!#vX3MQ2GO2S54Q1KfKO1O3S55!sH3KO2S56Q1Kf!#Si$57!sH3TO2S58!sH-9!sH3NO2S5:Q1KfI!sH%;g01A8S5<O2S5=O2S5>O2S5?O2fFQ52Q55Q5?fE!s1$7Q5>fD!s1$9Q5=fC!s1$;Q5<fBQ1IO4!s$'!tD,!ug$!#@W%M!#@W/L!#@W2K!#@_D!#@WD5@Q3t!#sP2!vu$Q4<Q5@Q3TQ3mO1S5A!sL46!sL,!zR$1S5B!sG08Q!s72:!s~-p!sv&5<!#t%&O2S5CeQ5Ceg01ATQ5@fMQ2Sg01B]S5!#B'%C=S5EO2S5Fg01DFS5GQ1CQ5EQ1HQ3tO4Q2SQ5FQ!s=,MQ5A!s=6PQ40!s=6S!s=9UQ3pO4Q2VQ5F!{H1HO3S5IeQ5IQ5!$4e'YfMO2S5JQ1XfMQ1_O2S5K!#6A$!sH+LO2S5LQ1XfLQ3!ur$!sZ$N!sK0!{%$OQ1Xf!$&O'!$88$5PO2S5QO2S5R!sX0JO2S5SQ1XfJQ1iO2S5!{K$U!sK&3HQ1XfI!tb&VO2S5W!sf0HO2S5X!#Y$%nO2S5YO2S5Z!wn$S5[O2S5\O2S5]O2S5^O2!{:$JQ5K!#6T[!#\S+Q!#neK5_!t=&4;Q!#nG75`!#[>$N!ua$fNfC!#6S&!#_?sy!#=,F4_!#>%&5aO7S5b!uj+5a!#^MQf1!#=1%!x2$cO2S5d!#=-%!s8$e!#^B9Q1YfN!v&1O4!x,$NQ5^!s/$LQ5M!v>s3!#b&$!xRVf!#a8+4{f1O2!xY:g!xY%M!#la%LO2O2fMfA!u\'f3!u^&RQ5]!s/$OQ5QQ38Q!#t]&L!#<i$Lf@!y<e~!#pMN!#D8$5P!#D8'!#?<P!xx$1!sf$!#{I=L!uQ1!v'&UQ5\!s/$SQ5TQ5_Q!|A'K!#dY$Kf?!|A~!|AF!#Xf/\O1!#X^+5h!yf-5h!|N[iO2S5i!#sh$1!s5$!|H>K!v11!vc&WQ5[Q52Q3HQ5V!vEs4]!|H[j!|H-b!|H>k!x`%JQ1kO2fJf>!x`~4`O7S5l!#5N_4cO2S5mQ!#5::!#]4+J!uF1!wu&ZQ5<!s/$XQ5YQ5fQ!#3B&IQ1n!#HJ0!uxw!#OK-4z!uuV|!zk+n!zk:3H!u;/O4!#E>/!#E@%!#>&%g01DfS5nQ3LfN!#EB/M!#EB2L!#EJD!#EBEoQ3lO2S5p!u<$Q5pQ!$QX&!tc,Q5nQ5oQ3mO2S5q!sO&qQ32!sO;nO2S5r!sO&r!#6I$!sO8oO2S5s!sO&sQ!$Pw,!sO2uO2S5t!sO&t!tr>|O2S5u!sO&u!#T~$2!#FO/O2S5veQ5veg01EkQ5oQ2SQ5D!#Wr$O2S5wQ5G!#X$%3lQ1_!#ES%!s=/mQ32!s=6nQ5!vt$x!s@4oQ1i!sW6u!t,9|Q1nO4S5yQ2VQ5wO1S5z!x3/S5{O2S5|eQ5|Q1IQ5<eQ5<eg01G5Q3LfO!yQ0N!yQ3M!yYE!yQDQ5zO2S5}eQ5}Q52g01H?S5~Q1tfQQ3LfP!tQ0O!tQ3N!tYE!z|E60Q5Gg01IHS61Q2QQ3zQ2XO4S62O4S63Q1WQ!ta'!sR$Q!sM&y!sM&4O4S65!sM<zQ2oO4S66O4S67!#H=$68!#H-$!z4%1pfOQ1qO2S69O2S6!#VQ$!s;$rO2Q4eO2S6;!#HUf!$8iDg01JOS6<Q!#=D%!#]g$!tj$=O3S6>!#=A&6?!#5=O4;!uc,1!sw&@O2S6A!#}o:P!#IW$PfE!#5K&S6B!u{\!#Hf,!u{@!up3rO2S6CO3S6DQ2|Q!#pg'S6E!uvP5d!xC&1!sz&F!xF&G!#@%=P!uv'S6H!#8F+!#4[&!#kw$60!#kw$6!$K#$S6JO!#kz&6I!yW,O2S6Keg01K2S6L!s\$zO2eQ2Qp-0g01L8S6M!zq&6!#|S$LUS6N!{7'g01MZS6O!sI-S6PO4Q!ss%6PO2n!$Yy&20101eQ63eQ52Q65Q68!#kZ%KQ!#Il&!v+&L!#n?,!#sJ&012?!#IC%1!#oQ&!sK0Q5jQ!#@p&L!#@p$!#IWf!#@Q,!y9I4\O3!y'0!y$Qm!y$,!uU0!#A8B!#Il4!vB%YO2Q4nfK!#rM$!y<5vO2S6Q!#qr%!y9'Q!wG4e!xA&3y!y6+Q!y1,4O3Q!y+,Q!y#,4O3S6R!y#,R!y#65!y#%7!#C3%1WQ6:Q6;O!#YV'q!|'&SQ!$N9%1N7S6T!t=%1KQ69!#w;%Q2oO3S6UO2Q!#Hgo7Q5a!#kwD6?Q6E!#kBK4:Q5!#|0%6AQ6G!#jw3PfE!#jw&!v>$SQ6U!uJ5!$EJ$!$2PH6=Q2|Q6CO!$2P@Q6Sf0!tG%g01O7!xE&9Q1}Q!#6j~!#6j/6>!#6j%2MO2S6VO3S6W!|e^!#6g%Q6@!sx$!|a:Q!#6P&Q4Fg01PGS6X!#sd+}!|/&!#sl&!th$YQ4N!#B:%6XQ4AQ1bg01Pa!#tC34y!$-I,!x7a!$,Z$6V!x7DY!x7'O4Q!$m;-P!#8d%ZQ!$m//Q6ZQ4B!#FH$f<f1g01Q!#s/'pfQ!s\&[!$_#$f1O2S6\O2S6]Q1XQ6\!si$[!si$S6^O2S6_!{H&!sG1!#sQ&S6`Q4LQ6]Q6_!sJ3!#xu-MO1S6aO2S6bO2Q4OQ6]O1!#{<?Q6\Q6\!#xW%6\O2Q6^Q6b!#{?9pQ!#{?Dp!sS&!$5=41p!$5=8Q6[!uc$!tR%[O2Q4BQ6aQ4[!#z$$f0O4Q6`!s~'!y#2!$Q'%D!$PgO!$4NU6>Q2|!$Q+&!$}~%2S6c!#@`'d!sfBcQ2jQ6W!}L'!#5}D!swIDO!#zkJ!s+$>!x:'!zk'0!zk&e!$s\$Xf1!yo$e!z;+!sQ&6@f!$PD'6FO2!~u6>f0!{X&3O2fS!$t:$212;i2C3Hx!|q%CO2i2D2Hx!t]$D!yM%O8!#T4&6K!s+$!#:a%Q!#:\-JO!|w$jQ1jQ1r!$3'%!#:k%!#<i%!#<I+3zO4!#<n46!#<n:6O3S6f!#<n+f!#<n57e!#V4'g01RJ!sm+!#Qr$!sp$O2S6gQ62Q2SQ6gQ64!s/'6Q2VQ6g!#Mc&S6hO4S6ieQ6ig01STp,2fxQ1tg01TaS6jQ3`Q2SQ2QQ2o!s/-VQ2Q!sj%S6kQ2SQ1;Q5E!v7$V3S6lQ3vO1!s>-Q6lQ3}O1Q2V!s9'!se'mQ5HQ5{Q6hfQ!#OX%P!#P12O!#P9D!#P16S6nQ3N!#P2$Q28Q2:fRQ2Bg01W9Q3qQ2CO1S6!#UK$EQ3T!#8O$!s4,!$2]&!s9't!sB-x!sP0y!s40z!s40{!s40|!s4+40!s=,3U!s='g01XCS6pQ!$P^$2M!~>%q!s['!sr-3X!t$/3Y!s40Z!s40[!s40\!s40]!s4+6pg01YLg01ZUS6rQ3}Q40O3Q5AO2!sW-_!se0`!u0-[!$t:$7O1S6sQ6pQ3pQ3qg01\JS6t!#4[$1!~'$!t?&q!so-c!s}0d!s40e!s40f!s40g!s40h!s40i!s40j!s40kO!zM$!zJ$3!s$aS6u!#{Q$\hS6vg01]o!$Vi&}!u}$vQ3!$5C'!ux$4!}>$vO1O3S6wQ1uQ3!y0'!#\b1!$|w7!s%~!s%[m!$~3,6xO1!s$ES6y!sKE!s$AS6zO1S6{!#^w5mQ1GQ!tW$!sB+!#_r7GQ6yO1S6|!sj6uQ!t%/y!sF31v!we&6z!t[%}!sj5!#E,&!sB8w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=83U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=%!#h;0!s$cQ2SQ61Q3z!s/'y!s8-VQ61!#5f$~!sR'!#@]$61O2S7!#ed&!s]%3zO4Q2VQ70O1O3Q6~!sU&!s%&EQ1CO2S71Q4YO2S72Q5EO2S73Q5GQ!s4$!s/$1Q4YQ5G!sV%!$g#$O4!$@#,3!v8&!s^BtQ1qO4!#Wy$3v!tg&3!#9M%9S74Q50Q2;Q5Dg01_6S75Q2_!$<<$2S76!sy$!s9+Q!sU$O4S77O2Q1DQ76g01`@Q1tQ!#Bn%oQ6kQ6mg01aBQ28!#Aw$g01bOQ1CQ6nO2Q6hO5Q!$=I&8Q77O3dQ2pQ2;Q1:Q2:O2f4f3!%<&%L!%/;-g01boS78Q3LfR!#l$/!#B}%!#Bu+!#C-%!#B}>!#l$D79g01d5Q74O1S7:!%?,$WQ2P!#HI%!%54$1e:g01fCQ5Hg01gLO2Q7:!#?0$XO3S7!$gX$!%/$&T!%3l0E1rpB112E!uU%hPS7<Q1tfSQ79Q74O4!%2#1RQ2:fSQ!%:t44<Q!t}$iU!t}&=!%9y$1jXS7>Q79fSg01k`!sD&?!%2-'!#L1$i2F1RpB012FO2!%3O/!w5%S!w50R!w53Q!w=E!w5F@Q!w'0!vX2U!%2Z3E!tn$!vN$TQ7@!vN7SQ2:fT!vN:@Q!vD%Q7>Q7@fTQ!v54!v0%!%6W=TQ29fU!t-32[Q2EfU!%5J%S!%6X3O!#dC+!%6X@RQ2IfN!$3e%Q!tb%O!%6X8Q!%6X>P!t?-!%6X8V!%6XDf0!y%0U!y%0T!y%3S!yB1!y97!y%FA!y%@W!y%?VQ7A!y%7UQ2:fV!y%:A!y%/AfV!y%5!uw,V!uw0U!uw3T!v#E!uwFBQ7:f1!uw51E!%L-$Q1EfX!u}?WQ7B!u}7VQ2:fW!u}11!u}'B!u}/BfW!u}3!{x>XQ29fY!{x9Y!zj&W!{x4S!{xKVQ2IfR!{x&U!{x@U!{x?T!{xDZ!{xH!xy%X!xy0W!xy3V!y:1!y17!$$YD7:f3!xv86!xv'[!xv?ZQ3LfY!tv0X!tv3W!t~E!zqFC!z,7YQ2:fZ!y,1!$OT&7C!z,/CfZ!z,4!uk57!uk'\!uk?[Q3LfZ!uk0Y!uk3X!usE!ukFD!uk7ZQ2:f[!uk15!uk'D!uk/Df[!uk1!|p>\Q29f]!|p9]!{b&[!|p4W!|pKZQ2IfV!|p&Y!|p@Y!|p?X!|pD^f1O2S7E!|sD!xj29!xj$!s^2!xd-^Q3Lf]!xd0\!xd3[!s-&Z!y,1!x|/!xdFF!xd7]Q2:f^!wf18!xd'F!xd/Ff^!xd2!u:+_Q3Lf^!u:0]!u:3\!uBE!u:FG!u:7^Q2:f_!u:19!u:'G!u:/Gf_!u:/!zv>`Q29fa!zv9a!yh&_!zv4[!zvK^Q2IfZ!zv&]!zv@]!zv?\!zvDb!#8hH!x6$aQ3Lf`!x60_!x63^!xO1!xF7!#8mE!x35aQ2:fb!w71<Q!$`u'a!td0`!td3_!tlE!ytFH!yB/Hfb!yB1!t}0bQ2:fc!sB$S7I!s=+=Q2DQ2Efc!x'&a!y94]!y98S7J!#xF+!t7$!s{0!u}+b!u}0a!u}3`!v,E!u}FKQ6o!u}+KfcQ6w!u};cQ2:fd!w|1>!uz&d!uz&b!uz4^!uz8!za%ef0O1Q7JQ2<Q2=Q4!%[y$:!s+$!tI0ef0ff!tH1@!tH&f!tH&d!tH4`!tH:0127f1Q29f0O6!t72dQ29fe!t81?!t8&e!t8&c!t84_!~i92\Q2]!uL'D!uL5gQ29fh!yn&L!s=+Bf0Q2Efh!t=&f!t=4b!t=1S7M!uR4[!uR6fQ29fg!uR1A!#5=%g!t;&e!t;4a!uR8g01ld!#6N:hQ29fi!t71!#6N&i!t7&g!t74c!#6NJfQ2If!%Vp&!$=8$7NO2S7O!#6T9!#{W%1S7P!#6W7d!tH,S7Q!#6Z9j!#6ZBfBQ52!~/'!x<-Q2[Q!wh+!tL,1EfBQ2GO2!ts,Ifa!uL&d!#8t+S7R!s[3K!s[+d!uP+SO3S7T!sP3!%~a$Q1j!v|0!s|$U!uZ01EfD!#F7&i!u`5S7VO2S7WO2S7XO2f0Q52Q7RQ7Xg01m>S7Y!tB+1NQ2PeS7ZO2S7[!#4|+g!#4|/f!#4|2e!s-&d!s-&c!s-&b!#5U+!#4|E\g01m\S7]Q6uQ7Z!vb%!vJ%g01naS7^Q6rfafdO3!yQ$1S7_f>Q7ZO!%%I$:Q7_O2O6!v5&7[Q7_O!%0[$:!sn%Q!si%bfeO3S7`ff!t1%:!sX%!#T_$!{F$2Ifc!x=&fO2S7a!t\%S7b!}_'!$Cb$Q7!$1[$D!t1+f0fg!#7:$!sQ'?g01ohS7c!sP$!sM%!t[%NffO2Q7O!%'W&:!w}%Q1KO2S7d!s:$!$0KCtQ1Cf3!#va$!$;lG<Q1Cg020E!t$${Q6cO3S7e!$02&?!|\+fO3Q49!$:O%7fQ7e!$c:'!$-pFi2G4__x!u{%G!uC,1!%nm$pQ2If0!#H{$g!$-b$pf2Q7g!z~&!$-\'!s+$Gf0fgQ7afcO!$D0&8Q7`g020hfbfeQ33!%c@'7hQ2r!$D7&gO2!$Jv$!%Y&3S7i!sK'HO2S7jQ5<g0227S7k!sr%!$/p$!%|E$H2Ha!u@$HS7lQ!sS$!sd&!s~0!sF$m!t\'^O2S7n!t\-^!t\+1_!t\3o!s|&!tL&^!tL,!tF'p!tF0!sh0!sF$q!tF%fiO2S7r!tE+fj!tD,!{9$kO!v%4s!tK/fl!tJ5t!tJ1!sn$lO!uq4u!uq'hO2S7v!uq-h!tS,i!tL3w!uq1h!tM5x!tM1i!tF3yg022[S7zfoQ1aO2S7!$N'$YfoO!$Vp'!s>$|!s4'`fq!s9$!t[3}!$dx-l!$dx$lf`!z6'i2I7__sat2!$F<$Ii2J!s7&!sH%Ji2K!s7&!%vy$Ki2L!s7&!%_\$Li2M!s7&6!s7$Mi2N!s7&7!s7$Ni2O!s7&!|n%Oi2P!s7&!|y%Pi2Q!s7%3!$7G$QQ7hQ7iQ7lQ7mQ7nQ7oQ7pQ7qQ7rQ7sQ7tQ7uQ7vQ7wQ7xQ7yQ7{Q7}!#3e6!$us\5Q2}!%7aj!$GF$4d!$sS+!$KBJ39Q30O!%7J/!sm$!$KI2ofcO!$KI%!x9%!x-%!w{%!wp%!we%!wZ%!wO%!wD%!w9N!{w%4dO2!{t,!s4$!{t%!$Hx/000!{q04d!{q3!{n0!sb,S7~!{q%!xP1z!{J&!{r&qO2Q!{g/s!{g6p-!s%&!#7X,!#9{$SQ2^Q3=!%n7$g023LS80!s1%45S81!sN$!$15~!$15b!&3f$]O1S82O1S83!$0=B!s$l2S84Q!vK+^!s-%!%0_$13g025h!s9%6IS85!vf'3O1O2Q13Q!s9&YO2O4O3!%rC+zO2S86!#B%$>Q1C!t0%Q!wP,?!v#@!s%~!s%&!w${S87!vs%8!ui&!v/%3UO2S89Q!v27!sP'89Q!%un$!vQ:2!s%~!s%`!x:;2Q82!vPE!s$|2!wH01}O2S8:!s4'{O2!w15!{o&Q8:!wP~!wP~!s%J!za$!s$~!s$H2S8;!vw'6Q3@!w5$!s6&;!x$1xO2!|G&!#Nb0!%~w7Q!%~r/!$Tn$f2!#KS%5O2O4f1!&#8/4O2f3!$U@+O!$UBDv!$UBT!&'m%k!#>n%S8<!#?p+!su8g026j!s?7O5S8=!$sGM!$`E-O8!tDB!s=;!t}DQ!tbQ!$X3'!tb^2m!s_D!wXF!#Ph$dO2S8!$vI&!u?Mj!u?R!$YsB|Q!&,1y7O6!%/;0!$]]m!&4p$!v\-!tQ98O6!tNy!x70@O2S8?!tY+!s^?8?!x/1!tk|jQ7f!v;B9!v;1!sx?7eQ2j!~31!s$/!#XMF!#XE$i2R4__x4!s4$Ri2S4__x5!s4$S!s+$=i2T4__p!#bg$Ti2U4__p!#Y'$U!#HZ;7jQ7~!#JN/!#IW$4!#Jj1!#UY'7!#K6&f5!sI21bf4!&30'9Q1Xf4!%1r&1!$bK$ef9O2f!$t_,Yf9!su$f9f7!sO+X!s>&f>!t9%2If8!sN$!#LO2!s+J!#[F1!s+$R!s+$S!s+$=!s+$T!s+$U!#T[$sQ1_O2Q1bfq!#[?%!t{$nO2fqfrfs!#W]%qO2fnf4f6f7f[fbfefffhO@!#Oo^i2V!#T;%!%j>$Vi2W!s7&!#Po$WO5O6Q1EfCQ2GO2f0O6i2X1A!sC$XQ52Q7TQ7WQ!#ec-QQ2PeS8!||$A!#ec%7\Q!#dO$8@!#dO%7Sf>Q8@O!#d2'S!#d2,8AQ7S!#d2'7P!#cr4f!#zT'!z1$7!sl'PO2!t}&K!t}%!tx-UQ7V!tx0V!tx%BO2S8C!tx4B!#fI'g027NS8DQ6s!#mL$!$]{&!#e4$8Ef>Q8B!uA+8E!uA/CQ8E!#fM-!sm+d!sm,S8FO2S8G!#fT4jfe!#m@,8H!uh-!#ep18GQ7QQ7d!#f`%8!&,v,0Q8H!#fT&Q!#Y/A!#eZC!%0>+!u|,3S8IQ49Q!%{Q$!%&L%!#eJG!ts+Q1pf0!sy,Q1jf0!#mV,3!#XL'e!%r&'8Gg028W!ua&!%#>oh!#[TD!#8%@!v?'6yO1S8JO2Q2|Q8I!#9sHI!#\6+6|!#\6T4:Q!%M#$WQ1bQ8JQ1pf1!z'/K!#5A$8K!t,%!#\N2efY!#\N&O2O6O8!|`&N!|`/f:!%Ef+i2Y3Hms!s?$Y!s+$4!s2/i2Z4__rc!s4$Z!ty$Yi2[4Hinv!s4$[!$wP$n211100001012!s/$!#\+%4i2\3Hfr!s3$\!sSE]2H!$N>$]!sRC!s+$6!sL'0!sL-!&h%$i2^1e!u-$^i2_4Hsok!s4$_i2`3Hfb!s3$`i2a3Hv!s3%ai2b5Hpin!v,%bi2c4Hsc!#cs$ci2d3Hs!v$%di2e3Hh!w0%ei2f2P!sL%fi2g3P1!#em$gQ2D!w<+4Q2:!s3/!$2};G!#4d$9dO1fH!#{\2!sA$;6O1Q2Ef!#{$&F!#{c3B!#{cA!&cb$!#x=&pfEQ2IfA!#:K%D!#yD+!sX3Q!sX+D!$3A5!sJ%!&v[$Q1jfC!#y;0!$V/0Q!&d83!&wL%2!&yg$!sF'!&d602!&wu,2U!sO0!&d1&1V!s/'QQ!&d,2Q2XO!&y$&!#}>$I!$4rDei2h2WN!s5$hi2i3Cb!&9U$ii2j3Cn!$z>$ji2k3HnF!s3$ki2l3H!sM&li2m3H!sM&mi2n3Hh!|K%ni2o2H!&dm$oi2p2Hh!s2$pi2q4HFR!#r]$qi2r3HF!{}%ri2s3H2!{j%si2t3H1!s3%ti2u3H2!&Yn$ui2v3H18!s3$vi2w2H!uF%wi2x4byte!s4$xi2y2!th&yi2z4hav!s@%zi2{4bit!&/B${i2|4hold!s4$|i2}2!t^&}!s+$Fi2~1M!s1$~o").
Qed.

(** have = 0 at the head: up to in()'s entry (a0 = s9, a1 = &next, ra = +0x1e0, s0 = bits) *)
(* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x1bc .. + 0x1cc: `mv s0,a0; bnez s5;
   add a1,sp,128; ld a0,120(sp); jalr s7`): in()'s descriptor is loaded from the frame cell FR + 120 at the call
   (1.3.1 kept it in s9; s9 is 19 in this arm at 1.4) *)
Lemma tab_call : forall (M : word -> option byte) (R : bvmap 5 word) (FR CP bits : Z),
  getr R 2 = zw FR -> getr R 10 = zw bits -> getr R 21 = zw 0 -> getr R 23 = zw AddrP.f_ib_in ->
  cell DPImg.psegs M (FR + 120) 8 CP ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 <= bits < 14 -> 0 < CP < 2 ^ 63 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_H) M s6p_rom) (mkst R' (zw AddrP.f_ib_in) M s6p_rom)
    /\ getr R' 10 = zw CP /\ getr R' 11 = zw (FR + 128) /\ getr R' 1 = zw tab_R /\ getr R' 8 = zw bits
    /\ (forall q, reg_in q [1; 8; 10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR CP bits H2 H10 H20 H22 C120 HFR HFRa Hb HCP.
  unfold tab_H, tab_R. symex_pc_lit.
  symex DPImg.psegs itI_C 10%nat [false] [RVal (EVar 34%nat)]
    [(2, EVar 32%nat); (10, EVar 33%nat); (21, ELit 0); (23, ELit AddrP.f_ib_in)]
    [(32%nat, 2^63); (33%nat, 14); (34%nat, 2^63)]
    NoRegions [FR; bits; CP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1bc))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CALL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (8%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() answered 0: have = s4 = 0, to in_fail (+0xf08) *)
Lemma tab_ret_fail : forall (M : word -> option byte) (R : bvmap 5 word),
  getr R 10 = zw 0 ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_R) M s6p_rom) (mkst R' (zw (addr! (AddrP.f_inflateBack + 0xe94))) M s6p_rom)
    /\ getr R' 21 = zw 0 /\ (forall q, reg_in q [21]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R H10. unfold tab_R. symex_pc_lit.
  symex DPImg.psegs itF_C 5%nat [false] (@nil (option expr)) [(10, ELit 0)] (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RFAIL" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** in() served n > 0 bytes: have = n, the byte, back to the head (bits <= 5, from s0) *)
Lemma tab_ret_h : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 0 <= bits <= 5 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_R) M s6p_rom)
                (mkst R' (zw tab_H) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 10 = zw (bits + 8)
    /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H18 H21 H8 H10 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_H. symex_pc_lit.
  assert (P5 : 2 ^ bits <= 2 ^ 5) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 5) by lia.
  symex DPImg.psegs itH_C 20%nat [true; false] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^5); (35%nat, 6); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RETH" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma tab_ret_e : forall (M : word -> option byte) (R : bvmap 5 word) (FR hold bits n nx byte : Z),
  getr R 2 = zw FR -> getr R 18 = zw hold -> getr R 22 = zw bits -> getr R 8 = zw bits -> getr R 10 = zw n ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 ->
  0 <= hold < 2 ^ bits -> 6 <= bits <= 13 -> 0 < n < 2 ^ 31 -> 1 <= nx < 2 ^ 63 - 1 -> 0 <= byte < 256 ->
  (nx + 1 <= FR + 128 \/ FR + 136 <= nx) ->
  cell DPImg.psegs M (FR + 128) 8 nx -> cell DPImg.psegs M nx 1 byte ->
  (forall x : word, FR + 128 <= bv_unsigned x < FR + 136 -> M x <> None) ->
  exists R', msteps DPImg.psegs (mkst R (zw tab_R) M s6p_rom)
                (mkst R' (zw tab_E) (wbytes M (zw (FR + 128)) (Z_to_le_bytes 8 (nx + 1))) s6p_rom)
    /\ getr R' 18 = zw (hold + byte * 2 ^ bits) /\ getr R' 22 = zw (bits + 8) /\ getr R' 21 = zw (n - 1)
    /\ (forall q, reg_in q [10; 11; 18; 21; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR hold bits n nx byte H2 H18 H21 H8 H10 HFR HFRa Hh Hb Hn Hnx Hby HnF Cnx Cby WN.
  unfold tab_R, tab_E. symex_pc_lit.
  assert (P13 : 2 ^ bits <= 2 ^ 13) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh2 : hold < 2 ^ 13) by lia.
  symex DPImg.psegs itE_C 20%nat [true; true] [RVal (EVar 37%nat); RVal (EVar 38%nat)]
    [(2, EVar 32%nat); (18, EVar 34%nat); (22, EVar 35%nat); (8, EVar 35%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (34%nat, 2^13); (35%nat, 14); (36%nat, 2^31); (37%nat, 2^63); (38%nat, 256)]
    NoRegions [FR; 0; hold; bits; n; nx; byte] NoVals F0 F0'
    (mkst R (zw (addr! (AddrP.f_inflateBack + 0x1d0))) M s6p_rom) R' HR Hfr Hms.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-RETE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; rewrite ?zalu_sll_small by nia; f_equal; lia|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; f_equal; rewrite ?Z.mod_small by lia; lia|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; f_equal; rewrite szwrap32_small by lia; lia|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
